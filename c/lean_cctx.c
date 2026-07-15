#include "lean_cctx.h"
#include <stdlib.h>
#include <string.h>
#include <assert.h>

/* Development invariants (stripped under NDEBUG), same style as lean.h. */
#define lean_cctx_assert(x) assert(x)

/*
 * ## Runtime representation of first-class constructor contexts
 *
 * A constructor context represents a partially constructed inductive value
 * with one distinguished hole. Filling the hole completes the value.
 * Logically, `CCtx α β` therefore denotes a function `β -> α`.
 *
 * At runtime, the identity context consists only of the hole and is represented
 * by the immediate scalar `lean_box(0)`, so it requires no allocation. A
 * non-identity context is a Lean external object whose C payload contains:
 *
 * - `res`: an owning reference to the root of the partially built value; and
 * - `hole`: a non-owning interior pointer to its distinguished boxed slot.
 *
 * The external object's finalizer releases `res`, and its `foreach` callback
 * exposes `res` to Lean's object traversal. `hole` is not traced separately:
 * it must always point into a constructor reachable from `res`. Lean objects
 * do not move, so this interior pointer remains stable for the lifetime of
 * `res`.
 *
 * Keeping the hole address directly makes the common, linear application and
 * composition paths O(1), independent of the depth of the context.
 *
 * ## Creating contexts
 *
 * The `cctx` elaborator decomposes the path from the result root to the hole
 * into constructor frames and composes them from outside in. For example,
 * `cctx xs => 1 :: 2 :: xs` consists of a frame for `1 :: hole1` composed
 * with a frame for `2 :: hole2`: composition fills `hole1` with the second
 * frame and leaves `hole2` as the context's distinguished hole.
 *
 * The elaborator verifies that the source hole occurs exactly once and that
 * every node on its path is a constructor application. For each frame, it
 * emits a call to
 *
 *     CCtx.internalMk holeIdx (fun hole =>
 *       Ty.constructor v1 ... vi hole w1 ... wj)
 *
 * where `holeIdx` is the hole's index among the constructor's boxed object
 * slots, not necessarily its source-field index. The distinction matters when
 * preceding fields are erased or stored unboxed. Only boxed holes are
 * supported because application updates the hole through a `lean_object **`;
 * scalar holes would require layout-dependent sizes and writes.
 *
 * Calling `internalMk` directly bypasses these elaborator checks. It can make
 * the native representation disagree with its Lean denotation, violate the
 * representation invariants, and cause memory unsafety in native code.
 *
 * `internalMk` applies the frame function to a persistent, private sentinel.
 * This lets Lean allocate the real constructor layout, including any unboxed
 * scalar siblings, instead of reproducing that layout in this library. The
 * runtime verifies that the result is a constructor and that `holeIdx` points to
 * the boxed slot containing the sentinel. It then clones the constructor into
 * the extended representation below.
 *
 * ## Per-node path metadata
 *
 * A hole address identifies the end of the spine but does not say how to reach
 * it from `res`. Shared contexts therefore need one path index on every
 * constructor node of the spine. Each index names the boxed field containing
 * the next spine node, or the final hole.
 *
 * A normal Lean constructor allocation has this shape:
 *
 *     +--------+--------------+---------------+-------------------+
 *     | header | boxed fields | scalar fields | allocator padding |
 *     +--------+--------------+---------------+-------------------+
 *
 * Lean exposes the allocation's byte size, but this library does not know
 * where the scalar-field data ends and allocator padding begins. To add a
 * path-index byte safely, it clones the constructor while requesting one byte
 * beyond the old allocation size to store the path index. This increases the
 * allocation size and may introduce additional padding:
 *
 *     +--------+--------------+------------------------------+--------------------+------------+
 *     | header | boxed fields | copied scalar area / padding | additional padding | path index |
 *     +--------+--------------+------------------------------+--------------------+------------+
 *
 * Because the exact scalar-data size is unknown, cloning copies the old
 * scalar area together with its padding, then writes the path index to the
 * final byte of the new allocation. The extra path-index storage remains in
 * the constructors after the hole is filled. This is safe when operations
 * access fields according to the declared constructor layout and ignore the
 * additional allocation bytes. Generic runtime operations that inspect the
 * entire allocation require separate compatibility analysis.
 *
 * Storing path metadata in the nodes avoids maintaining or traversing a flat
 * path array on the common linear path. Its cost is a larger allocation for
 * every constructor frame. In the future, the `cctx` elaborator could detect
 * the exact scalar-data size and pass it to `internalMk`, allowing
 * `internalMk` to reuse an existing padding byte when available instead of
 * always cloning into a larger allocation.
 *
 * ## Application, composition, and sharing
 *
 * The native operations consume their context arguments. After transferring
 * `res` out of the external handle, Lean reference counting tells us whether
 * another reference to the handle can still observe the same context.
 *
 * Applying `ctx ++. x` works as follows:
 *
 * - If `ctx` is the identity context, return `x`.
 * - If `res` is exclusive, write `x` directly to `*hole` and return `res`.
 * - Otherwise, copy the constructor spine, fill the copied hole, and return
 *   the copied root.
 *
 * Composing `ctx1 ++ ctx2` places `ctx2` in the hole of `ctx1`:
 *
 * - If `ctx2` is the identity context, return `ctx1`.
 * - Otherwise, first copy `ctx2` if its `res` is shared, so the linked inner
 *   spine is exclusive.
 * - Apply `ctx1` to that inner `res`, which either updates `ctx1` in place or
 *   copies its spine, and return a handle containing the resulting root and
 *   `ctx2`'s (possibly copied) hole pointer.
 *
 * Copying follows the per-node path indices from the root to the recorded hole
 * address and shallow-copies each constructor on that path. Off-spine boxed
 * siblings remain shared through reference-count increments. Copying one
 * spine is O(N) in its length; composing two shared contexts is O(N1 + N2).
 *
 * ## Spine invariant: the "unique linear chain"
 *
 * Within a valid context, the root constructor is owned through `res`, and
 * each later constructor on the spine is owned only through the preceding
 * spine field. Thus, after consuming the only reference to the handle and
 * finding the root `res` exclusive, every constructor down to the hole is
 * exclusive and an in-place write cannot be observed through an alias.
 * Off-spine siblings are outside this invariant and may be shared.
 *
 * Public operations must preserve this invariant. In particular, composition
 * must not link a shared `ctx2` spine beneath `ctx1`: exclusivity of the new
 * root would then no longer imply exclusivity of the whole spine. Copying a
 * shared `ctx2` before linking restores the invariant and preserves value
 * semantics when a context is reused.
 */

typedef struct {
    lean_object * res;
    lean_object ** hole;
} lean_cctx_data;

static lean_object * g_cctx_hole = NULL;
static lean_external_class * g_cctx_class = NULL;
static int g_cctx_initialized = 0;

/* External-class lifecycle and module initialization. */

static void lean_cctx_finalize(void * data) {
    lean_cctx_data * d = (lean_cctx_data *)data;
    lean_dec(d->res);
    free(d);
}

static void lean_cctx_foreach(void * data, b_lean_obj_arg f) {
    lean_cctx_data * d = (lean_cctx_data *)data;
    lean_inc(f);
    lean_inc(d->res);
    lean_apply_1(f, d->res);
}

static inline void lean_cctx_require_init(void) {
    if (!g_cctx_initialized) {
        lean_internal_panic(
            "lean_cctx: not initialized (module initialize must run before use)");
    }
}

LEAN_EXPORT lean_object * lean_cctx_initialize(void) {
    if (!g_cctx_initialized) {
        g_cctx_class = lean_register_external_class(lean_cctx_finalize, lean_cctx_foreach);
        g_cctx_hole = lean_alloc_ctor(0, 0, 0);
        lean_mark_persistent(g_cctx_hole);
        g_cctx_initialized = 1;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Context-handle representation helpers. */

static inline int lean_cctx_is_empty(lean_object * c) {
    return lean_is_scalar(c);
}

static inline lean_cctx_data * lean_cctx_get_data(lean_object * c) {
    lean_cctx_assert(!lean_is_scalar(c));
    if (!lean_is_external(c) || lean_get_external_class(c) != g_cctx_class) {
        lean_internal_panic("lean_cctx: expected a non-empty CCtx external handle");
    }
    return (lean_cctx_data *)lean_get_external_data(c);
}

static inline lean_object * lean_cctx_get_res(lean_object * c) {
    return lean_cctx_get_data(c)->res;
}

static inline lean_object ** lean_cctx_get_hole(lean_object * c) {
    return lean_cctx_get_data(c)->hole;
}

static lean_object * lean_cctx_mk_handle(lean_object * res, lean_object ** hole) {
    lean_cctx_require_init();
    lean_cctx_data * d = (lean_cctx_data *)malloc(sizeof(lean_cctx_data));
    if (d == NULL) {
        lean_internal_panic_out_of_memory();
    }
    d->res = res;
    d->hole = hole;
    return lean_alloc_external(g_cctx_class, d);
}

/* Constructor-spine representation and copying. */

static inline uint8_t * lean_cctx_path_idx_ptr(lean_object * o) {
    size_t sz = lean_object_byte_size(o);
    lean_cctx_assert(sz > sizeof(lean_object));
    return (uint8_t *)o + sz - 1;
}

static inline uint8_t lean_cctx_get_path_idx(lean_object * o) {
    return *lean_cctx_path_idx_ptr(o);
}

static inline void lean_cctx_set_path_idx(lean_object * o, uint8_t idx) {
    *lean_cctx_path_idx_ptr(o) = idx;
}

/*
 * Clone `o` with room for a trailing path-index byte past the current
 * allocation, then write `path_idx` at the end of the new object.
 * Used when adopting a Lean-built constructor that does not yet carry a path.
 */
static lean_object * lean_ctor_clone_with_path_idx(lean_object * o, uint8_t path_idx) {
    lean_cctx_assert(lean_is_ctor(o));
    unsigned num_objs = lean_ctor_num_objs(o);
    unsigned tag = lean_ptr_tag(o);
    size_t sz = lean_object_byte_size(o);
    unsigned scalar_offset = sizeof(lean_object) + num_objs * sizeof(void *);
    lean_cctx_assert(sz >= scalar_offset);
    unsigned src_scalar_sz = (unsigned)(sz - scalar_offset);
    unsigned dst_scalar_sz = src_scalar_sz + 1;
    if (dst_scalar_sz >= LEAN_MAX_CTOR_SCALARS_SIZE) {
        lean_internal_panic("lean_cctx: constructor scalar area too large for path index");
    }
    lean_object * c = lean_alloc_ctor(tag, num_objs, dst_scalar_sz);
    for (unsigned i = 0; i < num_objs; i++) {
        lean_object * f = lean_ctor_get(o, i);
        lean_inc(f);
        lean_ctor_set(c, i, f);
    }
    if (src_scalar_sz > 0) {
        memcpy((char *)c + scalar_offset, (char *)o + scalar_offset, src_scalar_sz);
    }
    lean_cctx_set_path_idx(c, path_idx);
    return c;
}

/* Exact-size shallow copy, preserving scalars and the trailing path index. */
static lean_object * lean_ctor_shallow_copy(lean_object * o) {
    lean_cctx_assert(lean_is_ctor(o));
    unsigned num_objs = lean_ctor_num_objs(o);
    unsigned tag = lean_ptr_tag(o);
    size_t sz = lean_object_byte_size(o);
    unsigned scalar_offset = sizeof(lean_object) + num_objs * sizeof(void *);
    lean_cctx_assert(sz >= scalar_offset);
    unsigned scalar_sz = (unsigned)(sz - scalar_offset);
    lean_object * c = lean_alloc_ctor(tag, num_objs, scalar_sz);
    for (unsigned i = 0; i < num_objs; i++) {
        lean_object * f = lean_ctor_get(o, i);
        lean_inc(f);
        lean_ctor_set(c, i, f);
    }
    if (scalar_sz > 0) {
        memcpy((char *)c + scalar_offset, (char *)o + scalar_offset, scalar_sz);
    }
    return c;
}

#ifndef NDEBUG
/* Exclusive-path debug check: every node on res→hole is uniquely owned. */
static void lean_cctx_debug_check_unique_spine(lean_object * res, lean_object ** holeptr) {
    lean_object * cur = res;
    for (;;) {
        lean_cctx_assert(lean_is_ctor(cur));
        lean_cctx_assert(lean_is_exclusive(cur));
        unsigned field = lean_cctx_get_path_idx(cur);
        lean_cctx_assert(field < lean_ctor_num_objs(cur));
        if (lean_ctor_obj_cptr(cur) + field == holeptr) {
            break;
        }
        cur = lean_ctor_get(cur, field);
    }
}
#else
static inline void lean_cctx_debug_check_unique_spine(lean_object * res, lean_object ** holeptr) {
    (void)res;
    (void)holeptr;
}
#endif

/*
 * Turn the constructor returned by `f(sentinel)` into an exclusive path node:
 * clone with trailing path index = `holeIdx`, then drop the temporary.
 * Consumes `built`. `holeIdx` must be the boxed object slot of the sentinel.
 */
static lean_object * lean_cctx_adopt_frame(lean_object * built, size_t holeIdx) {
    if (!lean_is_ctor(built)) {
        lean_internal_panic("lean_cctx: denotation did not return a constructor");
    }
    unsigned n = lean_ctor_num_objs(built);
    if (holeIdx >= n || lean_ctor_get(built, holeIdx) != g_cctx_hole) {
        lean_internal_panic(
            "lean_cctx: holeIdx is not a boxed hole slot "
            "(unboxed/scalar holes are unsupported)");
    }
    uint8_t slot = (uint8_t)holeIdx;
    lean_object * res = lean_ctor_clone_with_path_idx(built, slot);
    lean_dec(built);
    lean_object ** hole = lean_ctor_obj_cptr(res) + slot;
    return lean_cctx_mk_handle(res, hole);
}

/* Path-driven copy following per-node path indices. Consumes res. */
static lean_object * lean_cctx_copy(lean_object * res, lean_object ** holeptr,
                                    lean_object *** newholeptr) {
    lean_object * cres = NULL;
    lean_object ** next = NULL;
    lean_object * cur = res;
    for (;;) {
        lean_cctx_assert(lean_is_ctor(cur));
        unsigned field = lean_cctx_get_path_idx(cur);
        lean_cctx_assert(field < lean_ctor_num_objs(cur));
        lean_object * b = cur;
        lean_object * c = lean_ctor_shallow_copy(b);
        if (next == NULL) {
            cres = c;
        } else {
            lean_dec(*next);
            *next = c;
        }
        next = lean_ctor_obj_cptr(c) + field;
        if (lean_ctor_obj_cptr(b) + field == holeptr) {
            break;
        }
        cur = lean_ctor_get(b, field);
    }
    lean_cctx_assert(next != NULL);
    *newholeptr = next;
    lean_dec(res);
    return cres;
}

static lean_object * lean_cctx_copy_apply(lean_object * res, lean_object ** holeptr,
                                         lean_object * child) {
    lean_object ** newhole = NULL;
    lean_object * cres = lean_cctx_copy(res, holeptr, &newhole);
    *newhole = child;
    return cres;
}

/* Public context API. */

LEAN_EXPORT lean_object * lean_cctx_empty(void) {
    lean_cctx_require_init();
    return lean_box(0);
}

/*
 * Evaluate denotation `f` at the hole sentinel so Lean allocates the real
 * constructor layout (including unboxed scalar siblings). Consumes `f`.
 */
LEAN_EXPORT lean_object * lean_cctx_mk(size_t holeIdx, lean_object * f) {
    lean_cctx_require_init();
    lean_inc(g_cctx_hole);
    lean_object * built = lean_apply_1(f, g_cctx_hole);
    return lean_cctx_adopt_frame(built, holeIdx);
}

/*
 * Fill the hole with `child`, consuming the context handle.
 *
 * Exclusive `res` (lean_is_exclusive; Lean RC==1): O(1) in-place hole write.
 * Shared / persistent / MT `res` (not exclusive; RC==0 is persistent): copy
 * the constructor path using per-node path indices, then fill the copy.
 * Matches Koka's hybrid cctx. Unique apply never walks a flat path array.
 */
LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c)) {
        return child;
    }
    lean_object * res = lean_cctx_get_res(c);
    lean_object ** hole = lean_cctx_get_hole(c);

    lean_inc(res);
    lean_dec(c);

    if (lean_is_exclusive(res)) {
        lean_cctx_debug_check_unique_spine(res, hole);
        *hole = child;
        return res;
    } else {
        return lean_cctx_copy_apply(res, hole, child);
    }
}

/*
 * CCtx.toFun is deliberately declared in Lean as
 *
 *   def toFun (c : CCtx α β) : β → α := c.den
 *
 * rather than as a structure projection. LCNF unfolds non-builtin projections,
 * which would bypass the @[extern] implementation.
 *
 * Although the Lean declaration appears to take one value argument and return
 * a function, the compiler eta-expands the function-valued result. Its native
 * extern ABI therefore has arity two and receives both `c` and `x`; the type
 * arguments are erased. A saturated call `c.toFun x` reaches this entry point
 * directly. A partial application `c.toFun` is represented by a Lean PAP that
 * captures `c` and eventually invokes the same entry point. Reusing that PAP
 * shares the context, so lean_cctx_apply takes its path-copy branch.
 */
LEAN_EXPORT lean_object * lean_cctx_to_fun(lean_object * c, lean_object * x) {
    return lean_cctx_apply(c, x);
}

/*
 * Place `c2` in the hole of `c1`, consuming both handles.
 *
 * Empty `c2` returns `c1`. Otherwise: if `c2.res` is shared, path-copy it so
 * the hole address points into an exclusive spine, then apply `c1` to that
 * spine (itself exclusive or path-copied inside apply). Exclusive compose is
 * O(1) linking; shared compose path-copies then links.
 */
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c2)) {
        return c1;
    }

    lean_object * c2_res = lean_cctx_get_res(c2);
    lean_object ** c2_hole = lean_cctx_get_hole(c2);

    /* Transfer ownership of res out of c2 without mutating a possibly-shared handle. */
    lean_inc(c2_res);
    lean_dec(c2);

    /* If c2.res is shared, copy it first so the hole address is into an exclusive spine. */
    if (!lean_is_exclusive(c2_res)) {
        lean_object ** newhole = NULL;
        lean_object * copied = lean_cctx_copy(c2_res, c2_hole, &newhole);
        c2_res = copied;
        c2_hole = newhole;
    }

    lean_object * new_res = lean_cctx_apply(c1, c2_res);
    return lean_cctx_mk_handle(new_res, c2_hole);
}

/* Test-only entry points. */

LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c)) {
        return child;
    }
    lean_object * res = lean_cctx_get_res(c);
    lean_inc(res); /* force shared; spare ref cleaned up after apply */
    lean_object * result = lean_cctx_apply(c, child);
    lean_dec(res);
    return result;
}

LEAN_EXPORT lean_object * lean_cctx_test_share_compose(lean_object * c1, lean_object * c2) {
    lean_cctx_require_init();
    lean_object * spare1 = NULL;
    lean_object * spare2 = NULL;
    if (!lean_cctx_is_empty(c1)) {
        spare1 = lean_cctx_get_res(c1);
        lean_inc(spare1);
    }
    if (!lean_cctx_is_empty(c2)) {
        spare2 = lean_cctx_get_res(c2);
        lean_inc(spare2);
    }
    lean_object * result = lean_cctx_compose(c1, c2);
    if (spare1 != NULL) lean_dec(spare1);
    if (spare2 != NULL) lean_dec(spare2);
    return result;
}
