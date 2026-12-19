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
 * Logically, `CCtx α β` denotes a function `β → α`.
 *
 * At runtime, the empty context is the immediate scalar `lean_box(0)` and
 * needs no allocation. A non-empty context is a Lean external object whose C
 * payload contains:
 *
 * - `res`: an owning reference to the root of the partially built value; and
 * - `hole`: a non-owning interior pointer to that value's distinguished boxed
 *   slot (the hole pointer).
 *
 * The external object's finalizer releases `res`. Its `foreach` callback
 * exposes `res` so that, when the handle is marked multi-threaded or
 * persistent, Lean can mark `res` the same way. `hole` is not a separate
 * owned reference: it must always point into a constructor reachable from
 * `res`. Lean objects do not move, so this interior pointer remains valid for
 * the lifetime of `res`.
 *
 * Keeping the hole pointer directly makes exclusive application and
 * composition O(1), independent of context depth. Shared contexts instead
 * copy the constructor spine.
 *
 * ## Creating contexts
 *
 * The `cctx` elaborator decomposes the path from the result root to the hole
 * into constructor frames and composes them from outside in. For example,
 * `cctx xs => 1 :: 2 :: xs` consists of a frame for `1 :: hole1` composed
 * with a frame for `2 :: hole2`: composition fills `hole1` with the second
 * frame and leaves `hole2` as the context's distinguished hole.
 *
 * The elaborator establishes the representation invariants: the source hole
 * occurs exactly once; every node on the path from the root to the hole is a
 * constructor application; and each path index names the correct boxed object
 * slot along that path. For each frame, it emits a call to
 *
 *     CCtx.internalMk holeIdx (fun hole =>
 *       Ty.constructor v1 ... vi hole w1 ... wj)
 *
 * where `holeIdx` is the hole's index among boxed object slots, not necessarily
 * its source-field index. The distinction matters when preceding fields are
 * erased or stored unboxed. If the constructor has more object fields than fit
 * in one constructor object, Lean stores the extras in a chain of spill
 * objects; `holeIdx` is then the slot on the spill object that holds the hole.
 * Only boxed holes are supported because application updates the hole through
 * a `lean_object **`; scalar holes would require layout-dependent sizes and
 * writes.
 *
 * Calling `internalMk` directly bypasses these checks. That can make the
 * native representation disagree with its Lean denotation, violate the
 * representation invariants, and cause memory unsafety in native code.
 *
 * `internalMk` applies the frame function to a persistent, private sentinel.
 * This lets Lean allocate the real constructor layout, including any unboxed
 * scalar siblings, instead of reproducing that layout in this library. It
 * then copies the constructor into the extended representation below.
 *
 * ## Per-node path metadata
 *
 * A hole pointer identifies the end of the spine, but not how to reach it
 * from `res`. Shared contexts therefore store a path index on every
 * constructor node of the spine. Each index names the boxed field that holds
 * the next spine node, or the final hole slot. Spill objects on the path to a
 * spilled hole are ordinary constructor nodes and carry the same trailing
 * path-index byte.
 *
 * A normal Lean constructor allocation has this shape:
 *
 *     +--------+--------------+---------------+-------------------+
 *     | header | boxed fields | scalar fields | allocator padding |
 *     +--------+--------------+---------------+-------------------+
 *
 * Lean exposes the allocation's byte size, but this library does not know
 * where the scalar-field data ends and allocator padding begins. To add a
 * path-index byte safely, it copies the constructor while requesting one
 * extra byte beyond the old allocation size. The new allocation is larger and
 * may include additional padding:
 *
 *     +--------+--------------+------------------------------+--------------------+------------+
 *     | header | boxed fields | copied scalar area / padding | additional padding | path index |
 *     +--------+--------------+------------------------------+--------------------+------------+
 *
 * Because the exact scalar-data size is unknown, the copy preserves the old
 * scalar area together with its padding, then writes the path index at the
 * last byte of the new allocation. That extra byte remains in the
 * constructors after the hole is filled. This is safe when operations access
 * fields according to the declared constructor layout and ignore the
 * additional allocation bytes.
 *
 * Storing path metadata in the nodes avoids a flat path array on exclusive
 * updates. The cost is a larger allocation for every constructor frame. In
 * the future, the `cctx` elaborator could detect the exact scalar-data size
 * and pass it to `internalMk`, so `internalMk` can reuse an existing padding
 * byte when available instead of always copying into a larger allocation.
 *
 * ## Application, composition, and sharing
 *
 * The native operations consume their context arguments. After transferring
 * `res` out of the external handle, Lean reference counting tells whether
 * `res` is still exclusive.
 *
 * Applying `ctx ++. x` works as follows:
 *
 * - If `ctx` is the empty context, return `x`.
 * - If `res` is exclusive, write `x` directly to `*hole` and return `res`.
 * - Otherwise, copy the constructor spine, fill the copied hole, and return
 *   the copied root.
 *
 * Composing `ctx1 ++ ctx2` places `ctx2` in the hole of `ctx1`:
 *
 * - If either context is empty, return the other.
 * - Otherwise, if `ctx2`'s `res` is shared, copy `ctx2`'s spine first so the
 *   linked inner spine is exclusive.
 * - Apply `ctx1` to that inner `res`, which either updates `ctx1` in place or
 *   copies its spine, and return a handle whose root is the result and whose
 *   hole is `ctx2`'s (possibly copied) hole pointer.
 *
 * Copying follows the per-node path indices from the root to the recorded
 * hole pointer and shallow-copies each constructor on that path. Off-spine
 * boxed siblings remain shared through reference-count increments. Copying
 * one spine is O(N) in its length; composing two shared contexts is
 * O(N1 + N2).
 *
 * ## Spine invariant: the "unique linear chain"
 *
 * A valid non-empty context satisfies:
 *
 * - `res` owns the root constructor;
 * - each later constructor on the spine is owned only through the preceding
 *   spine field;
 * - following each node's path index from `res` reaches exactly the recorded
 *   hole pointer; and
 * - before application, `*hole` holds the hole sentinel.
 *
 * Thus, after consuming the only reference to the handle and finding the root
 * `res` exclusive, every constructor down to the hole is exclusive, and an
 * in-place write cannot be observed through an alias. Off-spine siblings fall
 * outside this invariant and may be shared.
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

/* Shallow-copy `o`: bump RC on boxed fields, memcpy scalars (incl. path index). */
static lean_object * lean_cctx_copy_constructor(lean_object * o) {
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

/*
 * Copy `o` with room for another byte, then write `path_idx` at the end of
 * the new object. Used when adopting a Lean-built constructor that does not
 * yet carry a path index.
 */
 static lean_object * lean_cctx_copy_constructor_with_path_idx(lean_object * o, uint8_t path_idx) {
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

/* Last object slot of a constructor that overflowed into spill objects. */
#define LEAN_CCTX_SPILL_LINK_IDX ((uint8_t)(LEAN_MAX_CTOR_NUM_OBJS - 1))

static int lean_cctx_hole_at(lean_object * o, uint8_t hole_idx) {
    return lean_is_ctor(o) && hole_idx < lean_ctor_num_objs(o) &&
           lean_ctor_get(o, hole_idx) == g_cctx_hole;
}

/*
 * Locate the object that holds the hole sentinel at `hole_idx`.
 * If it is not a direct field of `built`, follow spill links. Writes the
 * number of spill links followed into `*spill_depth`.
 */
static lean_object * lean_cctx_find_hole_obj(lean_object * built, uint8_t hole_idx,
                                           unsigned * spill_depth) {
    if (lean_cctx_hole_at(built, hole_idx)) {
        *spill_depth = 0;
        return built;
    }
    lean_object * cur = built;
    unsigned depth = 0;
    while (lean_is_ctor(cur) &&
           lean_ctor_num_objs(cur) == LEAN_MAX_CTOR_NUM_OBJS) {
        cur = lean_ctor_get(cur, LEAN_CCTX_SPILL_LINK_IDX);
        depth++;
        if (lean_cctx_hole_at(cur, hole_idx)) {
            *spill_depth = depth;
            return cur;
        }
    }
    lean_internal_panic(
        "lean_cctx: hole_idx is not a boxed hole slot "
        "(unboxed/scalar holes are unsupported)");
}

/*
 * Turn the constructor returned by `f(sentinel)` into an exclusive spine
 * node: copy it with a trailing path index, then drop the temporary.
 * Consumes `built`. `hole_idx` must be the boxed object slot of the sentinel
 * on the constructor, or on a spill object reached by following spill links.
 * Each object on that spill path receives its own trailing path-index byte.
 */
static lean_object * lean_cctx_adopt_frame(lean_object * built, uint8_t hole_idx) {
    if (!lean_is_ctor(built)) {
        lean_internal_panic("lean_cctx: denotation did not return a constructor");
    }
    unsigned spill_depth = 0;
    lean_object * hole_obj = lean_cctx_find_hole_obj(built, hole_idx, &spill_depth);
    (void)hole_obj;
    uint8_t root_idx = spill_depth == 0 ? hole_idx : LEAN_CCTX_SPILL_LINK_IDX;
    lean_object * res = lean_cctx_copy_constructor_with_path_idx(built, root_idx);
    lean_object * src = built;
    lean_object * dst = res;
    for (unsigned d = 0; d < spill_depth; d++) {
        lean_object * src_spill = lean_ctor_get(src, LEAN_CCTX_SPILL_LINK_IDX);
        uint8_t idx = (d + 1 == spill_depth) ? hole_idx : LEAN_CCTX_SPILL_LINK_IDX;
        lean_object * dst_spill = lean_cctx_copy_constructor_with_path_idx(src_spill, idx);
        lean_dec(lean_ctor_get(dst, LEAN_CCTX_SPILL_LINK_IDX));
        lean_ctor_set(dst, LEAN_CCTX_SPILL_LINK_IDX, dst_spill);
        src = src_spill;
        dst = dst_spill;
    }
    lean_dec(built);
    lean_object ** hole = lean_ctor_obj_cptr(dst) + hole_idx;
    return lean_cctx_mk_handle(res, hole);
}

/*
 * Copy the constructor spine from `res` down to `holeptr`, following each
 * node's path index. Consumes `res`. Returns the copied root and writes the
 * address of the copied hole into `*newholeptr`. Off-spine boxed siblings
 * remain shared through reference-count increments.
 */
static lean_object * lean_cctx_copy_spine(lean_object * res, lean_object ** holeptr,
                                         lean_object *** newholeptr) {
    lean_cctx_assert(holeptr != NULL && *holeptr == g_cctx_hole);
    lean_cctx_assert(newholeptr != NULL);
    /* The root node of the copied spine. */
    lean_object * cres = NULL;
    /* Pointer to the field at the path index of the current copied node. */
    lean_object ** cfieldptr = NULL;
    /* Current node on the original spine. */
    lean_object * cur = res;
    for (;;) {
        lean_cctx_assert(lean_is_ctor(cur));
        unsigned field = lean_cctx_get_path_idx(cur);
        lean_cctx_assert(field < lean_ctor_num_objs(cur));
        /* Copy the current node. */
        lean_object * ccur = lean_cctx_copy_constructor(cur);
        if (cfieldptr == NULL) {
            cres = ccur;
        } else {
            lean_dec(*cfieldptr);
            *cfieldptr = ccur;
        }
        cfieldptr = lean_ctor_obj_cptr(ccur) + field;
        if (lean_ctor_obj_cptr(cur) + field == holeptr) {
            break;
        }
        cur = lean_ctor_get(cur, field);
    }
    /* `cfieldptr` now points to the hole in the copied spine. */
    lean_cctx_assert(cfieldptr != NULL && *cfieldptr == g_cctx_hole);
    *newholeptr = cfieldptr;
    lean_dec(res);
    return cres;
}

static lean_object * lean_cctx_copy_apply(lean_object * res, lean_object ** holeptr,
                                         lean_object * child) {
    lean_object ** newhole = NULL;
    lean_object * cres = lean_cctx_copy_spine(res, holeptr, &newhole);
    *newhole = child;
    return cres;
}

/* Public context API. */

/* The empty context. */
LEAN_EXPORT lean_object * lean_cctx_empty(void) {
    lean_cctx_require_init();
    return lean_box(0);
}

/*
 * Build a one-frame context (`CCtx.internalMk`). Consumes `f`.
 *
 * Applies `f` to the hole sentinel so Lean allocates the real constructor
 * layout (including unboxed scalar siblings), then adopts that constructor.
 * `hole_idx` must be the boxed object slot holding the sentinel, either on
 * the constructor itself or on a spill object reached from it.
 */
LEAN_EXPORT lean_object * lean_cctx_mk(uint8_t hole_idx, lean_object * f) {
    lean_cctx_require_init();
    lean_inc(g_cctx_hole);
    lean_object * built = lean_apply_1(f, g_cctx_hole);
    return lean_cctx_adopt_frame(built, hole_idx);
}

/*
 * Build a trivial-structure frame (`CCtx.internalTrivialMk`). Consumes `f`.
 *
 * Lean erases trivial impure structures at runtime, so the frame is the empty
 * (identity) context. The Lean denotation remains `f`.
 */
LEAN_EXPORT lean_object * lean_cctx_trivial_mk(lean_object * f) {
    lean_cctx_require_init();
    lean_dec(f);
    return lean_cctx_empty();
}

/*
 * Fill the hole with `child`, consuming the context handle.
 *
 * If `res` is exclusive, write `child` to `*hole` in place and return `res`.
 * Otherwise, copy the spine and fill the copied hole with `child`.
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
        lean_cctx_assert(*hole == g_cctx_hole);
        *hole = child;
        return res;
    } else {
        return lean_cctx_copy_apply(res, hole, child);
    }
}

/*
 * Place `c2` in the hole of `c1`, consuming both handles (`c1 ++ c2`).
 *
 * If either context is empty, return the other. Otherwise, if `c2`'s `res` is
 * shared, copy its spine first so the linked spine remains exclusive. Then
 * apply `c1` to that `res` and return a handle whose root is the result and
 * whose hole is `c2`'s (possibly copied) hole pointer.
 */
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c1)) {
        return c2;
    }
    if (lean_cctx_is_empty(c2)) {
        return c1;
    }

    lean_object * c2_res = lean_cctx_get_res(c2);
    lean_object ** c2_hole = lean_cctx_get_hole(c2);

    lean_inc(c2_res);
    lean_dec(c2);

    /* If c2.res is shared, copy its spine first to maintain the spine invariant. */
    if (!lean_is_exclusive(c2_res)) {
        lean_object ** newhole = NULL;
        lean_object * copied = lean_cctx_copy_spine(c2_res, c2_hole, &newhole);
        c2_res = copied;
        c2_hole = newhole;
    }

    lean_object * new_res = lean_cctx_apply(c1, c2_res);
    return lean_cctx_mk_handle(new_res, c2_hole);
}

/*
 * Native entry for `CCtx.toFun`:
 *
 *   def toFun (c : CCtx α β) : β → α := c.den
 *
 * Lean compiles that curried type to a C function of two arguments, so this
 * is observationally the same as `lean_cctx_apply`.
 */
LEAN_EXPORT lean_object * lean_cctx_to_fun(lean_object * c, lean_object * x) {
    return lean_cctx_apply(c, x);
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
