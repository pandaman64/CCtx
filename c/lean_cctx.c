#include "lean_cctx.h"
#include <string.h>
#include <assert.h>

/* Development invariants (stripped under NDEBUG), same style as lean.h. */
#define lean_cctx_assert(x) assert(x)

/*
 * Non-empty CCtx handle layout (Minamide tuple):
 *   lean_alloc_ctor(0, 1, sizeof(size_t))
 *     objs[0]              = res
 *     usize @ word index 1 = hole_addr (uintptr_t)
 *
 * Empty CCtx: lean_box(0)
 *
 * Path index: each constructor on the path from `res` to the hole stores the
 * next boxed field index in the last byte of its size-class allocation
 * (`*((uint8_t*)o + lean_object_byte_size(o) - 1)`). Lean heap ctors do not
 * record the requested scalar size in the header, so path-copy recovers the
 * index from the slot end. Unique apply/compose never read it; shared
 * path-copy walks it Koka-style.
 *
 * Representation costs (not semantic bugs):
 * - Path nodes are often one size class larger than a normal Lean constructor
 *   of the same shape; apply leaves that layout on the result spine (Lean has
 *   no spare header field like Koka's `_field_idx`).
 * - Adopt sizes from `lean_object_byte_size` (slot) then +1, so when the Lean
 *   source already had alignment pad we may bump an extra size class.
 * - Path bytes sit in the size-class trailing region and affect sharecommon
 *   (ctors memcmp the whole slot) the same way as the size-class cost above.
 *
 * Hole sentinel lives only inside C-owned path nodes; Lean never constructs
 * values containing it. Overwriting the hole does not `dec` the sentinel.
 *
 * Spine invariant (Leijen & Lorenzen "unique linear chain"): constructors
 * along the path from `res` to the hole are owned solely through `res` and
 * must not be aliased elsewhere. The public Lean API does not expose path
 * nodes. Exclusive apply/compose only test lean_is_exclusive(res); mid-spine
 * sharing would make the weak hole pointer and in-place update unsound.
 * Non-path (sibling) fields may be shared freely.
 */

static lean_object * g_cctx_hole = NULL;
static int g_cctx_initialized = 0;

LEAN_EXPORT void lean_initialize_cctx(void) {
    if (g_cctx_initialized) return;
    g_cctx_hole = lean_alloc_ctor(0, 0, 0);
    lean_mark_persistent(g_cctx_hole);
    g_cctx_initialized = 1;
}

static inline void lean_cctx_ensure_init(void) {
    if (!g_cctx_initialized) lean_initialize_cctx();
}

static inline int lean_cctx_is_empty(lean_object * c) {
    return lean_is_scalar(c);
}

static inline lean_object * lean_cctx_get_res(lean_object * c) {
    return lean_ctor_get(c, 0);
}

static inline uintptr_t lean_cctx_get_hole(lean_object * c) {
    return (uintptr_t)lean_ctor_get_usize(c, 1);
}

static lean_object * lean_cctx_mk_handle(lean_object * res, uintptr_t hole) {
    lean_object * c = lean_alloc_ctor(0, 1, sizeof(size_t));
    lean_ctor_set(c, 0, res);
    lean_ctor_set_usize(c, 1, (size_t)hole);
    return c;
}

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

LEAN_EXPORT lean_object * lean_cctx_empty(void) {
    lean_cctx_ensure_init();
    return lean_box(0);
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
    uintptr_t hole = (uintptr_t)(lean_ctor_obj_cptr(res) + slot);
    return lean_cctx_mk_handle(res, hole);
}

/*
 * Evaluate denotation `f` at the hole sentinel so Lean allocates the real
 * constructor layout (including unboxed scalar siblings). Consumes `f`.
 */
LEAN_EXPORT lean_object * lean_cctx_mk(size_t holeIdx, lean_object * f) {
    lean_cctx_ensure_init();
    lean_inc(g_cctx_hole);
    lean_object * built = lean_apply_1(f, g_cctx_hole);
    return lean_cctx_adopt_frame(built, holeIdx);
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

LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child) {
    lean_cctx_ensure_init();
    if (lean_cctx_is_empty(c)) {
        return child;
    }
    lean_object * res = lean_cctx_get_res(c);
    uintptr_t hole = lean_cctx_get_hole(c);

    lean_inc(res);
    lean_dec(c);

    if (lean_is_exclusive(res)) {
        lean_cctx_debug_check_unique_spine(res, (lean_object **)(uintptr_t)hole);
        *((lean_object **)(uintptr_t)hole) = child;
        return res;
    } else {
        return lean_cctx_copy_apply(res, (lean_object **)(uintptr_t)hole, child);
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

LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2) {
    lean_cctx_ensure_init();
    if (lean_cctx_is_empty(c2)) {
        return c1;
    }

    lean_object * c2_res = lean_cctx_get_res(c2);
    uintptr_t c2_hole = lean_cctx_get_hole(c2);

    /* Transfer ownership of res out of c2 without mutating a possibly-persistent handle. */
    lean_inc(c2_res);
    lean_dec(c2);

    /* If c2.res is shared, copy it first so the hole address is into an exclusive spine. */
    if (!lean_is_exclusive(c2_res)) {
        lean_object ** newhole = NULL;
        lean_object * copied = lean_cctx_copy(c2_res, (lean_object **)(uintptr_t)c2_hole, &newhole);
        c2_res = copied;
        c2_hole = (uintptr_t)newhole;
    }

    lean_object * new_res = lean_cctx_apply(c1, c2_res);
    return lean_cctx_mk_handle(new_res, c2_hole);
}

LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child) {
    lean_cctx_ensure_init();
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
    lean_cctx_ensure_init();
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
