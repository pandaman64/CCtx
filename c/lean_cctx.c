#include "lean_cctx.h"
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

#define lean_cctx_assert(x) assert(x)

/*
 * Non-empty CCtx handle layout (Minamide tuple):
 *   lean_alloc_ctor(0, 1, sizeof(size_t))
 *     objs[0]              = res
 *     usize @ word index 1 = hole_addr (uintptr_t)
 *
 * Empty CCtx: lean_box(0)
 *
 * Each constructor on the path from `res` to the hole stores the next boxed
 * field index in the last byte of its allocation
 * (`*((uint8_t*)o + lean_object_byte_size(o) - 1)`). That byte sits past any
 * real unboxed scalar fields / padding. Unique apply/compose never read it;
 * shared path-copy walks it Koka-style.
 *
 * Hole sentinel lives only inside C-owned path nodes; Lean never constructs
 * values containing it. Overwriting the hole does not `dec` the sentinel.
 *
 * Spine invariant (Leijen & Lorenzen "unique linear chain"): constructors
 * along the path from `res` to the hole are owned solely through `res` and
 * must not be aliased elsewhere. Exclusive apply/compose only test
 * lean_is_exclusive(res); mid-spine sharing would make the weak hole
 * pointer and in-place update unsound. Non-path (sibling) fields may be
 * shared freely. Keep mkN / compose establishing this chain, and never
 * expose path nodes as ordinary Lean values.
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
        fprintf(stderr, "lean_cctx: constructor scalar area too large for path index\n");
        abort();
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

static int lean_cctx_find_hole_slot(lean_object * o, unsigned * out_slot) {
    lean_cctx_assert(lean_is_ctor(o));
    unsigned n = lean_ctor_num_objs(o);
    int found = 0;
    unsigned slot = 0;
    for (unsigned i = 0; i < n; i++) {
        if (lean_ctor_get(o, i) == g_cctx_hole) {
            if (found) return 0; /* more than one */
            found = 1;
            slot = i;
        }
    }
    if (!found) return 0;
    *out_slot = slot;
    return 1;
}

/*
 * Turn the constructor returned by `f(sentinel)` into an exclusive path node:
 * clone with trailing path index = boxed slot of the sentinel, then drop the
 * temporary constructor. Consumes `built`.
 */
static lean_object * lean_cctx_adopt_frame(lean_object * built) {
    if (!lean_is_ctor(built)) {
        fprintf(stderr, "lean_cctx: denotation did not return a constructor\n");
        abort();
    }
    unsigned slot = 0;
    if (!lean_cctx_find_hole_slot(built, &slot)) {
        fprintf(stderr,
                "lean_cctx: hole must be a boxed constructor field "
                "(unboxed/scalar holes are unsupported)\n");
        abort();
    }
    lean_object * res = lean_ctor_clone_with_path_idx(built, (uint8_t)slot);
    lean_dec(built);
    uintptr_t hole = (uintptr_t)(lean_ctor_obj_cptr(res) + slot);
    return lean_cctx_mk_handle(res, hole);
}

/*
 * Evaluate denotation `f` at the hole sentinel so Lean allocates the real
 * constructor layout (including unboxed scalar siblings). Consumes `f`.
 */
static lean_object * lean_cctx_mk_from_denotation(lean_object * f) {
    lean_cctx_ensure_init();
    lean_inc(g_cctx_hole);
    lean_object * built = lean_apply_1(f, g_cctx_hole);
    return lean_cctx_adopt_frame(built);
}

LEAN_EXPORT lean_object * lean_cctx_mk1(uint8_t tag, size_t holeIdx, lean_object * f) {
    (void)tag;
    (void)holeIdx;
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk2(uint8_t tag, lean_object * x0, size_t holeIdx,
                                        lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk3(uint8_t tag, lean_object * x0, lean_object * x1,
                                        size_t holeIdx, lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    lean_dec(x1);
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk4(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, size_t holeIdx, lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    lean_dec(x1);
    lean_dec(x2);
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk5(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, size_t holeIdx,
                                        lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    lean_dec(x1);
    lean_dec(x2);
    lean_dec(x3);
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk6(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        size_t holeIdx, lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    lean_dec(x1);
    lean_dec(x2);
    lean_dec(x3);
    lean_dec(x4);
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk7(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, size_t holeIdx, lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    lean_dec(x1);
    lean_dec(x2);
    lean_dec(x3);
    lean_dec(x4);
    lean_dec(x5);
    return lean_cctx_mk_from_denotation(f);
}

LEAN_EXPORT lean_object * lean_cctx_mk8(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, lean_object * x6, size_t holeIdx,
                                        lean_object * f) {
    (void)tag;
    (void)holeIdx;
    lean_dec(x0);
    lean_dec(x1);
    lean_dec(x2);
    lean_dec(x3);
    lean_dec(x4);
    lean_dec(x5);
    lean_dec(x6);
    return lean_cctx_mk_from_denotation(f);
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
        *((lean_object **)(uintptr_t)hole) = child;
        return res;
    } else {
        return lean_cctx_copy_apply(res, (lean_object **)(uintptr_t)hole, child);
    }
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
