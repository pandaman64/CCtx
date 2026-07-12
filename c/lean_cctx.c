#include "lean_cctx.h"
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

#define lean_cctx_assert(x) assert(x)

/*
 * Non-empty CCtx handle layout:
 *   lean_alloc_ctor(0, 1, sizeof(size_t) + 1 + LEAN_CCTX_PATH_MAX)
 *     objs[0]              = res
 *     usize @ word index 1 = hole_addr (uintptr_t)
 *     uint8 @ byte offset sizeof(void*)+sizeof(size_t) = path_len
 *     following bytes      = path[path_len]
 *
 * Empty CCtx: lean_box(0)
 *
 * Hole sentinel lives only inside C-allocated ctors; Lean never constructs
 * values containing it.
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

static inline size_t lean_cctx_path_len_offset(void) {
    return sizeof(void *) + sizeof(size_t);
}

static inline size_t lean_cctx_path_data_offset(void) {
    return lean_cctx_path_len_offset() + 1;
}

static inline size_t lean_cctx_scalar_sz(void) {
    return sizeof(size_t) + 1 + LEAN_CCTX_PATH_MAX;
}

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

static inline uint8_t lean_cctx_get_path_len(lean_object * c) {
    return lean_ctor_get_uint8(c, lean_cctx_path_len_offset());
}

static inline uint8_t const * lean_cctx_get_path(lean_object * c) {
    return (uint8_t const *)lean_ctor_obj_cptr(c) + lean_cctx_path_data_offset();
}

static lean_object * lean_cctx_mk_handle(lean_object * res, uintptr_t hole,
                                         uint8_t const * path, unsigned path_len) {
    if (path_len > LEAN_CCTX_PATH_MAX) {
        fprintf(stderr, "lean_cctx: path length %u exceeds LEAN_CCTX_PATH_MAX\n", path_len);
        abort();
    }
    lean_object * c = lean_alloc_ctor(0, 1, lean_cctx_scalar_sz());
    lean_ctor_set(c, 0, res);
    lean_ctor_set_usize(c, 1, (size_t)hole);
    lean_ctor_set_uint8(c, lean_cctx_path_len_offset(), (uint8_t)path_len);
    memcpy((uint8_t *)lean_ctor_obj_cptr(c) + lean_cctx_path_data_offset(), path, path_len);
    return c;
}

LEAN_EXPORT lean_object * lean_cctx_empty(void) {
    lean_cctx_ensure_init();
    return lean_box(0);
}

LEAN_EXPORT size_t lean_cctx_field_addr(b_lean_obj_arg x, size_t i) {
    lean_cctx_assert(lean_is_ctor(x));
    lean_cctx_assert(i < lean_ctor_num_objs(x));
    return (size_t)(uintptr_t)(lean_ctor_obj_cptr(x) + i);
}

/*
 * Build an N-field ctor with hole at holeIdx; xs[0..N-2] are non-hole fields
 * in ascending index order. Consumes the xs entries (moved into the ctor).
 */
static lean_object * lean_cctx_mk_n(uint8_t tag, unsigned n,
                                    lean_object ** xs, size_t holeIdx) {
    lean_cctx_ensure_init();
    lean_cctx_assert(n >= 1 && n <= 8);
    lean_cctx_assert(holeIdx < n);
    lean_cctx_assert(tag <= LeanMaxCtorTag);

    lean_object * res = lean_alloc_ctor(tag, n, 0);
    unsigned vi = 0;
    for (unsigned i = 0; i < n; i++) {
        if (i == (unsigned)holeIdx) {
            lean_ctor_set(res, i, g_cctx_hole);
        } else {
            lean_ctor_set(res, i, xs[vi++]);
        }
    }
    lean_cctx_assert(vi == n - 1);

    uintptr_t hole = (uintptr_t)(lean_ctor_obj_cptr(res) + holeIdx);
    uint8_t path1 = (uint8_t)holeIdx;
    return lean_cctx_mk_handle(res, hole, &path1, 1);
}

LEAN_EXPORT lean_object * lean_cctx_mk1(uint8_t tag, size_t holeIdx, lean_object * f) {
    lean_dec(f);
    return lean_cctx_mk_n(tag, 1, NULL, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk2(uint8_t tag, lean_object * x0, size_t holeIdx,
                                        lean_object * f) {
    lean_dec(f);
    lean_object * xs[1] = { x0 };
    return lean_cctx_mk_n(tag, 2, xs, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk3(uint8_t tag, lean_object * x0, lean_object * x1,
                                        size_t holeIdx, lean_object * f) {
    lean_dec(f);
    lean_object * xs[2] = { x0, x1 };
    return lean_cctx_mk_n(tag, 3, xs, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk4(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, size_t holeIdx, lean_object * f) {
    lean_dec(f);
    lean_object * xs[3] = { x0, x1, x2 };
    return lean_cctx_mk_n(tag, 4, xs, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk5(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, size_t holeIdx,
                                        lean_object * f) {
    lean_dec(f);
    lean_object * xs[4] = { x0, x1, x2, x3 };
    return lean_cctx_mk_n(tag, 5, xs, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk6(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        size_t holeIdx, lean_object * f) {
    lean_dec(f);
    lean_object * xs[5] = { x0, x1, x2, x3, x4 };
    return lean_cctx_mk_n(tag, 6, xs, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk7(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, size_t holeIdx, lean_object * f) {
    lean_dec(f);
    lean_object * xs[6] = { x0, x1, x2, x3, x4, x5 };
    return lean_cctx_mk_n(tag, 7, xs, holeIdx);
}

LEAN_EXPORT lean_object * lean_cctx_mk8(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, lean_object * x6, size_t holeIdx,
                                        lean_object * f) {
    lean_dec(f);
    lean_object * xs[7] = { x0, x1, x2, x3, x4, x5, x6 };
    return lean_cctx_mk_n(tag, 8, xs, holeIdx);
}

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

/* Path-driven copy of the spine from res to holeptr. Consumes res. */
static lean_object * lean_cctx_copy(lean_object * res, lean_object ** holeptr,
                                    uint8_t const * path, unsigned path_len,
                                    lean_object *** newholeptr) {
    lean_cctx_assert(path_len > 0);
    lean_object * cres = NULL;
    lean_object ** next = NULL;
    lean_object * cur = res;
    for (unsigned step = 0; step < path_len; step++) {
        unsigned field = path[step];
        lean_cctx_assert(lean_is_ctor(cur));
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
            lean_cctx_assert(step + 1 == path_len);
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
                                         uint8_t const * path, unsigned path_len,
                                         lean_object * child) {
    lean_object ** newhole = NULL;
    lean_object * cres = lean_cctx_copy(res, holeptr, path, path_len, &newhole);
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
    uint8_t path_buf[LEAN_CCTX_PATH_MAX];
    unsigned path_len = lean_cctx_get_path_len(c);
    memcpy(path_buf, lean_cctx_get_path(c), path_len);

    lean_inc(res);
    lean_dec(c);

    if (lean_is_exclusive(res)) {
        *((lean_object **)(uintptr_t)hole) = child;
        return res;
    } else {
        return lean_cctx_copy_apply(res, (lean_object **)(uintptr_t)hole,
                                    path_buf, path_len, child);
    }
}

LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2) {
    lean_cctx_ensure_init();
    if (lean_cctx_is_empty(c2)) {
        return c1;
    }

    lean_object * c2_res = lean_cctx_get_res(c2);
    uintptr_t c2_hole = lean_cctx_get_hole(c2);
    uint8_t path2[LEAN_CCTX_PATH_MAX];
    unsigned path2_len = lean_cctx_get_path_len(c2);
    memcpy(path2, lean_cctx_get_path(c2), path2_len);

    /* Transfer ownership of res out of c2 without mutating a possibly-persistent handle. */
    lean_inc(c2_res);
    lean_dec(c2);

    /* If c2.res is shared, copy it first so the hole address is into an exclusive spine. */
    if (!lean_is_exclusive(c2_res)) {
        lean_object ** newhole = NULL;
        lean_object * copied = lean_cctx_copy(c2_res, (lean_object **)(uintptr_t)c2_hole,
                                              path2, path2_len, &newhole);
        c2_res = copied;
        c2_hole = (uintptr_t)newhole;
    }

    /* Capture path1 before consuming c1. */
    uint8_t path1[LEAN_CCTX_PATH_MAX];
    unsigned path1_len = 0;
    if (!lean_cctx_is_empty(c1)) {
        path1_len = lean_cctx_get_path_len(c1);
        memcpy(path1, lean_cctx_get_path(c1), path1_len);
    }

    lean_object * new_res = lean_cctx_apply(c1, c2_res);

    unsigned new_len = path1_len + path2_len;
    if (new_len > LEAN_CCTX_PATH_MAX) {
        fprintf(stderr, "lean_cctx: composed path length %u exceeds LEAN_CCTX_PATH_MAX\n", new_len);
        abort();
    }
    uint8_t new_path[LEAN_CCTX_PATH_MAX];
    memcpy(new_path, path1, path1_len);
    memcpy(new_path + path1_len, path2, path2_len);
    return lean_cctx_mk_handle(new_res, c2_hole, new_path, new_len);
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
