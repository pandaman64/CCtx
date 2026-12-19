#include "lean_cctx.h"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <assert.h>
#include <limits.h>

/*
 * Path indices live on the CCtx handle (not in constructors).
 * Representation: linked exclusive chunks; each chunk is a circular byte
 * buffer of capacity LEAN_CCTX_PATH_CHUNK_SIZE. Concat merges onto the longer
 * path when |L|+|R| fits in one chunk; otherwise splices the rings in O(1).
 */
#define LEAN_CCTX_PATH_CHUNK_SIZE 64
/* Last object slot of a constructor that overflowed into spill objects. */
#define LEAN_CCTX_SPILL_LINK_IDX ((uint8_t)(LEAN_MAX_CTOR_NUM_OBJS - 1))

#ifndef LEAN_CCTX_PATH_STATS
#define LEAN_CCTX_PATH_STATS 0
#endif

/* Development invariants (stripped under NDEBUG), same style as lean.h. */
#define lean_cctx_assert(x) assert(x)

#if LEAN_CCTX_PATH_STATS
typedef struct {
    size_t ctor_copy;
    size_t path_alloc;
    size_t path_free;
    size_t path_bytes_alloc;
    size_t path_bytes_copied;
    size_t path_retain;
    size_t path_release;
    size_t path_iter_nodes;
    size_t live_path_bytes;
    size_t peak_path_bytes;
} lean_cctx_stats_t;

static lean_cctx_stats_t g_cctx_stats;

static void lean_cctx_stats_note_live(size_t delta, int add) {
    if (add) {
        g_cctx_stats.live_path_bytes += delta;
        if (g_cctx_stats.live_path_bytes > g_cctx_stats.peak_path_bytes) {
            g_cctx_stats.peak_path_bytes = g_cctx_stats.live_path_bytes;
        }
    } else if (g_cctx_stats.live_path_bytes >= delta) {
        g_cctx_stats.live_path_bytes -= delta;
    } else {
        g_cctx_stats.live_path_bytes = 0;
    }
}

#define LEAN_CCTX_STAT_INC(field) do { g_cctx_stats.field++; } while (0)
#define LEAN_CCTX_STAT_ADD(field, n) do { g_cctx_stats.field += (n); } while (0)
#else
#define LEAN_CCTX_STAT_INC(field) ((void)0)
#define LEAN_CCTX_STAT_ADD(field, n) ((void)0)
#endif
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
 *     CCtx.internalMk holeIdx spillDepth (fun hole =>
 *       Ty.constructor v1 ... vi hole w1 ... wj)
 *
 * where `holeIdx` is the hole's index among boxed object slots, not necessarily
 * its source-field index. The distinction matters when preceding fields are
 * erased or stored unboxed. If the constructor has more object fields than fit
 * in one constructor object, Lean stores the extras in a chain of spill
 * objects; `spillDepth` is the number of spill links to follow before
 * `holeIdx`, or 0 when the hole lives on the constructor object itself. Only
 * boxed holes are supported because application updates the hole through a
 * `lean_object **`; scalar holes would require layout-dependent sizes and
 * writes.
 *
 * Calling `internalMk` directly bypasses these checks. That can make the
 * native representation disagree with its Lean denotation, violate the
 * representation invariants, and cause memory unsafety in native code.
 *
 * `internalMk` applies the frame function to a persistent, private sentinel.
 * This lets Lean allocate the real constructor layout, including any unboxed
 * scalar siblings, instead of reproducing that layout in this library. It
 * then adopts that constructor into the extended representation below.
 *
 * ## Path metadata (handle-owned)
 *
 * Path indices are stored on the external handle as a deque of fixed-size
 * circular chunks (`LEAN_CCTX_PATH_CHUNK_SIZE`), not in constructor padding.
 * A spilled hole contributes one spill-link index per spill object, then the
 * slot on the final spill object. Exclusive `acc ++ frame` appends those
 * indices without copying constructors.
 * Shared apply/compose clones the path and shallow-copies the constructor spine
 * by iterating those indices.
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
 * Copying follows the handle-owned path indices from the root to the recorded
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
 * - following the handle path from `res` reaches exactly the recorded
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

/*
 * Handle-owned path: linked chunks with a circular buffer inside each chunk.
 * If |L|+|R| <= CHUNK_SIZE, merge onto the longer path; otherwise O(1) splice.
 */

typedef uintptr_t lean_cctx_path;

static lean_object * g_cctx_hole = NULL;
static lean_external_class * g_cctx_class = NULL;
static int g_cctx_initialized = 0;

static void * lean_cctx_malloc(size_t size) {
    void * p = malloc(size);
    if (p == NULL) lean_internal_panic_out_of_memory();
    return p;
}

static size_t lean_cctx_checked_add(size_t a, size_t b) {
    if (a > SIZE_MAX - b) lean_internal_panic("lean_cctx: path length overflow");
    return a + b;
}

/*
 * Paths of up to seven indices use an immediate representation. Bit zero
 * distinguishes it from an aligned heap pointer; bits 1..3 hold the length
 * and bytes 1..7 hold the indices.
 */
#define LEAN_CCTX_PATH_INLINE_TAG ((uintptr_t)1)
#define LEAN_CCTX_PATH_INLINE_MAX 7

static int lean_cctx_path_is_inline(lean_cctx_path p) {
    return (p & LEAN_CCTX_PATH_INLINE_TAG) != 0;
}

static size_t lean_cctx_path_inline_len(lean_cctx_path p) {
    return (size_t)((p >> 1) & 7);
}

static uint8_t lean_cctx_path_inline_get(lean_cctx_path p, size_t i) {
    return (uint8_t)(p >> (8 * (i + 1)));
}

static lean_cctx_path lean_cctx_path_inline_singleton(uint8_t index) {
    return LEAN_CCTX_PATH_INLINE_TAG | ((uintptr_t)1 << 1) | ((uintptr_t)index << 8);
}


#if (LEAN_CCTX_PATH_CHUNK_SIZE & (LEAN_CCTX_PATH_CHUNK_SIZE - 1)) == 0
#define LEAN_CCTX_PATH_CHUNK_MOD(i) ((uint16_t)((i) & (LEAN_CCTX_PATH_CHUNK_SIZE - 1)))
#else
#define LEAN_CCTX_PATH_CHUNK_MOD(i) ((uint16_t)((i) % LEAN_CCTX_PATH_CHUNK_SIZE))
#endif

/*
 * Linked exclusive chunks; each chunk is a circular byte buffer (head, len).
 * The path word points at the ring tail; tail->next is the logical head.
 */
typedef struct lean_cctx_path_chunk {
    struct lean_cctx_path_chunk * next;
    size_t total_len;
    uint16_t head;
    uint16_t len;
    uint8_t data[LEAN_CCTX_PATH_CHUNK_SIZE];
} lean_cctx_path_chunk;

typedef struct {
    int inline_path;
    lean_cctx_path inline_value;
    lean_cctx_path_chunk * first;
    lean_cctx_path_chunk * current;
    uint16_t pos;
    int done;
} lean_cctx_path_iter;

static lean_cctx_path_chunk * lean_cctx_path_chunk_new(void) {
    lean_cctx_path_chunk * c =
        (lean_cctx_path_chunk *)lean_cctx_malloc(sizeof(*c));
    c->next = c;
    c->total_len = 0;
    c->head = 0;
    c->len = 0;
    LEAN_CCTX_STAT_INC(path_alloc);
    LEAN_CCTX_STAT_ADD(path_bytes_alloc, sizeof(*c));
#if LEAN_CCTX_PATH_STATS
    lean_cctx_stats_note_live(sizeof(*c), 1);
#endif
    return c;
}

static int lean_cctx_path_chunk_push_back(lean_cctx_path_chunk * c, uint8_t idx) {
    if (c->len == LEAN_CCTX_PATH_CHUNK_SIZE) return 0;
    c->data[LEAN_CCTX_PATH_CHUNK_MOD((uint32_t)c->head + c->len)] = idx;
    c->len++;
    return 1;
}

static int lean_cctx_path_chunk_push_front(lean_cctx_path_chunk * c, uint8_t idx) {
    if (c->len == LEAN_CCTX_PATH_CHUNK_SIZE) return 0;
    c->head = LEAN_CCTX_PATH_CHUNK_MOD((uint32_t)c->head + LEAN_CCTX_PATH_CHUNK_SIZE - 1);
    c->data[c->head] = idx;
    c->len++;
    return 1;
}

static size_t lean_cctx_path_length(lean_cctx_path p) {
    return lean_cctx_path_is_inline(p)
        ? lean_cctx_path_inline_len(p)
        : ((lean_cctx_path_chunk *)p)->total_len;
}

static void lean_cctx_path_release(lean_cctx_path p) {
    if (lean_cctx_path_is_inline(p)) return;
    lean_cctx_path_chunk * tail = (lean_cctx_path_chunk *)p;
    lean_cctx_path_chunk * first = tail->next;
    lean_cctx_path_chunk * cur = first;
    do {
        lean_cctx_path_chunk * next = cur->next;
        LEAN_CCTX_STAT_INC(path_free);
        LEAN_CCTX_STAT_INC(path_release);
#if LEAN_CCTX_PATH_STATS
        lean_cctx_stats_note_live(sizeof(*cur), 0);
#endif
        free(cur);
        cur = next;
    } while (cur != first);
}

static void lean_cctx_path_iter_init(lean_cctx_path_iter * it, lean_cctx_path p) {
    it->inline_path = lean_cctx_path_is_inline(p);
    it->inline_value = p;
    it->pos = 0;
    it->done = 0;
    if (it->inline_path) {
        it->first = NULL;
        it->current = NULL;
    } else {
        lean_cctx_path_chunk * tail = (lean_cctx_path_chunk *)p;
        it->first = tail->next;
        it->current = it->first;
    }
}

static int lean_cctx_path_iter_next(lean_cctx_path_iter * it, uint8_t * index) {
    if (it->inline_path) {
        if (it->pos == lean_cctx_path_inline_len(it->inline_value)) return 0;
        LEAN_CCTX_STAT_INC(path_iter_nodes);
        *index = lean_cctx_path_inline_get(it->inline_value, it->pos++);
        return 1;
    }
    if (it->done) return 0;
    while (it->pos == it->current->len) {
        it->current = it->current->next;
        it->pos = 0;
        if (it->current == it->first) {
            it->done = 1;
            return 0;
        }
    }
    LEAN_CCTX_STAT_INC(path_iter_nodes);
    *index = it->current->data[
        LEAN_CCTX_PATH_CHUNK_MOD((uint32_t)it->current->head + it->pos)];
    it->pos++;
    return 1;
}

static void lean_cctx_path_iter_destroy(lean_cctx_path_iter * it) {
    (void)it;
}

static lean_cctx_path lean_cctx_path_from_iter(lean_cctx_path_iter * it, size_t len) {
    lean_cctx_path_chunk * tail = NULL;
    size_t copied = 0;
    uint8_t index;
    while (lean_cctx_path_iter_next(it, &index)) {
        if (tail == NULL || !lean_cctx_path_chunk_push_back(tail, index)) {
            lean_cctx_path_chunk * c = lean_cctx_path_chunk_new();
            if (tail == NULL) {
                tail = c;
            } else {
                c->next = tail->next;
                tail->next = c;
                tail = c;
            }
            if (!lean_cctx_path_chunk_push_back(tail, index)) {
                lean_internal_panic("lean_cctx: deque chunk push failed");
            }
        }
        copied++;
    }
    if (copied != len || tail == NULL) {
        lean_internal_panic("lean_cctx: corrupt deque path");
    }
    tail->total_len = len;
    return (lean_cctx_path)tail;
}

static lean_cctx_path lean_cctx_path_clone(lean_cctx_path p) {
    if (lean_cctx_path_is_inline(p)) return p;
    lean_cctx_path_iter it;
    size_t len = lean_cctx_path_length(p);
    lean_cctx_path_iter_init(&it, p);
    lean_cctx_path copy = lean_cctx_path_from_iter(&it, len);
    lean_cctx_path_iter_destroy(&it);
    LEAN_CCTX_STAT_ADD(path_bytes_copied, len);
    return copy;
}

static lean_cctx_path lean_cctx_path_promote(lean_cctx_path p) {
    if (!lean_cctx_path_is_inline(p)) return p;
    lean_cctx_path_chunk * c = lean_cctx_path_chunk_new();
    size_t len = lean_cctx_path_inline_len(p);
    for (size_t i = 0; i < len; i++) {
        lean_cctx_path_chunk_push_back(c, lean_cctx_path_inline_get(p, i));
    }
    c->total_len = len;
    return (lean_cctx_path)c;
}

static lean_cctx_path lean_cctx_path_inline_pack2(lean_cctx_path left,
                                                  lean_cctx_path right,
                                                  size_t llen, size_t rlen) {
    size_t total = llen + rlen;
    uintptr_t packed = LEAN_CCTX_PATH_INLINE_TAG | ((uintptr_t)total << 1);
    for (size_t i = 0; i < llen; i++) {
        packed |= (uintptr_t)lean_cctx_path_inline_get(left, i) << (8 * (i + 1));
    }
    for (size_t i = 0; i < rlen; i++) {
        packed |= (uintptr_t)lean_cctx_path_inline_get(right, i)
            << (8 * (llen + i + 1));
    }
    return packed;
}

static lean_cctx_path lean_cctx_path_push_back(lean_cctx_path path, uint8_t idx) {
    lean_cctx_path_chunk * tail = (lean_cctx_path_chunk *)path;
    size_t total = lean_cctx_checked_add(tail->total_len, 1);
    if (!lean_cctx_path_chunk_push_back(tail, idx)) {
        lean_cctx_path_chunk * c = lean_cctx_path_chunk_new();
        c->next = tail->next;
        tail->next = c;
        tail = c;
        if (!lean_cctx_path_chunk_push_back(tail, idx)) {
            lean_internal_panic("lean_cctx: deque chunk push_back failed");
        }
    }
    tail->total_len = total;
    LEAN_CCTX_STAT_INC(path_bytes_copied);
    return (lean_cctx_path)tail;
}

static lean_cctx_path lean_cctx_path_push_front(lean_cctx_path path, uint8_t idx) {
    lean_cctx_path_chunk * tail = (lean_cctx_path_chunk *)path;
    lean_cctx_path_chunk * first = tail->next;
    size_t total = lean_cctx_checked_add(tail->total_len, 1);
    if (!lean_cctx_path_chunk_push_front(first, idx)) {
        lean_cctx_path_chunk * c = lean_cctx_path_chunk_new();
        if (!lean_cctx_path_chunk_push_front(c, idx)) {
            lean_internal_panic("lean_cctx: deque chunk push_front failed");
        }
        c->next = first;
        tail->next = c;
    }
    tail->total_len = total;
    LEAN_CCTX_STAT_INC(path_bytes_copied);
    return (lean_cctx_path)tail;
}

static int lean_cctx_path_is_single_chunk(lean_cctx_path p) {
    if (lean_cctx_path_is_inline(p)) return 0;
    lean_cctx_path_chunk * tail = (lean_cctx_path_chunk *)p;
    return tail->next == tail;
}

/* Flatten left then right into one dense chunk. Precondition: total <= m. */
static lean_cctx_path lean_cctx_path_merge_dense(lean_cctx_path left,
                                                 lean_cctx_path right,
                                                 size_t total) {
    lean_cctx_path_chunk * c = lean_cctx_path_chunk_new();
    lean_cctx_path_iter it;
    uint8_t index;
    lean_cctx_path_iter_init(&it, left);
    while (lean_cctx_path_iter_next(&it, &index)) {
        if (!lean_cctx_path_chunk_push_back(c, index)) {
            lean_internal_panic("lean_cctx: deque merge overflow");
        }
        LEAN_CCTX_STAT_INC(path_bytes_copied);
    }
    lean_cctx_path_iter_destroy(&it);
    lean_cctx_path_iter_init(&it, right);
    while (lean_cctx_path_iter_next(&it, &index)) {
        if (!lean_cctx_path_chunk_push_back(c, index)) {
            lean_internal_panic("lean_cctx: deque merge overflow");
        }
        LEAN_CCTX_STAT_INC(path_bytes_copied);
    }
    lean_cctx_path_iter_destroy(&it);
    if (c->len != total) {
        lean_internal_panic("lean_cctx: deque merge length mismatch");
    }
    c->total_len = total;
    lean_cctx_path_release(left);
    lean_cctx_path_release(right);
    return (lean_cctx_path)c;
}

/*
 * Merge when |L|+|R| <= CHUNK_SIZE: prefer mutating the longer path in place
 * (append/prepend onto a single chunk with spare capacity); otherwise rebuild
 * one dense chunk. No fixed short-copy threshold.
 */
static lean_cctx_path lean_cctx_path_merge_fit(lean_cctx_path left,
                                               lean_cctx_path right,
                                               size_t llen, size_t rlen,
                                               size_t total) {
    if (total <= LEAN_CCTX_PATH_INLINE_MAX) {
        uintptr_t packed = LEAN_CCTX_PATH_INLINE_TAG | ((uintptr_t)total << 1);
        size_t out = 0;
        lean_cctx_path_iter it;
        uint8_t index;
        lean_cctx_path_iter_init(&it, left);
        while (lean_cctx_path_iter_next(&it, &index)) {
            packed |= (uintptr_t)index << (8 * (++out));
        }
        lean_cctx_path_iter_destroy(&it);
        lean_cctx_path_iter_init(&it, right);
        while (lean_cctx_path_iter_next(&it, &index)) {
            packed |= (uintptr_t)index << (8 * (++out));
        }
        lean_cctx_path_iter_destroy(&it);
        lean_cctx_path_release(left);
        lean_cctx_path_release(right);
        return packed;
    }

    if (rlen <= llen) {
        left = lean_cctx_path_promote(left);
        if (lean_cctx_path_is_single_chunk(left) &&
            ((lean_cctx_path_chunk *)left)->len + rlen <=
                (size_t)LEAN_CCTX_PATH_CHUNK_SIZE) {
            lean_cctx_path_iter it;
            uint8_t index;
            lean_cctx_path_iter_init(&it, right);
            while (lean_cctx_path_iter_next(&it, &index)) {
                left = lean_cctx_path_push_back(left, index);
            }
            lean_cctx_path_iter_destroy(&it);
            lean_cctx_path_release(right);
            return left;
        }
        return lean_cctx_path_merge_dense(left, right, total);
    }

    right = lean_cctx_path_promote(right);
    if (lean_cctx_path_is_single_chunk(right) &&
        ((lean_cctx_path_chunk *)right)->len + llen <=
            (size_t)LEAN_CCTX_PATH_CHUNK_SIZE) {
        uint8_t stack_buf[64];
        uint8_t * buf = stack_buf;
        if (llen > sizeof(stack_buf)) {
            buf = (uint8_t *)lean_cctx_malloc(llen);
        }
        lean_cctx_path_iter it;
        uint8_t index;
        lean_cctx_path_iter_init(&it, left);
        for (size_t i = 0; i < llen; i++) {
            if (!lean_cctx_path_iter_next(&it, &index)) {
                lean_internal_panic("lean_cctx: deque merge prepend underflow");
            }
            buf[i] = index;
        }
        lean_cctx_path_iter_destroy(&it);
        for (size_t i = llen; i > 0; i--) {
            right = lean_cctx_path_push_front(right, buf[i - 1]);
        }
        if (buf != stack_buf) free(buf);
        lean_cctx_path_release(left);
        return right;
    }
    return lean_cctx_path_merge_dense(left, right, total);
}

static lean_cctx_path lean_cctx_path_concat_take(lean_cctx_path left,
                                                 lean_cctx_path right) {
    /* Hot path: exclusive linear clients append an inline singleton. */
    if (LEAN_LIKELY(lean_cctx_path_is_inline(right))) {
        size_t rlen = lean_cctx_path_inline_len(right);
        if (LEAN_LIKELY(rlen == 1)) {
            uint8_t idx = lean_cctx_path_inline_get(right, 0);
            if (lean_cctx_path_is_inline(left)) {
                size_t llen = lean_cctx_path_inline_len(left);
                if (llen < LEAN_CCTX_PATH_INLINE_MAX) {
                    return lean_cctx_path_inline_pack2(left, right, llen, 1);
                }
                left = lean_cctx_path_promote(left);
            }
            return lean_cctx_path_push_back(left, idx);
        }
        if (lean_cctx_path_is_inline(left)) {
            size_t llen = lean_cctx_path_inline_len(left);
            if (llen + rlen <= LEAN_CCTX_PATH_INLINE_MAX) {
                return lean_cctx_path_inline_pack2(left, right, llen, rlen);
            }
        }
    }

    size_t llen = lean_cctx_path_length(left);
    size_t rlen = lean_cctx_path_length(right);
    size_t total = lean_cctx_checked_add(llen, rlen);
    /* No fixed n: merge only while the result still fits in one chunk. */
    if (total <= (size_t)LEAN_CCTX_PATH_CHUNK_SIZE) {
        return lean_cctx_path_merge_fit(left, right, llen, rlen, total);
    }

    left = lean_cctx_path_promote(left);
    right = lean_cctx_path_promote(right);
    lean_cctx_path_chunk * ltail = (lean_cctx_path_chunk *)left;
    lean_cctx_path_chunk * rtail = (lean_cctx_path_chunk *)right;
    lean_cctx_path_chunk * lfirst = ltail->next;
    lean_cctx_path_chunk * rfirst = rtail->next;
    ltail->next = rfirst;
    rtail->next = lfirst;
    rtail->total_len = total;
    return (lean_cctx_path)rtail;
}

static lean_cctx_path lean_cctx_path_singleton(uint8_t index) {
    return lean_cctx_path_inline_singleton(index);
}

typedef struct {
    lean_object * res;
    lean_object ** hole;
    lean_cctx_path path;
} lean_cctx_data;

typedef struct {
    lean_object * res;
    lean_object ** hole;
    lean_cctx_path path;
} lean_cctx_owned;

static void lean_cctx_finalize(void * data) {
    lean_cctx_data * d = (lean_cctx_data *)data;
    if (d->path != 0) lean_cctx_path_release(d->path);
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

static inline int lean_cctx_is_empty(lean_object * c) {
    return lean_is_scalar(c);
}

static inline lean_cctx_data * lean_cctx_get_data(lean_object * c) {
    if (lean_is_scalar(c) || !lean_is_external(c))
        lean_internal_panic("lean_cctx: CCtx handle is not an external object");
    if (lean_get_external_class(c) != g_cctx_class)
        lean_internal_panic("lean_cctx: CCtx handle has the wrong external class");
    return (lean_cctx_data *)lean_get_external_data(c);
}

static inline lean_object * lean_cctx_get_res(lean_object * c) {
    return lean_cctx_get_data(c)->res;
}

static lean_object * lean_cctx_mk_handle(lean_object * res, lean_object ** hole,
                                        lean_cctx_path path) {
    lean_cctx_data * d = (lean_cctx_data *)lean_cctx_malloc(sizeof(*d));
    d->res = res;
    d->hole = hole;
    d->path = path;
    return lean_alloc_external(g_cctx_class, d);
}

/*
 * Consume a handle reference.  If the external object itself is exclusive,
 * move its path out before finalization; otherwise clone/retain the path.
 * The inc/dec sequence preserves the existing res-based sharing test.
 */
static lean_cctx_owned lean_cctx_take_handle(lean_object * c) {
    lean_cctx_data * d = lean_cctx_get_data(c);
    int exclusive_handle = lean_is_exclusive(c);
    lean_cctx_owned out;
    out.res = d->res;
    out.hole = d->hole;
    out.path = exclusive_handle ? d->path : lean_cctx_path_clone(d->path);
    if (exclusive_handle) d->path = 0;
    lean_inc(out.res);
    lean_dec(c);
    return out;
}

static lean_object * lean_cctx_copy_constructor(lean_object * o) {
    if (!lean_is_ctor(o)) lean_internal_panic("lean_cctx: path node is not a constructor");
    LEAN_CCTX_STAT_INC(ctor_copy);
    unsigned num_objs = lean_ctor_num_objs(o);
    unsigned tag = lean_ptr_tag(o);
    size_t sz = lean_object_byte_size(o);
    unsigned scalar_offset = sizeof(lean_object) + num_objs * sizeof(void *);
    if (sz < scalar_offset) lean_internal_panic("lean_cctx: invalid constructor size");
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

static lean_object * lean_cctx_copy_spine(lean_object * res, lean_object ** holeptr,
                                         lean_cctx_path path,
                                         lean_object *** newholeptr) {
    if (holeptr == NULL || *holeptr != g_cctx_hole || newholeptr == NULL) {
        lean_internal_panic("lean_cctx: invalid hole before spine copy");
    }
    size_t path_len = lean_cctx_path_length(path);
    if (path_len == 0) lean_internal_panic("lean_cctx: empty path for non-empty context");
    lean_cctx_path_iter it;
    lean_cctx_path_iter_init(&it, path);
    lean_object * cres = NULL;
    lean_object ** cfieldptr = NULL;
    lean_object * cur = res;
    for (size_t depth = 0; depth < path_len; depth++) {
        uint8_t field;
        if (!lean_cctx_path_iter_next(&it, &field)) {
            lean_internal_panic("lean_cctx: path shorter than recorded length");
        }
        if (!lean_is_ctor(cur) || field >= lean_ctor_num_objs(cur)) {
            lean_internal_panic("lean_cctx: path index outside constructor");
        }
        lean_object ** original_field = lean_ctor_obj_cptr(cur) + field;
        int last = depth + 1 == path_len;
        if ((last && original_field != holeptr) || (!last && original_field == holeptr)) {
            lean_internal_panic("lean_cctx: path does not end at recorded hole");
        }
        lean_object * ccur = lean_cctx_copy_constructor(cur);
        if (cfieldptr == NULL) {
            cres = ccur;
        } else {
            lean_dec(*cfieldptr);
            *cfieldptr = ccur;
        }
        cfieldptr = lean_ctor_obj_cptr(ccur) + field;
        if (!last) cur = *original_field;
    }
    uint8_t extra;
    if (lean_cctx_path_iter_next(&it, &extra)) {
        lean_internal_panic("lean_cctx: path longer than recorded length");
    }
    lean_cctx_path_iter_destroy(&it);
    if (cfieldptr == NULL || *cfieldptr != g_cctx_hole) {
        lean_internal_panic("lean_cctx: copied path did not reach hole sentinel");
    }
    *newholeptr = cfieldptr;
    lean_dec(res);
    return cres;
}

static lean_object * lean_cctx_apply_owned(lean_cctx_owned owned,
                                           lean_object * child) {
    lean_object * result;
    if (lean_is_exclusive(owned.res)) {
        if (*owned.hole != g_cctx_hole) {
            lean_internal_panic("lean_cctx: exclusive hole is not sentinel");
        }
        *owned.hole = child;
        result = owned.res;
    } else {
        lean_object ** newhole = NULL;
        result = lean_cctx_copy_spine(
            owned.res, owned.hole, owned.path, &newhole);
        *newhole = child;
    }
    lean_cctx_path_release(owned.path);
    return result;
}

LEAN_EXPORT lean_object * lean_cctx_empty(void) {
    lean_cctx_require_init();
    return lean_box(0);
}

static lean_cctx_path lean_cctx_path_frame(uint8_t hole_idx, uint8_t spill_depth) {
    if (spill_depth == 0) return lean_cctx_path_singleton(hole_idx);
    lean_cctx_path path =
        lean_cctx_path_promote(lean_cctx_path_singleton(LEAN_CCTX_SPILL_LINK_IDX));
    for (uint8_t d = 1; d < spill_depth; d++) {
        path = lean_cctx_path_push_back(path, LEAN_CCTX_SPILL_LINK_IDX);
    }
    return lean_cctx_path_push_back(path, hole_idx);
}

/*
 * Walk `spill_depth` spill links from `built`, then require boxed slot
 * `hole_idx` to hold the sentinel. Returns that slot's address and whether
 * every constructor on the walk is exclusive.
 */
static lean_object ** lean_cctx_find_hole(lean_object * built, uint8_t hole_idx,
                                          uint8_t spill_depth, int * exclusive) {
    lean_object * cur = built;
    int excl = lean_is_exclusive(built);
    for (uint8_t d = 0; d < spill_depth; d++) {
        if (!lean_is_ctor(cur) || lean_ctor_num_objs(cur) <= LEAN_CCTX_SPILL_LINK_IDX) {
            lean_internal_panic("lean_cctx: missing spill object on hole path");
        }
        cur = lean_ctor_get(cur, LEAN_CCTX_SPILL_LINK_IDX);
        excl = excl && lean_is_exclusive(cur);
    }
    if (!lean_is_ctor(cur) || hole_idx >= lean_ctor_num_objs(cur) ||
        lean_ctor_get(cur, hole_idx) != g_cctx_hole) {
        lean_internal_panic("lean_cctx: hole_idx is not a boxed hole slot");
    }
    *exclusive = excl;
    return lean_ctor_obj_cptr(cur) + hole_idx;
}

LEAN_EXPORT lean_object * lean_cctx_mk(uint8_t hole_idx, uint8_t spill_depth, lean_object * f) {
    lean_cctx_require_init();
    lean_inc(g_cctx_hole);
    lean_object * built = lean_apply_1(f, g_cctx_hole);
    if (!lean_is_ctor(built)) {
        lean_internal_panic("lean_cctx: denotation did not return a constructor");
    }
    int exclusive = 0;
    lean_object ** hole = lean_cctx_find_hole(built, hole_idx, spill_depth, &exclusive);
    lean_cctx_path path = lean_cctx_path_frame(hole_idx, spill_depth);
    if (!exclusive) {
        lean_object ** newhole = NULL;
        built = lean_cctx_copy_spine(built, hole, path, &newhole);
        hole = newhole;
    }
    return lean_cctx_mk_handle(built, hole, path);
}

LEAN_EXPORT lean_object * lean_cctx_trivial_mk(lean_object * f) {
    lean_cctx_require_init();
    lean_dec(f);
    return lean_cctx_empty();
}

LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c)) return child;
    return lean_cctx_apply_owned(lean_cctx_take_handle(c), child);
}

/*
 * Drop an exclusive handle whose `res` / `path` have already been moved out.
 * Finalize must not release those transferred resources.
 */
static void lean_cctx_discard_detached_handle(lean_object * c) {
    lean_cctx_data * d = lean_cctx_get_data(c);
    lean_cctx_assert(lean_is_exclusive(c));
    d->path = 0;
    d->res = lean_box(0);
    d->hole = NULL;
    lean_dec(c);
}

LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c1)) return c2;
    if (lean_cctx_is_empty(c2)) return c1;

    /*
     * Exclusive linear hot path (`acc ++ frame`): mutate the left handle in
     * place and only free the right handle. Avoids one external allocation and
     * the left-hand take_handle/finalize pair on every compose.
     */
    if (LEAN_LIKELY(lean_is_exclusive(c1) && lean_is_exclusive(c2))) {
        lean_cctx_data * d1 = lean_cctx_get_data(c1);
        lean_cctx_data * d2 = lean_cctx_get_data(c2);

        lean_object * inner_res = d2->res;
        lean_object ** inner_hole = d2->hole;
        lean_cctx_path inner_path = d2->path;
        lean_cctx_discard_detached_handle(c2);

        if (!lean_is_exclusive(inner_res)) {
            lean_object ** newhole = NULL;
            inner_res = lean_cctx_copy_spine(
                inner_res, inner_hole, inner_path, &newhole);
            inner_hole = newhole;
        }

        if (LEAN_LIKELY(lean_is_exclusive(d1->res))) {
            if (*d1->hole != g_cctx_hole) {
                lean_internal_panic("lean_cctx: outer hole is not sentinel");
            }
            *d1->hole = inner_res;
        } else {
            lean_object ** newhole = NULL;
            d1->res = lean_cctx_copy_spine(
                d1->res, d1->hole, d1->path, &newhole);
            *newhole = inner_res;
        }
        d1->hole = inner_hole;
        d1->path = lean_cctx_path_concat_take(d1->path, inner_path);
        return c1;
    }

    lean_cctx_owned outer = lean_cctx_take_handle(c1);
    lean_cctx_owned inner = lean_cctx_take_handle(c2);

    if (!lean_is_exclusive(inner.res)) {
        lean_object ** newhole = NULL;
        inner.res = lean_cctx_copy_spine(
            inner.res, inner.hole, inner.path, &newhole);
        inner.hole = newhole;
    }

    lean_object * new_res;
    if (lean_is_exclusive(outer.res)) {
        if (*outer.hole != g_cctx_hole) {
            lean_internal_panic("lean_cctx: outer hole is not sentinel");
        }
        *outer.hole = inner.res;
        new_res = outer.res;
    } else {
        lean_object ** newhole = NULL;
        new_res = lean_cctx_copy_spine(
            outer.res, outer.hole, outer.path, &newhole);
        *newhole = inner.res;
    }
    lean_cctx_path path = lean_cctx_path_concat_take(outer.path, inner.path);
    return lean_cctx_mk_handle(new_res, inner.hole, path);
}

LEAN_EXPORT lean_object * lean_cctx_to_fun(lean_object * c, lean_object * x) {
    return lean_cctx_apply(c, x);
}

LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c,
                                                     lean_object * child) {
    lean_cctx_require_init();
    if (lean_cctx_is_empty(c)) return child;
    lean_object * res = lean_cctx_get_res(c);
    lean_inc(res);
    lean_object * result = lean_cctx_apply(c, child);
    lean_dec(res);
    return result;
}

LEAN_EXPORT lean_object * lean_cctx_test_share_compose(lean_object * c1,
                                                       lean_object * c2) {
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

#if LEAN_CCTX_PATH_STATS
LEAN_EXPORT lean_object * lean_cctx_stats_snapshot(void) {
    char buf[640];
    snprintf(buf, sizeof(buf),
        "backend=deque-%u ctor_copy=%zu path_alloc=%zu path_free=%zu "
        "path_bytes_alloc=%zu path_bytes_copied=%zu path_retain=%zu "
        "path_release=%zu path_iter_nodes=%zu live_path_bytes=%zu "
        "peak_path_bytes=%zu",
        (unsigned)LEAN_CCTX_PATH_CHUNK_SIZE,
        g_cctx_stats.ctor_copy, g_cctx_stats.path_alloc, g_cctx_stats.path_free,
        g_cctx_stats.path_bytes_alloc, g_cctx_stats.path_bytes_copied,
        g_cctx_stats.path_retain, g_cctx_stats.path_release,
        g_cctx_stats.path_iter_nodes, g_cctx_stats.live_path_bytes,
        g_cctx_stats.peak_path_bytes);
    return lean_mk_string(buf);
}

LEAN_EXPORT lean_object * lean_cctx_stats_reset(lean_object * w) {
    (void)w;
    memset(&g_cctx_stats, 0, sizeof(g_cctx_stats));
    return lean_io_result_mk_ok(lean_box(0));
}
#else
LEAN_EXPORT lean_object * lean_cctx_stats_snapshot(void) {
    return lean_mk_string("backend=deque-64 stats=disabled");
}

LEAN_EXPORT lean_object * lean_cctx_stats_reset(lean_object * w) {
    (void)w;
    return lean_io_result_mk_ok(lean_box(0));
}
#endif
