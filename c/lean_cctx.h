#pragma once
#include <lean/lean.h>
#include <stdint.h>

LEAN_EXPORT void lean_initialize_cctx(void);

LEAN_EXPORT lean_object * lean_cctx_empty(void);

/*
 * Build a one-frame constructor context from denotation `f`.
 * `holeIdx` is the boxed object slot of the hole (path index); the runtime
 * evaluates `f(sentinel)` so Lean allocates the real constructor layout
 * (including unboxed scalar siblings), then clones with a trailing path-index
 * byte at the end of the size-class allocation. The hole must be a boxed
 * field at that slot. `f` is also the Lean denotation used by the kernel.
 */
LEAN_EXPORT lean_object * lean_cctx_mk(size_t holeIdx, lean_object * f);

LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child);
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2);

/*
 * CCtx.toFun (arity 2): consume handle `c` and apply hole value `x`.
 * Partial application `c.toFun` is a Lean PAP; each full apply uses this.
 * Shared / reused handles take the path-copy path inside lean_cctx_apply.
 */
LEAN_EXPORT lean_object * lean_cctx_to_fun(lean_object * c, lean_object * x);

/* Test helpers: bump res RC so the shared/copy path runs, without leaking. */
LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child);
LEAN_EXPORT lean_object * lean_cctx_test_share_compose(lean_object * c1, lean_object * c2);
