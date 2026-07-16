#pragma once
#include <lean/lean.h>
#include <stdint.h>

/*
 * Module initializer (IO Unit). Registers the external class and allocates the
 * persistent hole sentinel. Invoked from Lean `initialize` in CCtx.Basic.
 */
LEAN_EXPORT lean_object * lean_cctx_initialize(void);

/* The empty context. */
LEAN_EXPORT lean_object * lean_cctx_empty(void);

/*
 * Build a one-frame context (`CCtx.internalMk`). Consumes `f`.
 *
 * SAFETY: `f` must build a constructor object with the sentinel at `hole_idx`.
 */
LEAN_EXPORT lean_object * lean_cctx_mk(uint8_t hole_idx, lean_object * f);

/* Exclusive: O(1) in-place fill. Shared: path-copy then fill. */
LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child);
/* Exclusive: O(1) link. Shared: path-copy then link via apply. */
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2);

/*
 * Equivalent to `lean_cctx_apply`.
 */
LEAN_EXPORT lean_object * lean_cctx_to_fun(lean_object * c, lean_object * x);

/* Test helpers: bump res RC so the shared/copy path runs, without leaking. */
LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child);
LEAN_EXPORT lean_object * lean_cctx_test_share_compose(lean_object * c1, lean_object * c2);
