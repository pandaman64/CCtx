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
 * SAFETY: `f` must have the form `fun hole => Ctor ... hole ...`, where
 * `hole` occurs exactly once. If `spill_depth` is 0, the hole is boxed object
 * slot `hole_idx` of the constructor. Otherwise the hole is slot `hole_idx` of
 * the spill object reached by following the spill link `spill_depth` times.
 */
LEAN_EXPORT lean_object * lean_cctx_mk(uint8_t hole_idx, uint8_t spill_depth, lean_object * f);

/*
 * Build a trivial-structure frame (`CCtx.internalTrivialMk`). Consumes `f`.
 *
 * SAFETY: `f` must wrap a trivial impure structure whose only relevant field is
 * the hole. The runtime representation is the empty context.
 */
LEAN_EXPORT lean_object * lean_cctx_trivial_mk(lean_object * f);

/*
 * Consumes `c` and `child`. Exclusive: O(1) in-place fill.
 * Shared: path-copy then fill.
 */
LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child);
/*
 * Consumes `c1` and `c2`. Exclusive: O(1) link.
 * Shared: path-copy then link via apply.
 */
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2);

/*
 * Equivalent to `lean_cctx_apply`. Consumes `c` and `x`.
 */
LEAN_EXPORT lean_object * lean_cctx_to_fun(lean_object * c, lean_object * x);

/* Test helpers: bump res RC so the shared/copy path runs, without leaking. */
LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child);
LEAN_EXPORT lean_object * lean_cctx_test_share_compose(lean_object * c1, lean_object * c2);

/*
 * Optional counters compiled in with `-DLEAN_CCTX_PATH_STATS=1`.
 * Each call returns a Lean `String` snapshot and does not reset the counters.
 */
LEAN_EXPORT lean_object * lean_cctx_stats_snapshot(void);
/* Reset instrumentation counters. Returns `IO Unit`. */
LEAN_EXPORT lean_object * lean_cctx_stats_reset(lean_object * /*w*/);
