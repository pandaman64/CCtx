module

public import CCtx

/-! Shared test helpers for constructor-context examples. -/

namespace CCtx.Examples.Helpers

/--
Test helper: force the shared/copy path of `apply` without leaking.
Not part of the public library API.
-/
@[extern "lean_cctx_test_share_apply"]
public def testShareApply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  CCtx.apply c x

/--
Test helper: force shared `compose` (both spines) without leaking.
Not part of the public library API.
-/
@[extern "lean_cctx_test_share_compose"]
public def testShareCompose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ :=
  CCtx.compose c1 c2

/-- Silent on success so `#guard_msgs in #eval runTests` stays quiet; throws on mismatch. -/
public def assertEq {α} [BEq α] [ToString α] (label : String) (got expected : α) : IO Unit := do
  unless got == expected do
    throw <| IO.userError s!"FAIL {label}: got {got}, expected {expected}"

/-- Snapshot of optional C-side path counters (`CCTX_STATS=1`). -/
@[extern "lean_cctx_stats_snapshot"]
public opaque statsSnapshot : Unit → String

/-- Reset optional C-side path counters. -/
@[extern "lean_cctx_stats_reset"]
public opaque statsReset : IO Unit

end CCtx.Examples.Helpers
