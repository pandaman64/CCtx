module

import CCtx
import CCtx.Examples.Helpers
import Lean.Util.ShareCommon

/-! shareCommon / Task interaction with constructor contexts. -/

namespace CCtx.Examples.Share
open CCtx.Examples.Helpers

/-- Wrapper used to exercise shareCommon over an outer ctor that nests `CCtx`. -/
structure CtxBox where
  ctx : Ctx (List Nat)

/-- Direct `shareCommon` on a context, then apply (external handle is terminal). -/
def shareCommonApply : List Nat :=
  Lean.ShareCommon.shareCommon (cctx xs => 1 :: xs) ++. [2, 3]

/-- `shareCommon'` on a context, then apply. -/
def shareCommonQuickApply : List Nat :=
  ShareCommon.shareCommon' (cctx xs => 7 :: xs) ++. [8]

/-- Nested: shareCommon on an outer structure containing a context. -/
def shareCommonNestedApply : List Nat :=
  let b := Lean.ShareCommon.shareCommon { ctx := cctx xs => 1 :: 2 :: xs : CtxBox }
  b.ctx ++. [3]

/-- Capture a context in a Task and apply there (exercises MT foreach). -/
def taskApply : IO (List Nat) := do
  let c : Ctx (List Nat) := cctx xs => 9 :: xs
  let t ← IO.asTask (pure (c ++. [10]))
  IO.ofExcept t.get

public def runTests : IO Unit := do
  -- External handle survives shareCommon (terminal; hole pointer not rewritten).
  assertEq "shareCommon apply" shareCommonApply [1, 2, 3]
  assertEq "shareCommon' apply" shareCommonQuickApply [7, 8]
  assertEq "shareCommon nested" shareCommonNestedApply [1, 2, 3]
  assertEq "task apply" (← taskApply) [9, 10]

end CCtx.Examples.Share

/--
-/
#guard_msgs in
#eval CCtx.Examples.Share.runTests
