module

import Cctx.Basic
import Cctx.Elab

/-! Correctness tests for first-class constructor contexts. -/

namespace Cctx.Tests

private def assertEq {α} [BEq α] [ToString α] (label : String) (got expected : α) : IO Unit := do
  if got == expected then
    IO.println s!"ok  {label}"
  else
    throw <| IO.userError s!"FAIL {label}: got {got}, expected {expected}"

private inductive Tree where
  | leaf : Nat → Tree
  | bin  : Tree → Tree → Tree
  deriving BEq, Repr

private instance : ToString Tree where
  toString t := toString (repr t)

public def run : IO Unit := do
  IO.println "start"
  assertEq "empty" ((cctx xs => xs) ++. [1, 2]) [1, 2]
  assertEq "cons" ((cctx xs => 1 :: xs) ++. [2, 3]) [1, 2, 3]
  assertEq "nested cons"
    ((cctx xs => 1 :: 2 :: xs) ++. []) [1, 2]
  assertEq "compose via nested"
    ((cctx xs => 7 :: xs) ++. [8, 9]) [7, 8, 9]
  assertEq "empty compose left"
    (CCtx.compose (cctx xs => xs) (cctx ys => 1 :: ys) ++. []) [1]
  assertEq "empty compose right"
    (CCtx.compose (cctx xs => 1 :: xs) (cctx ys => ys) ++. []) [1]
  assertEq "tree hole left"
    ((cctx t => .bin t (Tree.leaf 3)) ++. Tree.leaf 1)
    (Tree.bin (Tree.leaf 1) (Tree.leaf 3))
  assertEq "tree nested"
    ((cctx t => .bin (.bin t (.leaf 2)) (.leaf 3)) ++. .leaf 1)
    (Tree.bin (.bin (.leaf 1) (.leaf 2)) (.leaf 3))
  assertEq "share apply cons"
    (CCtx.testShareApply (cctx xs => 1 :: xs) [2, 3]) [1, 2, 3]
  assertEq "share apply compose"
    (CCtx.testShareApply (cctx xs => 1 :: 2 :: xs) []) [1, 2]
  IO.println "all tests passed"

end Cctx.Tests
