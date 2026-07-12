import Cctx.Basic
import Cctx.List

/-! Correctness tests for first-class constructor contexts. -/

namespace Cctx.Tests

def assertEq {α} [BEq α] [ToString α] (label : String) (got expected : α) : IO Unit := do
  if got == expected then
    IO.println s!"ok  {label}"
  else
    throw <| IO.userError s!"FAIL {label}: got {got}, expected {expected}"

inductive Tree where
  | leaf : Nat → Tree
  | bin  : Tree → Tree → Tree
  deriving BEq, Repr

/-- `Tree.bin` constructor tag. -/
def treeBinTag : UInt8 := 1

instance : ToString Tree where
  toString t := toString (repr t)

unsafe def run : IO Unit := do
  IO.println "start"
  assertEq "empty ++. list" (CCtx.empty ++. [1, 2]) [1, 2]
  assertEq "mk2 cons ++. nil"
    ((CCtx.mk2 (β := List Nat) CCtx.listConsTag (1 : Nat) 1) ++. ([] : List Nat)) [1]
  assertEq "compose two cons"
    (CCtx.compose
      (CCtx.mk2 (β := List Nat) CCtx.listConsTag (1 : Nat) 1)
      (CCtx.mk2 (β := List Nat) CCtx.listConsTag (2 : Nat) 1) ++. ([] : List Nat))
    [1, 2]
  assertEq "consHole" (CCtx.consHole 7 ++. [8, 9]) [7, 8, 9]
  assertEq "empty ++ consHole"
    (CCtx.compose CCtx.empty (CCtx.consHole 1) ++. ([] : List Nat)) [1]
  assertEq "consHole ++ empty"
    (CCtx.compose (CCtx.consHole 1) CCtx.empty ++. ([] : List Nat)) [1]
  assertEq "mapTd" (List.mapTd [1, 2, 3] (· + 1)) [2, 3, 4]
  assertEq "mapTd empty" (List.mapTd ([] : List Nat) (· + 1)) []
  assertEq "mapTd id" (List.mapTd [10, 20, 30] id) [10, 20, 30]
  assertEq "tree hole left"
    ((CCtx.mk2 (β := Tree) treeBinTag (Tree.leaf 3) 0) ++. (Tree.leaf 1))
    (Tree.bin (Tree.leaf 1) (Tree.leaf 3))
  assertEq "share apply consHole"
    (CCtx.testShareApply (CCtx.consHole 1) [2, 3]) [1, 2, 3]
  assertEq "share apply compose"
    (CCtx.testShareApply
      (CCtx.compose (CCtx.consHole 1) (CCtx.consHole 2)) ([] : List Nat))
    [1, 2]
  IO.println "all tests passed"

end Cctx.Tests
