module

import CCtx
import CCtx.Examples.Helpers

/-! Binary tree map via constructor contexts. -/

namespace CCtx.Examples.Tree
open CCtx.Examples.Helpers

inductive Tree where
  | leaf : Nat → Tree
  | bin  : Tree → Tree → Tree
  deriving BEq, Repr

instance : ToString Tree where
  toString t := toString (repr t)

/--
Map over a binary tree: finish the left subtree, then continue into the right
under `bin l' □` (Koka `tmap` / paper benchmark pattern).
-/
def tmap (t : Tree) (f : Nat → Nat) : Tree :=
  let rec go (t : Tree) (acc : Ctx Tree) : Tree :=
    match t with
    | .leaf n => acc ++. .leaf (f n)
    | .bin l r =>
      go r (acc ++ (cctx t => .bin (go l CCtx.empty) t))
  go t CCtx.empty

public def runTests : IO Unit := do
  assertEq "tree hole left"
    ((cctx t => .bin t (Tree.leaf 3)) ++. Tree.leaf 1)
    (Tree.bin (Tree.leaf 1) (Tree.leaf 3))
  assertEq "tree nested"
    ((cctx t => .bin (.bin t (.leaf 2)) (.leaf 3)) ++. .leaf 1)
    (Tree.bin (.bin (.leaf 1) (.leaf 2)) (.leaf 3))
  assertEq "tmap leaf"
    (tmap (.leaf 3) (· + 1)) (.leaf 4)
  assertEq "tmap bin"
    (tmap (.bin (.leaf 1) (.bin (.leaf 2) (.leaf 3))) (· * 10))
    (.bin (.leaf 10) (.bin (.leaf 20) (.leaf 30)))

end CCtx.Examples.Tree

/--
-/
#guard_msgs in
#eval CCtx.Examples.Tree.runTests
