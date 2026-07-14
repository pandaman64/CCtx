module

import Cctx.Basic
import Cctx.Elab

/-! Correctness tests for first-class constructor contexts. -/

namespace Cctx.Tests

/--
Test helper: force the shared/copy path of `apply` without leaking.
Not part of the public library API.
-/
@[extern "lean_cctx_test_share_apply"]
private def testShareApply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  CCtx.apply c x

/--
Test helper: force shared `compose` (both spines) without leaking.
Not part of the public library API.
-/
@[extern "lean_cctx_test_share_compose"]
private def testShareCompose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ :=
  CCtx.compose c1 c2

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

/-!
Constructors with mixed unboxed scalars and a boxed hole.
Source field indices and boxed slot indices intentionally diverge for `mid`.
-/
private inductive Mixed where
  | mid : UInt8 → List Nat → UInt32 → Mixed
  | before : Float → USize → List Nat → Mixed
  | after : List Nat → UInt16 → UInt64 → Mixed
  | wide : UInt8 → Float32 → List Nat → UInt16 → UInt32 → UInt64 → USize → Mixed
  deriving BEq, Repr

private def f32_2_25 : Float32 := Float32.ofBits 0x40100000

private instance : ToString Mixed where
  toString t := toString (repr t)

/-- Nested spine across differently laid-out constructors. -/
private inductive Nest where
  | tip : List Nat → Nest
  | wrap : UInt8 → Nest → UInt32 → Nest
  deriving BEq, Repr

private instance : ToString Nest where
  toString t := toString (repr t)

/-- Build `[n-1, …, 0]` via successive exclusive compose (also exercises depth > 64). -/
private def deepCons (n : Nat) : List Nat :=
  let rec go (i : Nat) (acc : Ctx (List Nat)) : List Nat :=
    match i with
    | 0 => acc ++. []
    | i' + 1 => go i' (CCtx.compose acc (cctx ys => i' :: ys))
  go n CCtx.empty

/-- Two independent constructor contexts (paper §7.1 cons products). -/
private def partition {α : Type u} (xs : List α) (p : α → Bool) : List α × List α :=
  let rec go (xs : List α) (yes : Ctx (List α)) (no : Ctx (List α)) : List α × List α :=
    match xs with
    | [] => (yes ++. [], no ++. [])
    | x :: xs =>
      if p x then
        go xs (CCtx.compose yes (cctx ys => x :: ys)) no
      else
        go xs yes (CCtx.compose no (cctx ys => x :: ys))
  go xs CCtx.empty CCtx.empty

/--
Split a list into groups. Whenever we encounter an element that satisfies `p`,
we start a new group. Otherwise, we add the element to the current group.
-/
private def split {α : Type u} (xs : List α) (p : α → Bool) : List (List α) :=
  let rec go (xs : List α) (current : Ctx (List α)) (all : Ctx (List (List α))) : List (List α) :=
    match xs with
    | [] => all ++. [current ++. []]
    | x :: xs =>
      if p x then
        go xs (cctx ys => x :: ys) (CCtx.compose all (cctx ys => (current ++. []) :: ys))
      else
        go xs (CCtx.compose current (cctx ys => x :: ys)) all
  go xs CCtx.empty CCtx.empty

/--
Map over a binary tree: finish the left subtree, then continue into the right
under `bin l' □` (Koka `tmap` / paper benchmark pattern).
-/
private def tmap (t : Tree) (f : Nat → Nat) : Tree :=
  let rec go (t : Tree) (acc : Ctx Tree) : Tree :=
    match t with
    | .leaf n => acc ++. .leaf (f n)
    | .bin l r =>
      go r (CCtx.compose acc (cctx t => .bin (go l CCtx.empty) t))
  go t CCtx.empty

/-- Exercise unsaturated `toFun` (Lean PAP) with a non-closed context. -/
private def toFunMulti (n : Nat) : List Nat × List Nat :=
  let f := (cctx xs => n :: xs).toFun
  (f [2], f [3])

/-- Force a call through a stored function value (Lean closure / `lean_apply`). -/
@[noinline]
private def callFun (f : List Nat → List Nat) (xs : List Nat) : List Nat :=
  f xs

/--
Store `c.toFun` in a variable and apply via `callFun`, so codegen cannot
specialize to a direct `lean_cctx_to_fun(c, x)` and must go through a closure.
-/
private def toFunStored (n : Nat) : List Nat × List Nat :=
  let f := (cctx xs => n :: xs).toFun
  (callFun f [2], callFun f [3])

/-- Same, but keep `f` in a list so the value is clearly first-class. -/
private def toFunStoredInList (n : Nat) : List Nat :=
  let fs := [(cctx xs => n :: xs).toFun]
  match fs with
  | f :: _ => callFun f [9, 8]
  | [] => []

/-- Shared compose then apply (exercises path-copy of both spines). -/
private def shareComposeApply : List Nat :=
  testShareCompose (cctx xs => 1 :: xs) (cctx ys => 2 :: ys) ++. [3]

/-- Shared compose across mixed layouts. -/
private def shareComposeNest : Nest :=
  testShareCompose
    (cctx n => Nest.wrap 1 n 2)
    (cctx xs => Nest.tip xs) ++. [3, 4]

/-- Reuse a composed context via shared apply. -/
private def shareApplyAfterCompose : List Nat :=
  testShareApply
    (CCtx.compose (cctx xs => 1 :: xs) (cctx ys => 2 :: ys))
    [3]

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
  assertEq "tmap leaf"
    (tmap (.leaf 3) (· + 1)) (.leaf 4)
  assertEq "tmap bin"
    (tmap (.bin (.leaf 1) (.bin (.leaf 2) (.leaf 3))) (· * 10))
    (.bin (.leaf 10) (.bin (.leaf 20) (.leaf 30)))
  assertEq "partition empty"
    (partition ([] : List Nat) (· % 2 == 0)) (([], []))
  assertEq "partition odds evens"
    (partition [1, 2, 3, 4, 5] (· % 2 == 0)) ([2, 4], [1, 3, 5])
  assertEq "partition all yes"
    (partition [2, 4, 6] (· % 2 == 0)) ([2, 4, 6], [])
  assertEq "partition all no"
    (partition [1, 3, 5] (· % 2 == 0)) ([], [1, 3, 5])
  assertEq "split empty"
    (split ([] : List Nat) (· == 0)) [[]]
  assertEq "split on zero"
    (split [1, 2, 0, 3, 4, 0, 5] (· == 0))
    [[1, 2], [0, 3, 4], [0, 5]]
  assertEq "split no separator"
    (split [1, 2, 3] (· == 0)) [[1, 2, 3]]
  assertEq "share apply cons"
    (testShareApply (cctx xs => 1 :: xs) [2, 3]) [1, 2, 3]
  assertEq "share apply compose"
    (testShareApply (cctx xs => 1 :: 2 :: xs) []) [1, 2]
  assertEq "share compose apply" shareComposeApply [1, 2, 3]
  assertEq "share apply after compose" shareApplyAfterCompose [1, 2, 3]

  -- Scalar siblings; hole is boxed `List Nat` (source index ≠ boxed slot for `mid`).
  assertEq "mixed mid"
    ((cctx xs => Mixed.mid 7 xs 99) ++. [1, 2])
    (Mixed.mid 7 [1, 2] 99)
  assertEq "mixed before"
    ((cctx xs => Mixed.before 1.5 (USize.ofNat 42) xs) ++. [3])
    (Mixed.before 1.5 (USize.ofNat 42) [3])
  assertEq "mixed after"
    ((cctx xs => Mixed.after xs 5 1000) ++. [8, 9])
    (Mixed.after [8, 9] 5 1000)
  assertEq "mixed wide"
    ((cctx xs => Mixed.wide 1 f32_2_25 xs 3 4 5 (USize.ofNat 6)) ++. [7])
    (Mixed.wide 1 f32_2_25 [7] 3 4 5 (USize.ofNat 6))

  assertEq "share mixed mid"
    (testShareApply (cctx xs => Mixed.mid 7 xs 99) [1, 2])
    (Mixed.mid 7 [1, 2] 99)
  assertEq "share mixed wide"
    (testShareApply
      (cctx xs => Mixed.wide 1 f32_2_25 xs 3 4 5 (USize.ofNat 6)) [7])
    (Mixed.wide 1 f32_2_25 [7] 3 4 5 (USize.ofNat 6))

  assertEq "nest mixed layouts"
    ((cctx xs => Nest.wrap 9 (.tip xs) 11) ++. [1, 2])
    (Nest.wrap 9 (.tip [1, 2]) 11)
  assertEq "nest compose across layouts"
    (CCtx.compose
      (cctx n => Nest.wrap 1 n 2)
      (cctx xs => Nest.tip xs) ++. [3, 4])
    (Nest.wrap 1 (.tip [3, 4]) 2)
  assertEq "share nest"
    (testShareApply (cctx xs => Nest.wrap 9 (.tip xs) 11) [1, 2])
    (Nest.wrap 9 (.tip [1, 2]) 11)
  assertEq "share compose nest" shareComposeNest
    (Nest.wrap 1 (.tip [3, 4]) 2)

  -- toFun: extern is apply; unsaturated toFun is a Lean PAP.
  assertEq "toFun once"
    ((cctx xs => 1 :: xs).toFun [2, 3]) [1, 2, 3]
  assertEq "toFun empty"
    ((CCtx.empty : Ctx (List Nat)).toFun [1]) [1]
  assertEq "toFun nested"
    ((cctx xs => 1 :: 2 :: xs).toFun []) [1, 2]
  let (a, b) := toFunMulti 1
  assertEq "toFun multi first" a [1, 2]
  assertEq "toFun multi second" b [1, 3]
  let (c1, c2) := toFunStored 1
  assertEq "toFun stored first" c1 [1, 2]
  assertEq "toFun stored second" c2 [1, 3]
  assertEq "toFun stored in list" (toFunStoredInList 7) [7, 9, 8]

  -- Depth formerly limited by PATH_MAX=64.
  assertEq "deep compose 100"
    (deepCons 100)
    ((List.range 100).reverse)
  assertEq "deep compose 128"
    (deepCons 128)
    ((List.range 128).reverse)

  -- Identity / empty-edge compose after sharing.
  assertEq "share compose empty left"
    (testShareCompose (cctx xs => xs) (cctx ys => 9 :: ys) ++. []) [9]
  assertEq "share compose empty right"
    (testShareCompose (cctx xs => 9 :: xs) (cctx ys => ys) ++. []) [9]

  IO.println "all tests passed"

end Cctx.Tests

/-! Scalar-hole diagnostic (elaborator rejects non-object holes via LCNF layout). -/

private inductive ScalarHole where
  | mk : UInt8 → ScalarHole

/--
error: context hole at field 0 of `_private.Cctx.Test.0.ScalarHole.mk` is not a boxed object field
  scalar size=1 offset=0 : UInt8
Lean type:
  UInt8
only boxed holes are supported
-/
#guard_msgs in
example : CCtx ScalarHole UInt8 := cctx x => ScalarHole.mk x
