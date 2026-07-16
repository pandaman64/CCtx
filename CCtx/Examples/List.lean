module

import CCtx
import CCtx.Examples.Helpers

/-! List builders and basic constructor-context examples. -/

namespace CCtx.Examples.List
open CCtx.Examples.Helpers

/-- Build `[n-1, …, 0]` via successive exclusive compose (also exercises depth > 64). -/
def deepCons (n : Nat) : List Nat :=
  let rec go (i : Nat) (acc : Ctx (List Nat)) : List Nat :=
    match i with
    | 0 => acc ++. []
    | i' + 1 => go i' (acc ++ (cctx ys => i' :: ys))
  go n CCtx.empty

/-- Two independent constructor contexts (paper §7.1 cons products). -/
def partition {α : Type u} (xs : List α) (p : α → Bool) : List α × List α :=
  let rec go (xs : List α) (yes : Ctx (List α)) (no : Ctx (List α)) : List α × List α :=
    match xs with
    | [] => (yes ++. [], no ++. [])
    | x :: xs =>
      if p x then
        go xs (yes ++ (cctx ys => x :: ys)) no
      else
        go xs yes (no ++ (cctx ys => x :: ys))
  go xs CCtx.empty CCtx.empty

/--
Split a list into groups. Whenever we encounter an element that satisfies `p`,
we start a new group. Otherwise, we add the element to the current group.
-/
def split {α : Type u} (xs : List α) (p : α → Bool) : List (List α) :=
  let rec go (xs : List α) (current : Ctx (List α)) (all : Ctx (List (List α))) : List (List α) :=
    match xs with
    | [] => all ++. [current ++. []]
    | x :: xs =>
      if p x then
        go xs (cctx ys => x :: ys) (all ++ (cctx ys => (current ++. []) :: ys))
      else
        go xs (current ++ (cctx ys => x :: ys)) all
  go xs CCtx.empty CCtx.empty

/--
Extend `ctx` by the elements of `xs` in order, returning a context whose hole is
the list suffix. Default `ctx` is empty, so `appendAux xs ++. ys = xs ++ ys`.
-/
def appendAux {α : Type u} (xs : List α) (ctx : Ctx (List α) := CCtx.empty) : Ctx (List α) :=
  match xs with
  | [] => ctx
  | x :: xs => appendAux xs (ctx ++ (cctx ys => x :: ys))

/-- Append via a constructor context: `append xs ys = xs ++ ys`. -/
def append {α : Type u} (xs : List α) (ys : List α) : List α :=
  appendAux xs ++. ys

/--
Concatenate a list of lists by threading one context through successive
`appendAux` calls (tail-recursive, no intermediate concatenations).
-/
def flatten {α : Type u} (xss : List (List α)) (ctx : Ctx (List α) := CCtx.empty) : List α :=
  match xss with
  | [] => ctx ++. []
  | xs :: xss => flatten xss (appendAux xs ctx)

/-- Exercise unsaturated `toFun` (Lean PAP) with a non-closed context. -/
def toFunMulti (n : Nat) : List Nat × List Nat :=
  let f := (cctx xs => n :: xs).toFun
  (f [2], f [3])

/-- Force a call through a stored function value (Lean closure / `lean_apply`). -/
@[noinline]
def callFun (f : List Nat → List Nat) (xs : List Nat) : List Nat :=
  f xs

/--
Store `c.toFun` in a variable and apply via `callFun`, so codegen cannot
specialize to a direct `lean_cctx_to_fun(c, x)` and must go through a closure.
-/
def toFunStored (n : Nat) : List Nat × List Nat :=
  let f := (cctx xs => n :: xs).toFun
  (callFun f [2], callFun f [3])

/-- Same, but keep `f` in a list so the value is clearly first-class. -/
def toFunStoredInList (n : Nat) : List Nat :=
  let fs := [(cctx xs => n :: xs).toFun]
  match fs with
  | f :: _ => callFun f [9, 8]
  | [] => []

/-- Shared compose then apply (exercises path-copy of both spines). -/
def shareComposeApply : List Nat :=
  testShareCompose (cctx xs => 1 :: xs) (cctx ys => 2 :: ys) ++. [3]

/-- Reuse a composed context via shared apply. -/
def shareApplyAfterCompose : List Nat :=
  testShareApply ((cctx xs => 1 :: xs) ++ (cctx ys => 2 :: ys)) [3]

public def runTests : IO Unit := do
  assertEq "empty" ((cctx xs => xs) ++. [1, 2]) [1, 2]
  assertEq "cons" ((cctx xs => 1 :: xs) ++. [2, 3]) [1, 2, 3]
  assertEq "nested cons"
    ((cctx xs => 1 :: 2 :: xs) ++. []) [1, 2]
  assertEq "compose via nested"
    ((cctx xs => 7 :: xs) ++. [8, 9]) [7, 8, 9]
  assertEq "empty compose left"
    (((CCtx.empty : Ctx (List Nat)) ++ (cctx ys => 1 :: ys)) ++. []) [1]
  assertEq "empty compose right"
    (((cctx xs => 1 :: xs) ++ (CCtx.empty : Ctx (List Nat))) ++. []) [1]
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
  assertEq "appendAux empty"
    (appendAux ([] : List Nat) ++. [1, 2]) [1, 2]
  assertEq "appendAux prefix"
    (appendAux [1, 2] ++. [3, 4]) [1, 2, 3, 4]
  assertEq "appendAux under ctx"
    (appendAux [2, 3] (cctx ys => 1 :: ys) ++. [4]) [1, 2, 3, 4]
  assertEq "append empty left" (append ([] : List Nat) [1, 2]) [1, 2]
  assertEq "append empty right" (append [1, 2] ([] : List Nat)) [1, 2]
  assertEq "append both" (append [1, 2] [3, 4]) [1, 2, 3, 4]
  assertEq "flatten empty" (flatten ([] : List (List Nat))) []
  assertEq "flatten singles" (flatten [[1], [2], [3]]) [1, 2, 3]
  assertEq "flatten nested" (flatten [[1, 2], [], [3, 4]]) [1, 2, 3, 4]
  assertEq "flatten under ctx"
    (flatten [[2], [3]] (cctx ys => 1 :: ys)) [1, 2, 3]
  assertEq "share apply cons"
    (testShareApply (cctx xs => 1 :: xs) [2, 3]) [1, 2, 3]
  assertEq "share apply compose"
    (testShareApply (cctx xs => 1 :: 2 :: xs) []) [1, 2]
  assertEq "share compose apply" shareComposeApply [1, 2, 3]
  assertEq "share apply after compose" shareApplyAfterCompose [1, 2, 3]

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

end CCtx.Examples.List

/--
-/
#guard_msgs in
#eval CCtx.Examples.List.runTests
