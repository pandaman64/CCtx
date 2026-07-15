module

import CCtx.Basic
import CCtx.Elab
import CCtx.Lemmas
import all CCtx.Basic
import Lean.Util.ShareCommon

/-! Correctness tests for first-class constructor contexts. -/

namespace CCtx.Tests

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
    | i' + 1 => go i' (acc ++ (cctx ys => i' :: ys))
  go n CCtx.empty

/-- Two independent constructor contexts (paper §7.1 cons products). -/
private def partition {α : Type u} (xs : List α) (p : α → Bool) : List α × List α :=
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
private def split {α : Type u} (xs : List α) (p : α → Bool) : List (List α) :=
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
Map over a binary tree: finish the left subtree, then continue into the right
under `bin l' □` (Koka `tmap` / paper benchmark pattern).
-/
private def tmap (t : Tree) (f : Nat → Nat) : Tree :=
  let rec go (t : Tree) (acc : Ctx Tree) : Tree :=
    match t with
    | .leaf n => acc ++. .leaf (f n)
    | .bin l r =>
      go r (acc ++ (cctx t => .bin (go l CCtx.empty) t))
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

/-- Wrapper used to exercise shareCommon over an outer ctor that nests `CCtx`. -/
private structure CtxBox where
  ctx : Ctx (List Nat)

/-- Direct `shareCommon` on a context, then apply (external handle is terminal). -/
private def shareCommonApply : List Nat :=
  Lean.ShareCommon.shareCommon (cctx xs => 1 :: xs) ++. [2, 3]

/-- `shareCommon'` on a context, then apply. -/
private def shareCommonQuickApply : List Nat :=
  ShareCommon.shareCommon' (cctx xs => 7 :: xs) ++. [8]

/-- Nested: shareCommon on an outer structure containing a context. -/
private def shareCommonNestedApply : List Nat :=
  let b := Lean.ShareCommon.shareCommon { ctx := cctx xs => 1 :: 2 :: xs : CtxBox }
  b.ctx ++. [3]

/-- Capture a context in a Task and apply there (exercises MT foreach). -/
private def taskApply : IO (List Nat) := do
  let c : Ctx (List Nat) := cctx xs => 9 :: xs
  let t ← IO.asTask (pure (c ++. [10]))
  IO.ofExcept t.get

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
  testShareApply ((cctx xs => 1 :: xs) ++ (cctx ys => 2 :: ys)) [3]

/-!
Batteries-style difference list, with `apply : List α → List α` replaced by
`Ctx (List α)`. The invariant says every `DList` is denotationally
`fun ys => xs ++ ys` for `xs := toList d`.

See https://github.com/leanprover-community/batteries/blob/023ce7d62a0531e22a5331e20b587817a80d49ff/Batteries/Data/DList/Basic.lean.
-/

/--
A difference list backed by a constructor context.
`ctx ++. l` prepends the encoded list onto `l`.
-/
structure DList (α : Type u) where
  /-- Context whose hole is the list suffix. -/
  ctx : Ctx (List α)
  /-- Completely determined by `toList`: `ctx ++. l = toList ++ l`. -/
  invariant : ∀ l, ctx ++. l = (ctx ++. []) ++ l

namespace DList
variable {α : Type u}

theorem ext {d₁ d₂ : DList α} (h : d₁.ctx = d₂.ctx) : d₁ = d₂ :=
  match d₁, d₂, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `O(1)`. Empty difference list. -/
def empty : DList α where
  ctx := CCtx.empty
  invariant := by
    intro l
    simp

instance : EmptyCollection (DList α) := ⟨empty⟩
instance : Inhabited (DList α) := ⟨empty⟩

/-- Convert to a `List` by plugging `[]` into the hole. -/
def toList (d : DList α) : List α :=
  d.ctx ++. []

/-- Denotation is ordinary list prepend. -/
theorem toFun_eq_append (d : DList α) :
    d.ctx.toFun = fun ys => toList d ++ ys := by
  funext ys
  simpa [toList] using d.invariant ys

/-- `O(1)`. Singleton difference list. -/
def singleton (a : α) : DList α where
  ctx := cctx ys => a :: ys
  invariant := by
    intro l
    simp

/-- `O(1)`. Prepend an element. -/
def cons (a : α) (d : DList α) : DList α where
  ctx := (cctx ys => a :: ys) ++ d.ctx
  invariant := by
    intro l
    have h := d.invariant l
    simp_all [List.cons_append]

/-- `O(1)`. Append two difference lists. -/
def append (d₁ d₂ : DList α) : DList α where
  ctx := d₁.ctx ++ d₂.ctx
  invariant := by
    intro l
    have h₁ := d₁.invariant
    have h₂ := d₂.invariant
    simp only [CCtx.apply_compose]
    calc
      d₁.ctx ++. (d₂.ctx ++. l)
          = (d₁.ctx ++. []) ++ (d₂.ctx ++. l) := h₁ (d₂.ctx ++. l)
      _ = (d₁.ctx ++. []) ++ ((d₂.ctx ++. []) ++ l) := by rw [h₂ l]
      _ = ((d₁.ctx ++. []) ++ (d₂.ctx ++. [])) ++ l := by simp [List.append_assoc]
      _ = (d₁.ctx ++. (d₂.ctx ++. [])) ++ l := by rw [← h₁ (d₂.ctx ++. [])]

instance : Append (DList α) := ⟨append⟩

/-- `O(1)`. Append an element at the end. -/
def push (d : DList α) (a : α) : DList α where
  ctx := d.ctx ++ (cctx ys => a :: ys)
  invariant := by
    intro l
    have h := d.invariant
    simp only [CCtx.apply_compose]
    calc
      d.ctx ++. (a :: l)
          = (d.ctx ++. []) ++ (a :: l) := h (a :: l)
      _ = ((d.ctx ++. []) ++ [a]) ++ l := by simp [List.append_assoc]
      _ = (d.ctx ++. [a]) ++ l := by rw [← h [a]]

/-- Build a difference list by successive `cons` (O(|l|) frames). -/
def ofList : List α → DList α
  | [] => empty
  | x :: xs => cons x (ofList xs)

@[simp] theorem toList_empty : toList (empty : DList α) = [] := by
  simp [toList, empty]

@[simp] theorem toList_singleton (a : α) : toList (singleton a) = [a] := by
  simp [toList, singleton]

@[simp] theorem toList_cons (a : α) (d : DList α) :
    toList (cons a d) = a :: toList d := by
  simp [toList, cons]

@[simp] theorem toList_append (d₁ d₂ : DList α) :
    toList (d₁ ++ d₂) = toList d₁ ++ toList d₂ := by
  change d₁.ctx ++. (d₂.ctx ++. []) = (d₁.ctx ++. []) ++ (d₂.ctx ++. [])
  exact d₁.invariant (toList d₂)

@[simp] theorem toList_push (d : DList α) (a : α) :
    toList (d.push a) = toList d ++ [a] := by
  change d.ctx ++. (a :: []) = (d.ctx ++. []) ++ [a]
  simpa using d.invariant [a]

@[simp] theorem toList_ofList (xs : List α) : toList (ofList xs) = xs := by
  induction xs with
  | nil => simp [ofList]
  | cons x xs ih => simp [ofList, ih]

theorem ofList_append (xs ys : List α) :
    ofList xs ++ ofList ys = ofList (xs ++ ys) := by
  apply ext
  apply CCtx.ext
  rw [toFun_eq_append, toFun_eq_append]
  simp [toList_append, toList_ofList]

end DList

public def run : IO Unit := do
  IO.println "start"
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
    (((cctx n => Nest.wrap 1 n 2) ++ (cctx xs => Nest.tip xs)) ++. [3, 4])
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

  -- Batteries-style DList backed by Ctx.
  assertEq "dlist toList ofList" (DList.toList (DList.ofList [1, 2, 3])) [1, 2, 3]
  assertEq "dlist apply suffix"
    ((DList.ofList [1, 2]).ctx ++. [3, 4]) [1, 2, 3, 4]
  assertEq "dlist append"
    (DList.toList (DList.ofList [1] ++ DList.ofList [2, 3])) [1, 2, 3]
  assertEq "dlist push"
    (DList.toList ((DList.ofList [1, 2]).push 3)) [1, 2, 3]
  assertEq "dlist cons"
    (DList.toList (DList.cons 0 (DList.ofList [1, 2]))) [0, 1, 2]
  assertEq "dlist cons/push/append"
    (DList.toList (DList.append (DList.cons 0 (DList.push DList.empty 1)) (DList.ofList [2, 3]))) [0, 1, 2, 3]
  assertEq "dlist empty" (DList.toList (∅ : DList Nat)) []

  -- External handle survives shareCommon (terminal; hole pointer not rewritten).
  assertEq "shareCommon apply" shareCommonApply [1, 2, 3]
  assertEq "shareCommon' apply" shareCommonQuickApply [7, 8]
  assertEq "shareCommon nested" shareCommonNestedApply [1, 2, 3]
  assertEq "task apply" (← taskApply) [9, 10]

  IO.println "all tests passed"

end CCtx.Tests

/-!
Elaborator failure diagnostics (`#guard_msgs`).

Covers each `cctx` throw site: non-object LCNF fields, hole occurrence count,
non-constructor paths (`if` / `match` / calls / lambdas), hole lost under constructors,
and non-`CCtx` expected type.
-/

private inductive ScalarHole where
  | mk : UInt8 → ScalarHole

private inductive USizeHole where
  | mk : USize → USizeHole

private inductive FloatHole where
  | mk : Float → FloatHole

private inductive BinHole where
  | mk : Nat → Nat → BinHole

/-- Opaque so `if` / `match` do not reduce away before the path check. -/
private opaque elabFailBool : Bool
private opaque elabFailOpt : Option Nat
private opaque elabFailMap : List Nat → List Nat

/--
error: context hole at field 0 of `_private.CCtx.Test.0.ScalarHole.mk` is not a boxed object field
  scalar size=1 offset=0 : UInt8
Lean type:
  UInt8
only boxed holes are supported
-/
#guard_msgs in
example : CCtx ScalarHole UInt8 := cctx x => ScalarHole.mk x

/--
error: context hole at field 0 of `_private.CCtx.Test.0.USizeHole.mk` is not a boxed object field
  usize slot 0
Lean type:
  USize
only boxed holes are supported
-/
#guard_msgs in
example : CCtx USizeHole USize := cctx x => USizeHole.mk x

/--
error: context hole at field 0 of `_private.CCtx.Test.0.FloatHole.mk` is not a boxed object field
  scalar size=8 offset=0 : Float
Lean type:
  Float
only boxed holes are supported
-/
#guard_msgs in
example : CCtx FloatHole Float := cctx x => FloatHole.mk x

/--
error: context hole `xs` must appear exactly once (appeared 0 time(s))
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => [1, 2]

/--
error: context hole `t` must appear exactly once (appeared 2 time(s))
-/
#guard_msgs in
example : CCtx BinHole Nat := cctx t => BinHole.mk t t

/--
error: path to hole must be constructor applications, got
  xs.append [1]
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => List.append xs [1]

/--
error: path to hole must be constructor applications, got
  elabFailMap xs
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => elabFailMap xs

/--
error: path to hole must be constructor applications, got
  elabFailMap (1 :: xs)
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => elabFailMap (1 :: xs)

-- Hole under a constructor field that is itself a non-constructor application.
/--
error: path to hole must be constructor applications, got
  elabFailMap xs
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => 1 :: elabFailMap xs

-- `if` desugars to `Decidable.rec` (not a constructor spine).
/--
error: path to hole must be constructor applications, got
  Decidable.rec (fun h => (fun x => []) h) (fun h => (fun x => 1 :: xs) h) (instDecidableEqBool elabFailBool true)
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => if elabFailBool then 1 :: xs else []

/--
error: path to hole must be constructor applications, got
  match elabFailBool with
  | true => 1 :: xs
  | false => []
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => match elabFailBool with
    | true => 1 :: xs
    | false => []

/--
error: path to hole must be constructor applications, got
  match elabFailOpt with
  | some val => 1 :: xs
  | none => []
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => match elabFailOpt with
    | some val => 1 :: xs
    | none => []

-- Hole used as the `match` scrutinee (not under a constructor path).
/--
error: path to hole must be constructor applications, got
  match xs with
  | [] => [0]
  | head :: ys => ys
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => match xs with
    | [] => [0]
    | head :: ys => ys

-- Hole enclosed in a lambda (body is not a constructor application).
/--
error: path to hole must be constructor applications, got
  fun ys => xs
-/
#guard_msgs in
example : CCtx (List Nat → List Nat) (List Nat) := cctx xs => (fun ys => xs)

-- Outer hole captured inside another `cctx`.
/--
error: path to hole must be constructor applications, got
  fun x => (CCtx.internalMk 1 fun hole => xs :: hole).toFun (CCtx.empty.toFun x)
-/
#guard_msgs in
example : CCtx (CCtx (List (List Nat)) (List (List Nat))) (List Nat) :=
  cctx xs => (cctx ys => xs :: ys)

/--
error: hole does not occur under constructor `List.nil`
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => (fun _ => ([] : List Nat)) xs

/--
error: expected type
  Nat
is not a constructor context `CCtx _ _`
-/
#guard_msgs in
example : Nat := cctx xs => xs
