module

import CCtx
import all CCtx.Basic
import CCtx.Examples.Helpers

/-!
Batteries-style difference list, with `apply : List α → List α` replaced by
`Ctx (List α)`. The invariant says every `DList` is denotationally
`fun ys => xs ++ ys` for `xs := toList d`.

See https://github.com/leanprover-community/batteries/blob/023ce7d62a0531e22a5331e20b587817a80d49ff/Batteries/Data/DList/Basic.lean.
-/

namespace CCtx.Examples.DList
open CCtx.Examples.Helpers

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

public def runTests : IO Unit := do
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

end CCtx.Examples.DList

/--
-/
#guard_msgs in
#eval CCtx.Examples.DList.runTests
