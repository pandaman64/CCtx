module

public import CCtx.Basic
public import CCtx.Elab
import all CCtx.Basic

/-!
Equational lemmas from the logical model (`CCtx` ≃ function).
-/

public section

namespace CCtx

@[ext]
theorem ext {α : Type u} {β : Type v} {c₁ c₂ : CCtx α β}
    (h : c₁.toFun = c₂.toFun) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all [toFun]

@[simp]
theorem toFun_inj {α : Type u} {β : Type v} {c₁ c₂ : CCtx α β} :
    c₁.toFun = c₂.toFun ↔ c₁ = c₂ := by
  cases c₁; cases c₂; simp [toFun]

@[simp, grind =]
theorem apply_def {α : Type u} {β : Type v} (c : CCtx α β) (x : β) :
    apply c x = c.toFun x := (rfl)

@[simp, grind =]
theorem apply_empty {α : Type u} (x : α) : apply empty x = x := (rfl)

@[simp, grind =]
theorem apply_compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) (x : γ) :
    apply (c1 ++ c2) x = apply c1 (apply c2 x) := (rfl)

@[simp, grind =]
theorem toFun_empty {α : Type u} : (empty : CCtx α α).toFun = id := (rfl)

@[simp, grind =]
theorem toFun_compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) :
    (c1 ++ c2).toFun = c1.toFun ∘ c2.toFun := (rfl)

@[simp] theorem compose_eq {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : compose c1 c2 = c1 ++ c2 := (rfl)

@[simp, grind =]
theorem toFun_internalMk {α : Type u} {β : Type v}
    (holeIdx : UInt8) (f : β → α) :
    (internalMk holeIdx f).toFun = f := (rfl)

/-- `cctx` elaborates so the denotation matches the body. -/
example : (cctx xs => 1 :: xs).toFun = fun xs => 1 :: xs := by simp

example : (cctx xs => 1 :: 2 :: xs).toFun = fun xs => 1 :: 2 :: xs := by
  funext xs; simp

example : (cctx xs => 1 :: xs) ++. [2, 3] = [1, 2, 3] := by simp

end CCtx
