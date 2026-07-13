module

public import Cctx.Basic
public import Cctx.Elab

/-! Equational lemmas from the logical model (`CCtx` ≃ function). -/

public section

namespace CCtx

@[simp, grind =]
theorem apply_empty {α : Type u} (x : α) : apply empty x = x := rfl

@[simp, grind =]
theorem apply_compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) (x : γ) :
    apply (compose c1 c2) x = apply c1 (apply c2 x) := rfl

@[simp, grind =]
theorem toFun_empty {α : Type u} : (empty : CCtx α α).toFun = id := rfl

@[simp, grind =]
theorem toFun_compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) :
    (compose c1 c2).toFun = c1.toFun ∘ c2.toFun := rfl

@[simp, grind =]
theorem toFun_mk {α : Type u} {β : Type v}
    (holeIdx : USize) (f : β → α) :
    (mk holeIdx f).toFun = f := rfl

/-- `cctx` elaborates so the denotation matches the body. -/
example : (cctx xs => 1 :: xs).toFun = fun xs => 1 :: xs := rfl

example : (cctx xs => 1 :: 2 :: xs).toFun = fun xs => 1 :: 2 :: xs := rfl

example : (cctx xs => 1 :: xs) ++. [2, 3] = [1, 2, 3] := rfl

end CCtx
