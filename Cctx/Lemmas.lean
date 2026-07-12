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
theorem toFun_mk1 {α : Type u} {β : Type v}
    (tag : UInt8) (holeIdx : USize) (f : β → α) :
    (mk1 tag holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk2 {α : Type u} {β : Type v} {γ : Type w}
    (tag : UInt8) (x0 : α) (holeIdx : USize) (f : γ → β) :
    (mk2 tag x0 holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk3 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
    (tag : UInt8) (x0 : α) (x1 : β) (holeIdx : USize) (f : δ → γ) :
    (mk3 tag x0 x1 holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk4 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (holeIdx : USize) (f : ε → δ) :
    (mk4 tag x0 x1 x2 holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk5
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (holeIdx : USize) (f : ζ → ε) :
    (mk5 tag x0 x1 x2 x3 holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk6
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (holeIdx : USize)
    (f : η → ζ) :
    (mk6 tag x0 x1 x2 x3 x4 holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk7
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _} {θ : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (x5 : ζ)
    (holeIdx : USize) (f : θ → η) :
    (mk7 tag x0 x1 x2 x3 x4 x5 holeIdx f).toFun = f := rfl

@[simp, grind =]
theorem toFun_mk8
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _} {θ : Type _} {ι : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (x5 : ζ) (x6 : η)
    (holeIdx : USize) (f : ι → θ) :
    (mk8 tag x0 x1 x2 x3 x4 x5 x6 holeIdx f).toFun = f := rfl

/-- `cctx` elaborates so the denotation matches the body. -/
example : (cctx xs => 1 :: xs).toFun = fun xs => 1 :: xs := rfl

example : (cctx xs => 1 :: 2 :: xs).toFun = fun xs => 1 :: 2 :: xs := rfl

example : (cctx xs => 1 :: xs) ++. [2, 3] = [1, 2, 3] := rfl

end CCtx
