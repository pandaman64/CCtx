/-!
First-class constructor context (Minamide tuple).

**Logical model:** `CCtx α β` is a wrapper around a function `β → α`
(like `Array` wraps `List`). `apply` is application, `compose` is `∘`,
`empty` is `id`.

**Runtime:** values are Minamide tuples implemented in C (`c/lean_cctx.c`).
Operations and `mkN` are `@[extern]` with Lean bodies used by the kernel.
Exclusive contexts update the hole in place; shared contexts are path-copied.

`mkN` takes a denotation `f`; the Lean body is `⟨f⟩`, while C discards `f` and
builds the constructor handle. The elaborator/`cctx` must pass an `f` that
matches the tag and fields (unchecked trust boundary).

**Unique linear chain:** constructors on the path from `res` to the hole must
stay exclusively owned through `res` (siblings may be shared). The exclusive
fast path relies on this; see the spine invariant comment in `lean_cctx.c`.
-/

/--
Constructor context with result type `α` and hole type `β`.

Logically a function `β → α`. The constructor is private; build with `empty`,
`mkN`, `compose`, or `cctx`.
-/
structure CCtx (α : Type u) (β : Type v) where
  private mk ::
  /-- Denotation as a function (for proofs; prefer `apply` in executable code). -/
  toFun : β → α

/-- Homogeneous constructor context. -/
abbrev Ctx (α : Type u) := CCtx α α

namespace CCtx

/-- Empty context (`cctx hole => hole`). Logically `id`. -/
@[extern "lean_cctx_empty"]
def empty {α : Type u} : CCtx α α := ⟨id⟩

/--
Address of object-field `i` inside `x` (weak; not RC'd).
`x` is borrowed. For macros / advanced builders.
-/
@[extern "lean_cctx_field_addr"]
unsafe opaque fieldAddr {α : Type u} (x : @& α) (i : USize) : USize

/-!
## Direct constructors (`mk1` … `mk8`)

Each `mkN` allocates an `N`-field constructor of the given `tag`, with a hole at
`holeIdx`. The remaining `N-1` arguments are the non-hole fields in **ascending
field-index order**. The final argument `f` is the logical denotation
(`toFun (mkN … f) = f`); the runtime discards `f`.

Example (List.cons = tag 1, hole at tail = 1):
`mk2 1 head 1 (fun hole => head :: hole)` ≋ `cctx hole => head :: hole`.
-/

@[extern "lean_cctx_mk1"]
def mk1 {α : Type u} {β : Type v}
    (tag : UInt8) (holeIdx : USize) (f : β → α) : CCtx α β :=
  ⟨f⟩

@[extern "lean_cctx_mk2"]
def mk2 {α : Type u} {β : Type v} {γ : Type w}
    (tag : UInt8) (x0 : α) (holeIdx : USize) (f : γ → β) : CCtx β γ :=
  ⟨f⟩

@[extern "lean_cctx_mk3"]
def mk3 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
    (tag : UInt8) (x0 : α) (x1 : β) (holeIdx : USize) (f : δ → γ) : CCtx γ δ :=
  ⟨f⟩

@[extern "lean_cctx_mk4"]
def mk4 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (holeIdx : USize) (f : ε → δ) : CCtx δ ε :=
  ⟨f⟩

@[extern "lean_cctx_mk5"]
def mk5
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (holeIdx : USize)
    (f : ζ → ε) : CCtx ε ζ :=
  ⟨f⟩

@[extern "lean_cctx_mk6"]
def mk6
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (holeIdx : USize)
    (f : η → ζ) : CCtx ζ η :=
  ⟨f⟩

@[extern "lean_cctx_mk7"]
def mk7
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _} {θ : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (x5 : ζ)
    (holeIdx : USize) (f : θ → η) : CCtx η θ :=
  ⟨f⟩

@[extern "lean_cctx_mk8"]
def mk8
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _} {θ : Type _} {ι : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (x5 : ζ) (x6 : η)
    (holeIdx : USize) (f : ι → θ) : CCtx θ ι :=
  ⟨f⟩

/-- Plug `x` into the hole; consumes the context. Logically function application. -/
@[extern "lean_cctx_apply"]
def apply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  c.toFun x

/-- Compose; consumes both. Logically function composition. -/
@[extern "lean_cctx_compose"]
def compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ :=
  ⟨c1.toFun ∘ c2.toFun⟩

/--
Test helper: force the shared/copy path of `apply` without leaking.
Increments `res`, applies, then drops the spare reference.
Logically the same as `apply`.
-/
@[extern "lean_cctx_test_share_apply"]
def testShareApply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  apply c x

end CCtx

/-- Apply context: `c ++. x`. -/
infixr:65 " ++. " => CCtx.apply
