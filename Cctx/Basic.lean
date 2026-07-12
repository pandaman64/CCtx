/-!
First-class constructor context (Minamide tuple).

Runtime representation is defined in C (`c/lean_cctx.c`), not as a Lean structure.
Exclusive contexts update the hole in place; shared contexts are path-copied.

Contexts are built with `mk1`…`mk8`, which allocate the constructor in C.
Lean never constructs a value containing a hole marker.

**Unique linear chain:** constructors on the path from `res` to the hole must
stay exclusively owned through `res` (siblings may be shared). The exclusive
fast path relies on this; see the spine invariant comment in `lean_cctx.c`.
-/

/-- Constructor context with result type `α` and hole type `β`. -/
opaque CCtx (α : Type u) (β : Type v) : Type (max u v)

/-- Homogeneous constructor context. -/
abbrev Ctx (α : Type u) := CCtx α α

namespace CCtx

/-- Empty context (`cctx hole => hole`). -/
@[extern "lean_cctx_empty"]
unsafe opaque empty {α : Type u} : CCtx α α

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
field-index order**.

Example (List.cons = tag 1, hole at tail = 1):
`mk2 1 head 1` ≋ `cctx hole => head :: hole`.
-/

@[extern "lean_cctx_mk1"]
unsafe opaque mk1 {α : Type u} {β : Type v}
    (tag : UInt8) (holeIdx : USize) : CCtx α β

@[extern "lean_cctx_mk2"]
unsafe opaque mk2 {α : Type u} {β : Type v} {γ : Type w}
    (tag : UInt8) (x0 : α) (holeIdx : USize) : CCtx β γ

@[extern "lean_cctx_mk3"]
unsafe opaque mk3 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
    (tag : UInt8) (x0 : α) (x1 : β) (holeIdx : USize) : CCtx γ δ

@[extern "lean_cctx_mk4"]
unsafe opaque mk4 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (holeIdx : USize) : CCtx δ ε

@[extern "lean_cctx_mk5"]
unsafe opaque mk5
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (holeIdx : USize) : CCtx ε ζ

@[extern "lean_cctx_mk6"]
unsafe opaque mk6
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (holeIdx : USize) : CCtx ζ η

@[extern "lean_cctx_mk7"]
unsafe opaque mk7
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _} {θ : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (x5 : ζ)
    (holeIdx : USize) : CCtx η θ

@[extern "lean_cctx_mk8"]
unsafe opaque mk8
    {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y} {ζ : Type z}
    {η : Type _} {θ : Type _} {ι : Type _}
    (tag : UInt8) (x0 : α) (x1 : β) (x2 : γ) (x3 : δ) (x4 : ε) (x5 : ζ) (x6 : η)
    (holeIdx : USize) : CCtx θ ι

/-- Plug `x` into the hole; consumes the context. -/
@[extern "lean_cctx_apply"]
unsafe opaque apply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α

/-- Compose; consumes both. -/
@[extern "lean_cctx_compose"]
unsafe opaque compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ

/--
Test helper: force the shared/copy path of `apply` without leaking.
Increments `res`, applies, then drops the spare reference.
-/
@[extern "lean_cctx_test_share_apply"]
unsafe opaque testShareApply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α

end CCtx

/-- Apply context: `c ++. x`. -/
infixr:65 " ++. " => CCtx.apply
