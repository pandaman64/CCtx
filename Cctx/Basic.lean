module

/-!
First-class constructor context (Minamide tuple).

**Logical model:** `CCtx α β` is a wrapper around a function `β → α`
(like `Array` wraps `List`). `apply` is application, `compose` is `∘`,
`empty` is `id`. The constructor `ofFun` is private; build values with
`empty`, `mk`, `compose`, or `cctx`. Equational lemmas live in `Cctx.Lemmas`.

**Runtime:** values are Minamide tuples implemented in C (`c/lean_cctx.c`).
Operations, `mk`, and `toFun` are `@[extern]` with Lean bodies used by the
kernel. Exclusive contexts update the hole in place (O(1)); shared contexts
are path-copied by walking a per-node path index stored past any unboxed
scalars. `toFun` is a def (not a structure projection) so LCNF keeps the
extern call; its C implementation is apply. Partial `c.toFun` is a Lean PAP;
repeated applications share the handle and path-copy.

`mk` takes a boxed object-slot index and a denotation `f`; the Lean body is
`⟨f⟩`. At runtime C evaluates `f(sentinel)` so Lean allocates the real
constructor layout (including unboxed scalar siblings), then clones it with a
trailing path-index byte set to that slot. The hole must be a boxed field;
unboxed/scalar holes are rejected.

**Unique linear chain:** constructors on the path from `res` to the hole must
stay exclusively owned through `res` (siblings may be shared). The exclusive
fast path relies on this; see the spine invariant comment in `lean_cctx.c`.
-/

public section

/--
Constructor context with result type `α` and hole type `β`.

Logically a function `β → α`. Construct with `empty`, `mk`, `compose`, or `cctx`.
-/
structure CCtx (α : Type u) (β : Type v) where
  private ofFun ::
  /-- Logical denotation of a constructor context as a function. -/
  private den : β → α

/-- Homogeneous constructor context. -/
abbrev Ctx (α : Type u) := CCtx α α

namespace CCtx

/--
Denotation as a function. At runtime, `lean_cctx_to_fun` is apply (arity 2).
Partial `c.toFun` is a Lean PAP; multiple applications path-copy.
Prefer `apply` / `++.` when you do not need the reusable function.

Implemented as a def (not a structure projection): LCNF unfolds non-builtin
projections and would ignore `@[extern]` on a field accessor.
-/
@[extern "lean_cctx_to_fun"]
def toFun {α : Type u} {β : Type v} (c : CCtx α β) : β → α :=
  c.den

/-- Empty context (`cctx hole => hole`). Logically `id`. -/
@[extern "lean_cctx_empty"]
def empty {α : Type u} : CCtx α α := ofFun id

/-!
## Frame constructor (`mk`)

`mk holeIdx f` builds a one-frame context whose denotation is `f`
(`toFun (mk holeIdx f) = f`). `holeIdx` is the **boxed object slot** of the
hole (the LCNF `CtorFieldInfo.object i` index), not the source field index;
the runtime uses it as the path index after applying `f` to a hole sentinel.

Example (`List.cons` hole at the boxed tail slot `1`):
`mk 1 (fun hole => head :: hole)` ≋ `cctx hole => head :: hole`.
-/

@[extern "lean_cctx_mk"]
def mk {α : Type u} {β : Type v}
    (holeIdx : USize) (f : β → α) : CCtx α β :=
  ofFun f

/-- Plug `x` into the hole; consumes the context. Logically function application. -/
@[extern "lean_cctx_apply"]
def apply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  c.toFun x

/-- Compose; consumes both. Logically function composition. -/
@[extern "lean_cctx_compose"]
def compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ :=
  ofFun (c1.toFun ∘ c2.toFun)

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
