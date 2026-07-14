module

/-!
First-class constructor context (Minamide tuple).

**Logical model:** `CCtx α β` is a wrapper around a function `β → α`
(like `Array` wraps `List`). `apply` is application, `compose` is `∘`,
`empty` is `id`. The constructor `ofFun` is private; build values with
`empty`, `compose` / `++`, or `cctx` (preferred). Equational lemmas live in
`Cctx.Lemmas`.

**Runtime:** values are Minamide tuples implemented in C (`c/lean_cctx.c`).
Operations, `internalMk`, and `toFun` are `@[extern]` with Lean bodies used by
the kernel. Exclusive contexts update the hole in place (O(1)); shared
contexts are path-copied by walking a per-node path index stored in the last
byte of each path node's size-class allocation.

**Path-index layout cost:** Lean has no spare header field like Koka's
`_field_idx`, so each path node is cloned with a trailing path-index byte at
the end of its size class. That often makes nodes one size class larger than a
normal Lean constructor of the same shape, and `apply` leaves that layout on
the result spine. Adopt sizes from the source slot then `+1`, so when the Lean
object already had alignment pad we may bump an extra size class. Path bytes
also affect `sharecommon` (ctors compare the whole slot). These are
representation costs, not semantic bugs.

`toFun` is a def (not a structure projection) so LCNF keeps the extern call;
its C implementation is apply. Prefer `apply` / `++.` and `compose` / `++` in
programs; use `toFun` for the logical denotation and equational reasoning.
Partial `c.toFun` is a Lean PAP and path-copies on reuse.

`internalMk` is the elaborator/`cctx` frame constructor. Prefer `cctx`.

**Unique linear chain:** constructors on the path from `res` to the hole must
stay exclusively owned through `res` (siblings may be shared). The public API
does not expose path nodes. See the spine invariant comment in `lean_cctx.c`.
-/

public section

/--
Constructor context with result type `α` and hole type `β`.

Logically a function `β → α`. Construct with `empty`, `compose` / `++`, or `cctx`.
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

Prefer `apply` / `++.` and `compose` / `++` in programs. Use `toFun` for logic
and lemmas. Partial `c.toFun` is a Lean PAP; multiple applications path-copy.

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
## Frame constructor (`internalMk`)

`internalMk holeIdx f` builds a one-frame context whose denotation is `f`
(`toFun (internalMk holeIdx f) = f`). `holeIdx` is the **boxed object slot**
of the hole (the LCNF `CtorFieldInfo.object i` index), not the source field
index; the runtime uses it as the path index after applying `f` to a hole
sentinel.

Prefer the `cctx` elaborator. Example (`List.cons` hole at boxed slot `1`):
`internalMk 1 (fun hole => head :: hole)` ≋ `cctx hole => head :: hole`.
-/

/--
Elaborator-facing one-frame constructor. Prefer `cctx`.

`holeIdx` is the boxed object slot of the hole.
-/
@[extern "lean_cctx_mk"]
def internalMk {α : Type u} {β : Type v}
    (holeIdx : USize) (f : β → α) : CCtx α β :=
  ofFun f

/-- Plug `x` into the hole; consumes the context. Logically function application. -/
@[extern "lean_cctx_apply"]
def apply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  c.toFun x

/-- Compose; consumes both. Logically function composition. Normally via `++`. -/
@[extern "lean_cctx_compose"]
def compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ :=
  ofFun (c1.toFun ∘ c2.toFun)

/-- Heterogeneous append: `c1 ++ c2` is `compose`. Apply stays `++.`. -/
instance {α : Type u} {β : Type v} {γ : Type w} :
    HAppend (CCtx α β) (CCtx β γ) (CCtx α γ) where
  hAppend := compose

end CCtx

/-- Apply context: `c ++. x`. Composition uses `++` (`HAppend`). -/
infixr:65 " ++. " => CCtx.apply
