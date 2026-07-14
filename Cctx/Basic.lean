module

/-!
# First-class constructor contexts

A constructor context represents a value with one distinguished hole. Filling
the hole produces the complete value.

Constructor contexts are useful for writing tail-recursive functions that
incrementally build constructor applications. For example,

```lean
cctx xs => 1 :: 2 :: xs
```

represents the list prefix `[1, 2]` with a hole for its tail.

Logically, `CCtx α β` denotes a function `β → α`. The main operations follow
this model:

* `CCtx.empty` is the identity context.
* `c ++. x` fills the hole of `c` with `x`.
* `c₁ ++ c₂` places `c₂` in the hole of `c₁`.
* `cctx hole => body` constructs a context from constructor applications.

At runtime, a constructor context is represented by a Minamide tuple: the
partially constructed value together with the location of its hole. Applying
or composing contexts takes constant time when they are used linearly. Reusing
a context requires copying the constructor path to its hole.

Import `Cctx` for the complete API, including the `cctx` syntax and the
equational lemmas in `Cctx.Lemmas`.
-/

public section

/--
A first-class constructor context with result type `α` and hole type `β`.

A value of type `CCtx α β` represents a value of type `α` with one hole of
type `β`. Logically, it denotes a function `β → α`.

Use `c ++. x` to fill the hole and `c₁ ++ c₂` to compose contexts. Constructor
contexts are normally created using `cctx`:

```lean
cctx xs => 1 :: 2 :: xs
```

The hole must occur exactly once. Every expression on the nonempty path from
the body to the hole must be an inductive constructor application. The hole
type must also have a boxed runtime representation.

At runtime, a constructor context is represented by a Minamide tuple: the
partially constructed value together with the location of its hole. Filling or
composing contexts takes constant time when they are used linearly. If a
context is reused, the constructor path to the hole is copied.
-/
structure CCtx (α : Type u) (β : Type v) where
  private ofFun ::
  /-- Logical denotation of a constructor context as a function. -/
  private den : β → α

/--
A homogeneous constructor context, whose result and hole have the same type.
-/
abbrev Ctx (α : Type u) := CCtx α α

namespace CCtx

/--
Returns the logical denotation of a constructor context as a function.

Use `toFun` for specifications and equational reasoning. In executable code,
prefer `apply` / `++.` and `compose` / `++`, which make the intended linear use
of the context explicit.
-/
@[extern "lean_cctx_to_fun"]
def toFun {α : Type u} {β : Type v} (c : CCtx α β) : β → α :=
  c.den

/--
The empty constructor context (`cctx hole => hole`).

It denotes the identity function: filling it with `x` returns `x`. It is also
the identity element for context composition.
-/
@[extern "lean_cctx_empty"]
def empty {α : Type u} : CCtx α α := ofFun id

/--
Unsafe low-level frame constructor used by the `cctx` elaborator.

Do not call directly. `f` must construct exactly one constructor frame in
which the hole occurs exactly once, at the boxed object slot `holeIdx`.
Violating this invariant can cause memory unsafety in compiled code.
-/
@[extern "lean_cctx_mk"]
def internalMk {α : Type u} {β : Type v}
    (holeIdx : USize) (f : β → α) : CCtx α β :=
  ofFun f

/--
Fills the hole of `c` with `x`, producing a value of the context's result type.

Usually written `c ++. x`.

```lean
(cctx xs => 1 :: 2 :: xs) ++. [3, 4] = [1, 2, 3, 4]
```
-/
@[extern "lean_cctx_apply"]
def apply {α : Type u} {β : Type v} (c : CCtx α β) (x : β) : α :=
  c.toFun x

/--
Composes two constructor contexts by placing `c₂` in the hole of `c₁`.

Usually written `c₁ ++ c₂`. Logically, its denotation is
`c₁.toFun ∘ c₂.toFun`.

```lean
((cctx xs => 1 :: xs) ++ (cctx xs => 2 :: xs)) ++. [3] = [1, 2, 3]
```
-/
@[extern "lean_cctx_compose"]
def compose {α : Type u} {β : Type v} {γ : Type w}
    (c1 : CCtx α β) (c2 : CCtx β γ) : CCtx α γ :=
  ofFun (c1.toFun ∘ c2.toFun)

/-- Implements `c₁ ++ c₂` as `CCtx.compose c₁ c₂`. -/
instance {α : Type u} {β : Type v} {γ : Type w} :
    HAppend (CCtx α β) (CCtx β γ) (CCtx α γ) where
  hAppend := compose

end CCtx

/-- `c ++. x` fills the hole of constructor context `c` with `x`. -/
infixr:65 " ++. " => CCtx.apply
