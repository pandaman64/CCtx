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

* `CCtx.empty` is the empty context.
* `c ++. x` fills the hole of `c` with `x`.
* `c₁ ++ c₂` places `c₂` in the hole of `c₁`.
* `cctx hole => body` constructs a context from constructor applications.

At runtime, a non-empty constructor context is a Lean external object wrapping
the partially constructed value and the location of its hole (Minamide tuple).
Applying or composing contexts takes constant time when they are used linearly.
Reusing a context requires copying the constructor path to its hole.

## References

First-class constructor contexts are described by Leijen and Lorenzen in
[Tail Recursion Modulo Context: An Equational Approach](https://dl.acm.org/doi/10.1145/3571233)
(POPL 2023) and implemented in [Koka](https://github.com/koka-lang/koka).
This library uses the hybrid approach from the paper: linearly used contexts
are updated in place, while reused contexts have their constructor path copied.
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

The body must contain exactly one hole, and only inductive constructor
applications may enclose it. A body consisting solely of the hole creates the
empty context. In a nonempty context, the hole type must have a boxed runtime
representation.

Unlike `fun`, which evaluates its body lazily when applied, `cctx` eagerly
evaluates the values in the body when the context is built.

At runtime, a non-empty constructor context is a Lean external object wrapping
the partially constructed value and the location of its hole. Filling or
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

/-- Registers the CCtx external class and hole sentinel. -/
@[extern "lean_cctx_initialize"]
private opaque initializeCCtx : IO Unit

initialize initializeCCtx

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
which the hole occurs exactly once. `holeIdx` is the boxed object slot of the
hole on the constructor object, or on the spill object reached by following
the spill link `spillDepth` times. `spillDepth = 0` means the hole lives on
the constructor object itself. Violating this invariant can cause memory
unsafety in compiled code.
-/
@[extern "lean_cctx_mk"]
def internalMk {α : Type u} {β : Type v}
    (holeIdx : UInt8) (spillDepth : UInt8) (f : β → α) : CCtx α β :=
  ofFun f

/--
Unsafe low-level frame for a *trivial impure structure*: one constructor whose
only runtime-relevant field is the hole. Lean erases that wrapper at runtime, so
native code represents the frame as the empty context while the kernel denotation
remains `f`.

Do not call directly. `f` must be `fun hole => Ctor ... hole ...` for such a
structure, with the hole in that unique relevant field.
-/
@[extern "lean_cctx_trivial_mk"]
def internalTrivialMk {α : Type u} {β : Type v} (f : β → α) : CCtx α β :=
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
