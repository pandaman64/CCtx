# CCtx

First-class constructor contexts for [Lean 4](https://lean-lang.org/),
implemented as a user library (Lean logical model + C FFI; no Lean runtime
modifications). The design follows Leijen and Lorenzen's *Tail Recursion Modulo
Context* (POPL 2023) and the hybrid approach used in [Koka](https://github.com/koka-lang/koka).

## Installation

This repository pins Lean in [`lean-toolchain`](lean-toolchain)
(`leanprover/lean4:v4.31.0`). Add CCtx to your `lakefile.toml`:

```toml
[[require]]
name = "CCtx"
git = "https://github.com/pandaman64/CCtx"
rev = "main"
```

Then run `lake update` and import:

```lean
import CCtx
```

## Quick example

Constructor contexts let you write tail-recursive builders that accumulate
constructor applications instead of growing the call stack.

```lean
def mapCtx (xs : List α) (f : α → β) : List β :=
  let rec go : List α → Ctx (List β) → List β
    | [], acc =>
      -- `++.` fills the hole in O(1)
      acc ++. []
    | x :: xs, acc =>
      -- `++` composes contexts in O(1)
      go xs (acc ++ (cctx ys => f x :: ys))
  go xs CCtx.empty
```

## What is a constructor context?

A constructor context represents a value with one distinguished hole. Filling
the hole produces the complete value. For example,

```lean
cctx xs => 1 :: 2 :: xs
```

represents the list prefix `[1, 2]` with a hole for its tail.

Logically, `CCtx α β` denotes a function `β → α`. The main operations follow
this model:

* `CCtx.empty` is the identity context
* `c ++. x` fills the hole of `c` with `x`
* `c₁ ++ c₂` places `c₂` in the hole of `c₁`
* `cctx hole => body` constructs a context from constructor applications

## Performance model

At runtime, a non-empty constructor context is a **Minamide tuple**: a partially
constructed value together with the location of its hole.

Contexts use a hybrid strategy:

* When used **linearly**, applying or composing a context is constant-time via
  an in-place update of the hole.
* When a context is **reused**, the constructor path from the root to the hole
  is copied, then the copy is updated.

For best performance, thread contexts linearly, as with `Array`.

## Limitations

* The hole in a `cctx` body must appear exactly once.
* Every expression on a nonempty path from the body to the hole must be an
  inductive constructor application.
* The hole type must have a boxed runtime representation (unboxed / scalar
  holes are unsupported).
* Prefer the `cctx` elaborator; do not call low-level frame constructors by
  hand.

## References

* Daan Leijen and Anton Lorenzen.
  [Tail Recursion Modulo Context: An Equational Approach](https://dl.acm.org/doi/10.1145/3571233).
  POPL 2023.

## License

Dual licensed under the [Apache License, Version 2.0](LICENSE-APACHE)
or the [MIT license](LICENSE-MIT), at your option. See [LICENSE](LICENSE).
