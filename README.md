# Cctx

First-class constructor contexts for Lean 4 (from *Tail Recursion Modulo Context*, Leijen & Lorenzen, POPL'23), implemented as a user library: Lean logical model + C FFI. No Lean runtime modifications.

## Logical model

Like `Array` (logically a `List` wrapper, packed array at runtime), `CCtx α β` is a structure whose field is a function `β → α`. The constructor is private.

| Operation | Logic | Runtime |
|-----------|--------|---------|
| `empty` | `id` | `lean_box(0)` |
| `apply` / `++.` | function application | exclusive: O(1) in-place fill; shared: O(N) path-copy |
| `compose` | `∘` | exclusive: O(1) link; shared: path-copy then link |
| `mkN … f` | `⟨f⟩` (`toFun = f`) | evaluate `f(sentinel)`, clone with path index |

`cctx` elaborates to `mkN`/`compose`/`empty`, passing a denotation `f` that matches each constructor frame. Before emitting `mkN`, the elaborator consults `Lean.Compiler.LCNF.getCtorLayout` so unboxed/scalar holes fail with ctor name, field index, and IR field info. The kernel uses the Lean bodies; compiled code uses C, which applies `f` to build the real constructor layout (including unboxed scalar siblings).

Trust boundary: `f` must match the intended constructor frame (unchecked). Wrong `f` makes proofs diverge from runtime, same class of bug as a wrong `Array` extern.

## Runtime semantics

| Situation | Behavior |
|-----------|----------|
| `res` exclusive (`lean_is_exclusive`) | Fill the hole **in place** (constant time) |
| `res` shared / persistent / MT | **Path-copy** the spine using per-node path indices, then fill the hole on the copy |

This matches Koka's hybrid cctx, with Lean RC thresholds (`RC==1` exclusive; `RC==0` is persistent and must be copied). Path indices live in the last byte of each path-node allocation (past any real scalars / padding), so unique apply/compose never walk a flat path array.

## API

```lean
import Cctx

structure CCtx (α : Type u) (β : Type v) where
  private mk ::
  toFun : β → α

abbrev Ctx (α : Type u) := CCtx α α

-- Intuitive facade (term elaborator): hole appears exactly once;
-- path to the hole must be constructor applications; hole must be boxed.
cctx xs => x :: y :: xs
cctx t  => .bin (.bin t t') t''

CCtx.empty : CCtx α α
CCtx.mk2 tag x0 holeIdx f   -- denotation `f`; runtime applies `f`
-- … mk1 through mk8
CCtx.apply / (++.)            -- plug value into hole; consumes context
CCtx.compose                  -- concatenate contexts; consumes both
```

Non-hole arguments to `mkN` are the remaining fields in **ascending index order**
(still passed for calling-convention compatibility; the runtime applies `f` instead).
Example: `List.cons` is tag `1` with hole at tail index `1`, so
`mk2 1 head 1 (fun hole => head :: hole)`.

```lean
def mapTd (xs : List α) (f : α → β) : List β :=
  let rec go : List α → Ctx (List β) → List β
    | [], acc => acc ++. []
    | x :: xs, acc =>
      go xs (CCtx.compose acc (cctx ys => f x :: ys))
  go xs CCtx.empty
```

## Ownership

- `apply` / `compose` **consume** their context arguments.
- Hole slots hold an internal C sentinel (never constructed as a Lean term); overwriting them does not `dec` the old value.
- `holePtr` is a weak address; it is only valid while `res` is alive.
- Prefer `apply` / `++.` in executable code; raw `.toFun` on a runtime handle is not meaningful.
- Unboxed/scalar holes are unsupported (rejected by the elaborator via LCNF layout; also rejected by the C runtime).

## Preconditions / UB

Unchecked preconditions of `mkN`:

- denotation `f` builds the intended constructor frame when applied to the hole
- the hole is a boxed field of that constructor
- non-hole arguments (if any) match the ctor's field layout for the Lean kernel body

## Runtime representation

Non-empty contexts are a small Lean ctor owned by C:

- `objs[0] = res` (path node cloned from Lean's real constructor)
- scalar: weak hole address

Empty contexts are `lean_box(0)`. Each path node stores the next boxed field
index in the last byte of its allocation. Shared copies follow those indices.

Closed terms that use `apply`/`compose` are fine: Lean marks them persistent via
`lean_obj_once`, and the runtime path-copies when `res` is not exclusive.

## Build & test

```bash
lake build
lake exe cctxTests
```

### `#eval` / editor

`@[extern]` needs native code loaded by the interpreter. This package sets
`precompileModules := true` and declares the C code as an `extern_lib`, so after
`lake build` (and a Lean server restart if needed) `#eval` / `#eval!` work in the IDE.

`supportInterpreter := true` on a `lean_exe` is a different switch (exposing symbols
to an exe that embeds the Lean frontend); it does **not** fix `#eval` of your FFI.

## Future work

- Optional compose-handle reuse
- Optional dual representation so arbitrary Lean denotations are safe at runtime
- Scalar/unboxed holes
