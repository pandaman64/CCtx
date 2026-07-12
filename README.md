# Cctx

First-class constructor contexts for Lean 4 (from *Tail Recursion Modulo Context*, Leijen & Lorenzen, POPL'23), implemented as a user library: Lean logical model + C FFI. No Lean runtime modifications.

## Logical model

Like `Array` (logically a `List` wrapper, packed array at runtime), `CCtx α β` is a structure whose field is a function `β → α`. The constructor is private.

| Operation | Logic | Runtime |
|-----------|--------|---------|
| `empty` | `id` | `lean_box(0)` |
| `apply` / `++.` | function application | in-place fill or path-copy |
| `compose` | `∘` | concatenate Minamide handles |
| `mkN … f` | `⟨f⟩` (`toFun = f`) | discard `f`, allocate ctor handle |

`cctx` elaborates to `mkN`/`compose`/`empty`, passing a denotation `f` that matches each constructor frame. The kernel uses the Lean bodies; compiled code uses C (which ignores `f`).

Trust boundary: `f` must match `tag`/fields (unchecked). Wrong `f` makes proofs diverge from runtime, same class of bug as a wrong `Array` extern.

## Runtime semantics

| Situation | Behavior |
|-----------|----------|
| `res` exclusive (`lean_is_exclusive`) | Fill the hole **in place** (constant time) |
| `res` shared / persistent / MT | **Path-copy** the spine, then fill the hole on the copy |

This matches Koka's hybrid cctx, with Lean RC thresholds (`RC==1` exclusive; `RC==0` is persistent and must be copied).

## API

```lean
import Cctx

structure CCtx (α : Type u) (β : Type v) where
  private mk ::
  toFun : β → α

abbrev Ctx (α : Type u) := CCtx α α

-- Intuitive facade (term elaborator): hole appears exactly once;
-- path to the hole must be constructor applications.
cctx xs => x :: y :: xs
cctx t  => .bin (.bin t t') t''

CCtx.empty : CCtx α α
CCtx.mk2 tag x0 holeIdx f   -- denotation `f`; runtime discards `f`
-- … mk1 through mk8
CCtx.apply / (++.)            -- plug value into hole; consumes context
CCtx.compose                  -- concatenate contexts; consumes both
```

Non-hole arguments to `mkN` are the remaining fields in **ascending index order**.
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

## Preconditions / UB

Unchecked preconditions of `mkN`:

- `tag` is a valid constructor tag for an `N`-field object ctor
- `holeIdx < N`
- non-hole arguments match the ctor's field layout
- denotation `f` matches that constructor frame (caller / `cctx` elaborator)

## Runtime representation

Non-empty contexts are a small Lean ctor owned by C:

- `objs[0] = res` (ctor allocated by `mkN`)
- scalar: hole address + path length + `uint8_t path[64]`

Empty contexts are `lean_box(0)`. Shared copies walk the path on the **handle**.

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
