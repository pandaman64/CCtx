# Cctx

First-class constructor contexts for Lean 4 (from *Tail Recursion Modulo Context*, Leijen & Lorenzen, POPL'23), implemented as a user library: Lean logical model + C FFI. No Lean runtime modifications.

## Logical model

Like `Array` (logically a `List` wrapper, packed array at runtime), `CCtx α β` is a structure whose field is a function `β → α`. The constructor is private.

| Operation | Logic | Runtime |
|-----------|--------|---------|
| `empty` | `id` | `lean_box(0)` |
| `apply` / `++.` | function application | exclusive: O(1) in-place fill; shared: O(N) path-copy |
| `compose` / `++` | `∘` (`HAppend`) | exclusive: O(1) link; shared: path-copy then link |
| `internalMk holeIdx f` | `⟨f⟩` (`toFun = f`) | evaluate `f(sentinel)`, clone with path index at slot end |
| `toFun` | denotation | `lean_cctx_to_fun` = apply; partial `c.toFun` is a Lean PAP (shared → path-copy) |

`cctx` elaborates to `internalMk`/`compose`/`empty`, passing a denotation `f` that matches each constructor frame. Before emitting `internalMk`, the elaborator consults `Lean.Compiler.LCNF.getCtorLayout` so unboxed/scalar holes fail with ctor name, field index, and IR field info; boxed holes pass their **object slot** as `holeIdx`. The kernel uses the Lean bodies; compiled code uses C, which applies `f` to build the real constructor layout (including unboxed scalar siblings).

Trust boundary: `f` must match the intended constructor frame (unchecked). Wrong `f` makes proofs diverge from runtime, same class of bug as a wrong `Array` extern. Prefer `cctx`.

## Runtime semantics

| Situation | Behavior |
|-----------|----------|
| `res` exclusive (`lean_is_exclusive`) | Fill the hole **in place** (constant time) |
| `res` shared / persistent / MT | **Path-copy** the spine using per-node path indices, then fill the hole on the copy |

This matches Koka's hybrid cctx, with Lean RC thresholds (`RC==1` exclusive; `RC==0` is persistent and must be copied). Path indices live in the last byte of each path node's size-class allocation (Lean heap ctors do not store requested scalar size in the header). Unique apply/compose never walk a flat path array.

**Layout costs (representation, not semantic bugs):** Lean has no spare header field like Koka's `_field_idx`, so path nodes are often one size class larger than a normal Lean constructor of the same shape, and `apply` leaves that layout on the result spine. Adopt sizes from the source slot then `+1`, so when the Lean object already had alignment pad we may bump an extra size class. Path bytes on result spines also affect `sharecommon` (ctors compare the whole slot). Non-empty context *handles* are Lean external objects and are terminal under `shareCommon` / `shareCommon'`.

## API

```lean
import Cctx

-- Constructor `ofFun` is private; build with empty / compose / cctx.
-- Prefer `cctx` over `internalMk`.
-- `toFun` is for logic; use `apply` / `++.` and `compose` / `++` in programs.
CCtx α β
Ctx α                          -- abbrev for CCtx α α

-- Intuitive facade (term elaborator): hole appears exactly once;
-- path to the hole must be constructor applications; hole must be boxed.
cctx xs => x :: y :: xs
cctx t  => .bin (.bin t t') t''

CCtx.empty : CCtx α α
CCtx.internalMk holeIdx f     -- elaborator-facing; prefer `cctx`
CCtx.apply / (++.)            -- plug value into hole; consumes context
CCtx.compose / (++)           -- concatenate contexts (`HAppend`); consumes both
CCtx.toFun                    -- denotation / lemmas; programs should use apply

-- Equational API (Cctx.Lemmas): toFun_empty, toFun_internalMk, toFun_compose,
-- apply_def, apply_empty, apply_compose, compose_eq, ext / toFun_inj
```

`holeIdx` is the **boxed object slot** of the hole (LCNF `CtorFieldInfo.object i`),
not necessarily the source field index when unboxed siblings are present.
Example: `List.cons` has a boxed hole at slot `1`, so
`internalMk 1 (fun hole => head :: hole)`.

```lean
def mapTd (xs : List α) (f : α → β) : List β :=
  let rec go : List α → Ctx (List β) → List β
    | [], acc => acc ++. []
    | x :: xs, acc =>
      go xs (acc ++ (cctx ys => f x :: ys))
  go xs CCtx.empty
```

## Ownership

- `apply` / `compose` / fully-applied `toFun` **consume** their context arguments.
- `c.toFun` (unsaturated) is a Lean PAP over the handle; each application uses
  `apply` (shared captures path-copy). Prefer `apply` / `++.` and `compose` / `++`
  in programs; use `toFun` for the logical denotation.
- Hole slots hold an internal C sentinel (never constructed as a Lean term); overwriting them does not `dec` the old value.
- `holePtr` is a weak address; it is only valid while `res` is alive.
- Unboxed/scalar holes are unsupported (rejected by the elaborator via LCNF layout; also rejected by the C runtime).

## Preconditions / UB

Unchecked preconditions of `internalMk`:

- denotation `f` builds the intended constructor frame when applied to the hole
- `holeIdx` is the boxed object slot where that hole lives

Spine invariant: path nodes are owned only through the context handle. The
public Lean API does not expose them.

## Runtime representation

Non-empty contexts are a Lean **external object** wrapping a C payload:

- `res`: path node cloned from Lean's real constructor
- `hole`: weak address into that spine (valid only while `res` is alive)

Empty contexts are `lean_box(0)`. Each path node stores the next boxed field
index in the last byte of its size-class allocation. Shared copies follow those
indices.

The external class and persistent hole sentinel are registered by a Lean
`initialize` in `Cctx.Basic` (module initializer), before any `cctx` / `apply`
entry point runs.

`shareCommon` / `shareCommon'` treat external handles as terminals, so nested
contexts keep a consistent `(res, hole)` pair. Path-node constructors that become
ordinary Lean values after `apply` may still be share-commoned like any other
ctor. `CompactedRegion.save` refuses graphs that contain external objects.

Closed / persistent contexts take the shared path-copy branch when `res` is
not exclusive (`lean_is_exclusive` is false for persistent and MT objects).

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
