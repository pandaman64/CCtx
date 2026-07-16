module

public meta import CCtx.Basic
public meta import Lean
public meta import Lean.Compiler.LCNF.ToImpureType

/-!
Term elaborator for constructor-context syntax `cctx hole => body`.

The hole binder must appear exactly once in `body`. The path from the root of
`body` to the hole must be inductive constructor applications; sibling fields
may be arbitrary terms (including unboxed scalars). The hole itself must have a
boxed runtime representation.

Before emitting `CCtx.internalMk`, the elaborator consults
`Lean.Compiler.LCNF.getCtorLayout` so unboxed/scalar holes fail with the
constructor name, source field index, and IR field info. Boxed holes pass their
**object slot** (`CtorFieldInfo.object i`) as `holeIdx`, which may differ from
the source field index when unboxed siblings are present. Each frame also
receives a denotation `f` that matches that constructor application; the
unchecked trust boundary of `internalMk` is that runtime and kernel agree on
`f`. Prefer `cctx` over calling `internalMk` by hand.

Elaborates to `CCtx.empty`, `CCtx.internalMk`, and `CCtx.compose`.
-/

open Lean Meta Elab Term
open Lean.Compiler.LCNF

meta section

private partial def countFVar (fvarId : FVarId) (e : Expr) : Nat :=
  match e with
  | .fvar f => if f == fvarId then 1 else 0
  | .app f a => countFVar fvarId f + countFVar fvarId a
  | .lam _ d b _ => countFVar fvarId d + countFVar fvarId b
  | .forallE _ d b _ => countFVar fvarId d + countFVar fvarId b
  | .letE _ t v b _ => countFVar fvarId t + countFVar fvarId v + countFVar fvarId b
  | .mdata _ e => countFVar fvarId e
  | .proj _ _ e => countFVar fvarId e
  | _ => 0

private def matchCCtxType? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnf ty
  let .const ``CCtx _ := ty.getAppFn | return none
  let args := ty.getAppArgs
  if args.size == 2 then
    return some (args[0]!, args[1]!)
  else
    return none

private def getCCtxTypes (expectedType? : Option Expr) : TermElabM (Expr × Expr) := do
  if let some expected := expectedType? then
    let expected ← whnf (← instantiateMVars expected)
    if let some pair ← matchCCtxType? expected then
      return pair
  let α ← mkFreshTypeMVar
  let β ← mkFreshTypeMVar
  let cctx := mkApp2 (← mkConstWithFreshMVarLevels ``CCtx) α β
  if let some expected := expectedType? then
    unless (← isDefEq expected cctx) do
      throwError "expected type{indentExpr expected}\nis not a constructor context `CCtx _ _`"
  return (α, β)

/--
`getCtorLayout` fills the LCNF cache when missing (same algorithm as after
`compileDecls` on this toolchain).
-/
private def ensureCtorLayout (ctorName : Name) : CoreM CtorLayout :=
  getCtorLayout ctorName

private def formatFieldInfo : CtorFieldInfo → MessageData
  | .object i ty => m!"boxed object slot {i} : {ty}"
  | .usize i => m!"usize slot {i}"
  | .scalar sz off ty => m!"scalar size={sz} offset={off} : {ty}"
  | .erased => m!"erased"
  | .void => m!"void"

/--
Require the hole source field to be a boxed object slot; return that slot index
(`CtorFieldInfo.object i`) as a `UInt8` path index.
-/
private def objectHoleSlot (ctorName : Name) (holeIdx : Nat) (info : CtorFieldInfo)
    (holeFieldTy : Expr) : MetaM UInt8 := do
  match info with
  | .object i _ =>
    unless i < UInt8.size do
      throwError "context hole at field {holeIdx} of `{ctorName}` has boxed object slot {i},\
        which exceeds the maximum path index {UInt8.size - 1}"
    return i.toUInt8
  | _ =>
    throwError "context hole at field {holeIdx} of `{ctorName}` is not a boxed object field\
      {indentD (formatFieldInfo info)}\n\
      Lean type:{indentExpr holeFieldTy}\n\
      only boxed holes are supported"

/-- Frame denotation: `fun holeVal => Ctor(... holeVal ...)` at source `holeIdx`. -/
private def mkFrameDenotation (e : Expr) (ctor : ConstructorVal) (holeIdx : Nat)
    (holeFieldTy : Expr) : MetaM Expr := do
  withLocalDeclD `hole holeFieldTy fun holeVal => do
    let args := e.getAppArgs
    let args := args.set! (ctor.numParams + holeIdx) holeVal
    let body := mkAppN e.getAppFn args
    mkLambdaFVars #[holeVal] body

/--
Peel a constructor spine from `e` down to `hole`, emitting `empty` /
`internalMk` / `compose`. Sibling fields must not contain `hole`.
-/
private partial def buildCtxFromExpr (hole : Expr) (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e == hole then
    let ty ← inferType hole
    mkAppOptM ``CCtx.empty #[some ty]
  else if let some (ctor, args) ← constructorApp? e then
    let fields := args.extract ctor.numParams args.size
    let mut holeIdx : Option Nat := none
    for i in [:fields.size] do
      let f := fields[i]!
      if f.containsFVar hole.fvarId! then
        if holeIdx.isSome then
          throwError "hole occurs in more than one field of constructor `{ctor.name}`"
        holeIdx := some i
    let some idx := holeIdx
      | throwError "hole does not occur under constructor `{ctor.name}`"
    let holeField := fields[idx]!
    let resultTy ← inferType e
    let holeFieldTy ← inferType holeField
    let layout ← ensureCtorLayout ctor.name
    let objSlot ← objectHoleSlot ctor.name idx layout.fieldInfo[idx]! holeFieldTy
    let inner ← buildCtxFromExpr hole holeField
    let f ← mkFrameDenotation e ctor idx holeFieldTy
    let holeIdxE := toExpr objSlot
    let frame ← mkAppOptM ``CCtx.internalMk
      #[some resultTy, some holeFieldTy, some holeIdxE, some f]
    if (← whnf inner).isAppOf ``CCtx.empty then
      return frame
    else
      mkAppM ``CCtx.compose #[frame, inner]
  else
    throwError "path to hole must be constructor applications, got{indentExpr e}"

syntax (name := CCtx.cctxTerm) "cctx " ident " => " term : term

@[term_elab CCtx.cctxTerm]
public def elabCCtxTerm : TermElab := fun stx expectedType? => do
  -- stx is: cctx <ident> => <term>
  --
  -- Dot constructors (`.bin`) postpone until the expected type is known
  -- (`tryPostponeIfNoneOrMVar`). If we elaborate the body while `α` is still
  -- a metavariable (e.g. under `assertEq` before the expected argument assigns
  -- the shared type), the body becomes a synthetic mvar that does not yet
  -- contain the hole fvar, and the "exactly once" check spuriously fails.
  -- Wait until the context result type is available before elaborating.
  tryPostponeIfNoneOrMVar expectedType?
  let h := stx[1]
  let body := stx[3]
  unless h.isIdent do throwUnsupportedSyntax
  let (α, β) ← getCCtxTypes expectedType?
  tryPostponeIfMVar (← instantiateMVars α)
  let α ← instantiateMVars α
  let β ← instantiateMVars β
  withLocalDeclD h.getId β fun hole => do
    let e ← elabTermEnsuringType body α
    -- Resume any postponed subterms (e.g. nested `.bin`) while `hole` is in scope.
    synthesizeSyntheticMVars (postpone := .yes)
    let e ← instantiateMVars e
    let n := countFVar hole.fvarId! e
    unless n == 1 do
      throwErrorAt body
        "context hole `{h.getId}` must appear exactly once (appeared {n} time(s))"
    let result ← buildCtxFromExpr hole e
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars result
