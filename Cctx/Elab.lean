module

public meta import Cctx.Basic
public meta import Lean
public meta import Lean.Compiler.LCNF.ToImpureType

/-!
Term elaborator for constructor-context syntax `cctx hole => body`.

The hole binder must appear exactly once in `body`. The path from the root of
`body` to the hole must be inductive constructor applications; sibling fields
may be arbitrary terms (including unboxed scalars). The hole itself must have a
boxed runtime representation (checked via `Lean.Compiler.LCNF.getCtorLayout`).
Elaborates to `CCtx.empty`, `CCtx.mkN`, and `CCtx.compose`.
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

/-- Require the hole source field to be a boxed object slot. -/
private def ensureObjectHole (ctorName : Name) (holeIdx : Nat) (info : CtorFieldInfo)
    (holeFieldTy : Expr) : MetaM Unit := do
  match info with
  | .object .. => pure ()
  | _ =>
    throwError "context hole at field {holeIdx} of `{ctorName}` is not a boxed object field\
      {indentD (formatFieldInfo info)}\n\
      Lean type:{indentExpr holeFieldTy}\n\
      only boxed holes are supported"

private def mkMkN (cidx : Nat) (nonHoles : Array Expr) (holeIdx : Nat)
    (resultTy : Expr) (holeFieldTy : Expr) (f : Expr) : MetaM Expr := do
  let n := nonHoles.size + 1
  if n == 0 || n > 8 then
    throwError "constructor contexts support 1–8 fields, got {n}"
  let tag := toExpr (UInt8.ofNat cidx)
  let holeIdxE := toExpr (USize.ofNat holeIdx)
  let tys ← nonHoles.mapM inferType
  match n with
  | 1 =>
    mkAppOptM ``CCtx.mk1 #[some resultTy, some holeFieldTy, some tag, some holeIdxE, some f]
  | 2 =>
    mkAppOptM ``CCtx.mk2
      #[some tys[0]!, some resultTy, some holeFieldTy, some tag, some nonHoles[0]!, some holeIdxE,
        some f]
  | 3 =>
    mkAppOptM ``CCtx.mk3
      #[some tys[0]!, some tys[1]!, some resultTy, some holeFieldTy,
        some tag, some nonHoles[0]!, some nonHoles[1]!, some holeIdxE, some f]
  | 4 =>
    mkAppOptM ``CCtx.mk4
      #[some tys[0]!, some tys[1]!, some tys[2]!, some resultTy, some holeFieldTy,
        some tag, some nonHoles[0]!, some nonHoles[1]!, some nonHoles[2]!, some holeIdxE, some f]
  | 5 =>
    mkAppOptM ``CCtx.mk5
      #[some tys[0]!, some tys[1]!, some tys[2]!, some tys[3]!, some resultTy, some holeFieldTy,
        some tag, some nonHoles[0]!, some nonHoles[1]!, some nonHoles[2]!, some nonHoles[3]!,
        some holeIdxE, some f]
  | 6 =>
    mkAppOptM ``CCtx.mk6
      #[some tys[0]!, some tys[1]!, some tys[2]!, some tys[3]!, some tys[4]!,
        some resultTy, some holeFieldTy,
        some tag, some nonHoles[0]!, some nonHoles[1]!, some nonHoles[2]!, some nonHoles[3]!,
        some nonHoles[4]!, some holeIdxE, some f]
  | 7 =>
    mkAppOptM ``CCtx.mk7
      #[some tys[0]!, some tys[1]!, some tys[2]!, some tys[3]!, some tys[4]!, some tys[5]!,
        some resultTy, some holeFieldTy,
        some tag, some nonHoles[0]!, some nonHoles[1]!, some nonHoles[2]!, some nonHoles[3]!,
        some nonHoles[4]!, some nonHoles[5]!, some holeIdxE, some f]
  | 8 =>
    mkAppOptM ``CCtx.mk8
      #[some tys[0]!, some tys[1]!, some tys[2]!, some tys[3]!, some tys[4]!, some tys[5]!,
        some tys[6]!, some resultTy, some holeFieldTy,
        some tag, some nonHoles[0]!, some nonHoles[1]!, some nonHoles[2]!, some nonHoles[3]!,
        some nonHoles[4]!, some nonHoles[5]!, some nonHoles[6]!, some holeIdxE, some f]
  | _ => unreachable!

/-- Frame denotation: `fun holeVal => Ctor(... holeVal ...)` at `holeIdx`. -/
private def mkFrameDenotation (e : Expr) (ctor : ConstructorVal) (holeIdx : Nat)
    (holeFieldTy : Expr) : MetaM Expr := do
  withLocalDeclD `hole holeFieldTy fun holeVal => do
    let args := e.getAppArgs
    let args := args.set! (ctor.numParams + holeIdx) holeVal
    let body := mkAppN e.getAppFn args
    mkLambdaFVars #[holeVal] body

/--
Peel a constructor spine from `e` down to `hole`, emitting `empty` / `mkN` /
`compose`. Sibling fields must not contain `hole`.
-/
private partial def buildCtxFromExpr (hole : Expr) (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e == hole then
    let ty ← inferType hole
    mkAppOptM ``CCtx.empty #[some ty]
  else if let some (ctor, args) ← constructorApp? e then
    let fields := args.extract ctor.numParams args.size
    let mut holeIdx : Option Nat := none
    let mut nonHoles : Array Expr := #[]
    for i in [:fields.size] do
      let f := fields[i]!
      if f.containsFVar hole.fvarId! then
        if holeIdx.isSome then
          throwError "hole occurs in more than one field of constructor `{ctor.name}`"
        holeIdx := some i
      else
        nonHoles := nonHoles.push f
    let some idx := holeIdx
      | throwError "hole does not occur under constructor `{ctor.name}`"
    let holeField := fields[idx]!
    let resultTy ← inferType e
    let holeFieldTy ← inferType holeField
    let layout ← ensureCtorLayout ctor.name
    ensureObjectHole ctor.name idx layout.fieldInfo[idx]! holeFieldTy
    let inner ← buildCtxFromExpr hole holeField
    let f ← mkFrameDenotation e ctor idx holeFieldTy
    let frame ← mkMkN ctor.cidx nonHoles idx resultTy holeFieldTy f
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
