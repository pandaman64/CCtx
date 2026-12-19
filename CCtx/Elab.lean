module

public meta import CCtx.Basic
public meta import Lean
public meta import Lean.Compiler.LCNF.ToImpureType
public meta import Lean.Compiler.LCNF.Util

/-!
Term elaborator for constructor-context syntax `cctx hole => body`.

Turns a constructor spine with one hole into composed one-frame contexts.
Elaborates to `CCtx.empty`, `CCtx.internalMk`, `CCtx.internalTrivialMk`, and
`CCtx.compose`. Prefer `cctx` over calling the low-level frame constructors by
hand: the elaborator is responsible for the checks that make those APIs safe.
-/

open Lean Meta Elab Term
open Lean.Compiler.LCNF

meta section

/-- Count free occurrences of `fvarId` (used for the exactly-once hole check). -/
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

private def formatFieldInfo : CtorFieldInfo → MessageData
  | .object i ty => m!"boxed object slot {i} : {ty}"
  | .usize i => m!"usize slot {i}"
  | .scalar sz off ty => m!"scalar size={sz} offset={off} : {ty}"
  | .erased => m!"erased"
  | .void => m!"void"
  | .spilled depth i ty => m!"spilled object slot depth={depth} index={i} : {ty}"

/--
Using `getCtorLayout`, require the hole field to be a boxed object slot and
return `(slot, spillDepth)`. `spillDepth = 0` means the slot is on the
constructor object (`CtorFieldInfo.object i`); otherwise the hole lives at
`slot` of the spill object reached by following the spill link `spillDepth`
times. The slot may differ from the source field index when unboxed siblings
precede the hole. Unboxed / scalar / erased / void holes are rejected with IR
field info.
-/
private def objectHoleSlot (ctorName : Name) (holeIdx : Nat) (info : CtorFieldInfo)
    (holeFieldTy : Expr) : MetaM (UInt8 × UInt8) := do
  match info with
  | .object i _ =>
    unless i < UInt8.size do
      throwError "context hole at field {holeIdx} of `{ctorName}` has boxed object slot {i},\
        which exceeds the maximum path index {UInt8.size - 1}"
    return (i.toUInt8, 0)
  | .spilled depth i _ =>
    unless depth > 0 && depth < UInt8.size do
      throwError "context hole at field {holeIdx} of `{ctorName}` has spill depth {depth},\
        which exceeds the maximum spill depth {UInt8.size - 1}"
    unless i < UInt8.size do
      throwError "context hole at field {holeIdx} of `{ctorName}` has spilled object slot {i},\
        which exceeds the maximum path index {UInt8.size - 1}"
    return (i.toUInt8, depth.toUInt8)
  | _ =>
    throwError "context hole at field {holeIdx} of `{ctorName}` is not a boxed object field\
      {indentD (formatFieldInfo info)}\n\
      Lean type:{indentExpr holeFieldTy}\n\
      only boxed holes are supported"

/--
Frame denotation `fun holeVal => Ctor ... holeVal ...` at source `holeIdx`.
The unchecked trust boundary of `internalMk` / `internalTrivialMk` is that
runtime and kernel agree on this `f`; the elaborator builds it from the same
constructor application as the frame.
-/
private def mkFrameDenotation (e : Expr) (ctor : ConstructorVal) (holeIdx : Nat)
    (holeFieldTy : Expr) : MetaM Expr := do
  withLocalDeclD `hole holeFieldTy fun holeVal => do
    let args := e.getAppArgs
    let args := args.set! (ctor.numParams + holeIdx) holeVal
    let body := mkAppN e.getAppFn args
    mkLambdaFVars #[holeVal] body

/-- Emit `frame`, or `compose frame inner` when `inner` is nonempty. -/
private def mkFrameOrCompose (frame inner : Expr) : MetaM Expr := do
  -- Do not `whnf`: that unfolds `@[extern] empty` to `ofFun id`, hiding `CCtx.empty`.
  let inner ← instantiateMVars inner
  if inner.isAppOf ``CCtx.empty then
    return frame
  else
    mkAppM ``CCtx.compose #[frame, inner]

/--
Peel a constructor spine from `e` down to `hole`, emitting `empty` /
`internalMk` / `internalTrivialMk` / `compose`.

Checks along the path:
* every node is an inductive constructor application (siblings may be arbitrary,
  including unboxed scalars);
* the inductive is not a runtime-builtin type (`Nat`, `String`, `Array`, …),
  which lacks the ordinary constructor object layout `internalMk` updates;
* the hole lies in exactly one field;
* that field is either the unique relevant field of a trivial impure structure
  (`internalTrivialMk`) or a boxed object slot, including a slot stored in a
  spill object (`internalMk` / `objectHoleSlot`).
-/
private partial def buildCtxFromExpr (hole : Expr) (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e == hole then
    let ty ← inferType hole
    mkAppOptM ``CCtx.empty #[some ty]
  else if let some (ctor, args) ← constructorApp? e then
    if isRuntimeBuiltinType ctor.induct then
      throwError "constructor `{ctor.name}` belongs to `{ctor.induct}`, which has builtin runtime support and is not a valid constructor-context frame"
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
    let f ← mkFrameDenotation e ctor idx holeFieldTy
    let inner ← buildCtxFromExpr hole holeField
    if let some info ← hasTrivialImpureStructure? ctor.induct then
      if idx == info.fieldIdx then
        -- Runtime erases the wrapper; keep Lean denotation `f` via identity frame.
        let frame ← mkAppOptM ``CCtx.internalTrivialMk
          #[some resultTy, some holeFieldTy, some f]
        return (← mkFrameOrCompose frame inner)
      -- else: hole is an erased/void sibling; fall through to layout rejection
    let layout ← getCtorLayout ctor.name
    unless idx < layout.fieldInfo.size do
      throwError "internal error: field {idx} of `{ctor.name}` is out of range for LCNF layout\
        (size {layout.fieldInfo.size})"
    let (objSlot, spillDepth) ← objectHoleSlot ctor.name idx layout.fieldInfo[idx]! holeFieldTy
    let holeIdxE := toExpr objSlot
    let spillDepthE := toExpr spillDepth
    let frame ← mkAppOptM ``CCtx.internalMk
      #[some resultTy, some holeFieldTy, some holeIdxE, some spillDepthE, some f]
    mkFrameOrCompose frame inner
  else
    throwError "path to hole must be constructor applications, got{indentExpr e}"

syntax (name := CCtx.cctxTerm) "cctx " ident " => " term : term

@[term_elab CCtx.cctxTerm]
public def elabCCtxTerm : TermElab := fun stx expectedType? => do
  -- Wait for the result type so postponed body syntax (e.g. `.bin`) is
  -- elaborated before checking occurrences of the hole.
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
    -- Fully resolve postponed subterms (e.g. nested `.bin`, `by ...`) while
    -- `hole` is in scope. Soft postponement would leave tactic metavariables
    -- unsolved and let the hole-occurrence check miss later substitutions.
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    -- The hole binder must appear exactly once in the elaborated body.
    let n := countFVar hole.fvarId! e
    unless n == 1 do
      throwErrorAt body
        "context hole `{h.getId}` must appear exactly once (appeared {n} time(s))"
    let result ← buildCtxFromExpr hole e
    instantiateMVars result
