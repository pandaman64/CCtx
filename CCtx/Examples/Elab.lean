module

import CCtx

/-!
Elaborator failure diagnostics (`#guard_msgs`).

Scalar/usize/float holes use an extra boxed sibling so the inductive is *not* a
trivial structure (those are accepted via `internalTrivialMk`).
-/

private inductive ScalarHole where
  | mk : UInt8 → Nat → ScalarHole

private inductive USizeHole where
  | mk : USize → Nat → USizeHole

private inductive FloatHole where
  | mk : Float → Nat → FloatHole

private inductive BinHole where
  | mk : Nat → Nat → BinHole

private inductive ErasedHole where
  | mk : Type → ErasedHole

/-- Opaque so `if` / `match` do not reduce away before the path check. -/
private opaque elabFailBool : Bool
private opaque elabFailOpt : Option Nat
private opaque elabFailMap : List Nat → List Nat

/--
error: context hole at field 0 of `_private.CCtx.Examples.Elab.0.ScalarHole.mk` is not a boxed object field
  scalar size=1 offset=0 : UInt8
Lean type:
  UInt8
only boxed holes are supported
-/
#guard_msgs in
example : CCtx ScalarHole UInt8 := cctx x => ScalarHole.mk x 0

/--
error: context hole at field 0 of `_private.CCtx.Examples.Elab.0.USizeHole.mk` is not a boxed object field
  usize slot 1
Lean type:
  USize
only boxed holes are supported
-/
#guard_msgs in
example : CCtx USizeHole USize := cctx x => USizeHole.mk x 0

/--
error: context hole at field 0 of `_private.CCtx.Examples.Elab.0.FloatHole.mk` is not a boxed object field
  scalar size=8 offset=0 : Float
Lean type:
  Float
only boxed holes are supported
-/
#guard_msgs in
example : CCtx FloatHole Float := cctx x => FloatHole.mk x 0

/--
error: context hole at field 0 of `_private.CCtx.Examples.Elab.0.ErasedHole.mk` is not a boxed object field
  erased
Lean type:
  Type
only boxed holes are supported
-/
#guard_msgs in
example : CCtx ErasedHole Type := cctx α => ErasedHole.mk α

/--
error: context hole `xs` must appear exactly once (appeared 0 time(s))
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => [1, 2]

/--
error: context hole `t` must appear exactly once (appeared 2 time(s))
-/
#guard_msgs in
example : CCtx BinHole Nat := cctx t => BinHole.mk t t

/--
error: context hole `t` must appear exactly once (appeared 2 time(s))
-/
#guard_msgs in
example : CCtx BinHole Nat := cctx t => BinHole.mk t (by exact t)

/--
error: hole occurs in more than one field of constructor `_private.CCtx.Examples.Elab.0.BinHole.mk`
-/
#guard_msgs in
example : CCtx BinHole Nat := cctx t => (fun x => BinHole.mk x x) t

/--
error: constructor `Nat.succ` belongs to `Nat`, which has builtin runtime support and is not a valid constructor-context frame
-/
#guard_msgs in
example : CCtx Nat Nat := cctx n => Nat.succ n

/--
error: constructor `Int.ofNat` belongs to `Int`, which has builtin runtime support and is not a valid constructor-context frame
-/
#guard_msgs in
example : CCtx Int Nat := cctx n => Int.ofNat n

/--
error: path to hole must be constructor applications, got
  xs.append [1]
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => List.append xs [1]

/--
error: path to hole must be constructor applications, got
  elabFailMap xs
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => elabFailMap xs

/--
error: path to hole must be constructor applications, got
  elabFailMap (1 :: xs)
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => elabFailMap (1 :: xs)

-- Hole under a constructor field that is itself a non-constructor application.
/--
error: path to hole must be constructor applications, got
  elabFailMap xs
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => 1 :: elabFailMap xs

-- `if` desugars to `Bool.rec` (not a constructor spine).
/--
error: path to hole must be constructor applications, got
  Bool.rec (motive := fun x => x.Reflects (elabFailBool = true) → List Nat) (fun x => []) (fun x => 1 :: xs)
    (decide (elabFailBool = true)) ⋯
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => if elabFailBool then 1 :: xs else []

/--
error: path to hole must be constructor applications, got
  match elabFailBool with
  | true => 1 :: xs
  | false => []
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => match elabFailBool with
    | true => 1 :: xs
    | false => []

/--
error: path to hole must be constructor applications, got
  match elabFailOpt with
  | some val => 1 :: xs
  | none => []
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => match elabFailOpt with
    | some val => 1 :: xs
    | none => []

-- Hole used as the `match` scrutinee (not under a constructor path).
/--
error: path to hole must be constructor applications, got
  match xs with
  | [] => [0]
  | head :: ys => ys
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) :=
  cctx xs => match xs with
    | [] => [0]
    | head :: ys => ys

-- Hole enclosed in a lambda (body is not a constructor application).
/--
error: path to hole must be constructor applications, got
  fun ys => xs
-/
#guard_msgs in
example : CCtx (List Nat → List Nat) (List Nat) := cctx xs => (fun ys => xs)

-- Outer hole captured inside another `cctx`.
/--
error: path to hole must be constructor applications, got
  CCtx.internalMk 1 0 fun hole => xs :: hole
-/
#guard_msgs in
example : CCtx (CCtx (List (List Nat)) (List (List Nat))) (List Nat) :=
  cctx xs => (cctx ys => xs :: ys)

/--
error: hole does not occur under constructor `List.nil`
-/
#guard_msgs in
example : CCtx (List Nat) (List Nat) := cctx xs => (fun _ => ([] : List Nat)) xs

/--
error: expected type
  Nat
is not a constructor context `CCtx _ _`
-/
#guard_msgs in
example : Nat := cctx xs => xs

namespace CCtx.Examples.Elab

/-- Elaborator `#guard_msgs` checks above already ran at compile time. -/
public def runTests : IO Unit := pure ()

end CCtx.Examples.Elab

/--
-/
#guard_msgs in
#eval CCtx.Examples.Elab.runTests
