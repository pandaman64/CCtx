module

public import CCtx
import CCtx.Examples.Helpers

/-! Tests for path concatenation shapes and sharing (handle-owned deque path). -/

set_option compiler.extract_closed false

namespace CCtx.Examples.PathShapes

open CCtx.Examples.Helpers

public def singleton (x : Nat) : Ctx (List Nat) :=
  cctx xs => x :: xs

def leftCtxAux : List Nat → Ctx (List Nat) → Ctx (List Nat)
  | [], acc => acc
  | i :: rest, acc => leftCtxAux rest (acc ++ singleton i)

public def leftCtx (n : Nat) : Ctx (List Nat) :=
  leftCtxAux (List.range n) CCtx.empty

def rightCtxAux (start : Nat) : List Nat → Ctx (List Nat)
  | [] => CCtx.empty
  | i :: rest => singleton (start + i) ++ rightCtxAux start rest

public def rightCtx (start n : Nat) : Ctx (List Nat) :=
  rightCtxAux start (List.range n)

def mergePairs : List (Ctx (List Nat)) → List (Ctx (List Nat))
  | a :: b :: rest => (a ++ b) :: mergePairs rest
  | rest => rest

def balanceRounds : Nat → List (Ctx (List Nat)) → Ctx (List Nat)
  | 0, contexts => contexts.head?.getD CCtx.empty
  | fuel + 1, contexts =>
    match contexts with
    | [] => CCtx.empty
    | [context] => context
    | _ => balanceRounds fuel (mergePairs contexts)

public def balancedCtx (start n : Nat) : Ctx (List Nat) :=
  let leaves := (List.range n).map (fun i => singleton (start + i))
  balanceRounds n leaves

def expected (start n : Nat) : List Nat :=
  (List.range n).map (· + start)

def checkCtx (label : String) (context : Ctx (List Nat))
    (want : List Nat) : IO Unit := do
  assertEq s!"{label}-exclusive" (context ++. []) want
  assertEq s!"{label}-shared" (testShareApply context []) want

public def runTests : IO Unit := do
  for n in [1, 6, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 129] do
    checkCtx s!"left-{n}" (leftCtx n) (expected 0 n)
    checkCtx s!"right-{n}" (rightCtx 0 n) (expected 0 n)
    checkCtx s!"balanced-{n}" (balancedCtx 0 n) (expected 0 n)

  let left := balancedCtx 0 65
  let right := balancedCtx 65 64
  assertEq "shared-balanced-compose"
    (testShareCompose left right ++. [])
    (expected 0 129)

  let task ← IO.asTask (pure (testShareApply (balancedCtx 10 129) []))
  assertEq "task-shared-balanced" (← IO.ofExcept task.get) (expected 10 129)

end CCtx.Examples.PathShapes
