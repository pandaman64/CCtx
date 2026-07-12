import Cctx.Basic

/-- `List.cons` constructor tag (nil is a scalar). -/
def CCtx.listConsTag : UInt8 := 1

/-- MVP helper — `ctx (x :: hole)` via `mk2`. -/
@[inline] unsafe def CCtx.consHole (x : α) : Ctx (List α) :=
  CCtx.mk2 CCtx.listConsTag x 1

/--
Top-down list map using constructor contexts.
Exclusive accumulators grow with constant-time hole updates.
-/
unsafe def List.mapTd (xs : List α) (f : α → β)
    (acc : Ctx (List β) := CCtx.empty) : List β :=
  match xs with
  | []      => acc ++. []
  | x :: xs => xs.mapTd f (CCtx.compose acc (CCtx.consHole (f x)))

unsafe def List.reverseTd (xs : List α) (acc : Ctx (List α) := CCtx.empty) : List α :=
  match xs with
  | []      => acc ++. []
  | x :: xs => xs.reverseTd (CCtx.compose acc (CCtx.consHole x))
