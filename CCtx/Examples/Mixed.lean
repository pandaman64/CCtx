module

import CCtx
import CCtx.Examples.Helpers

/-! Mixed scalar / boxed layouts and nested spines. -/

namespace CCtx.Examples.Mixed
open CCtx.Examples.Helpers

/-!
Constructors with mixed unboxed scalars and a boxed hole.
Source field indices and boxed slot indices intentionally diverge for `mid`.
-/
inductive Mixed where
  | mid : UInt8 → List Nat → UInt32 → Mixed
  | before : Float → USize → List Nat → Mixed
  | after : List Nat → UInt16 → UInt64 → Mixed
  | wide : UInt8 → Float32 → List Nat → UInt16 → UInt32 → UInt64 → USize → Mixed
  deriving BEq, Repr

def f32_2_25 : Float32 := Float32.ofBits 0x40100000

instance : ToString Mixed where
  toString t := toString (repr t)

/-- Nested spine across differently laid-out constructors. -/
inductive Nest where
  | tip : List Nat → Nest
  | wrap : UInt8 → Nest → UInt32 → Nest
  deriving BEq, Repr

instance : ToString Nest where
  toString t := toString (repr t)

/-!
Trivial impure structures: one constructor with a single runtime-relevant field.
Lean erases the constructor wrapper at runtime, so frames must be identity.
-/
structure Box where
  val : List Nat
  deriving BEq, Repr

instance : ToString Box where
  toString t := toString (repr t)

/-- Erased (prop) sibling before a boxed hole; source index ≠ object slot. -/
inductive ErasedSibling where
  | mk : True → List Nat → ErasedSibling
  deriving BEq, Repr

instance : ToString ErasedSibling where
  toString t := toString (repr t)

/-- Shared compose across mixed layouts. -/
def shareComposeNest : Nest :=
  testShareCompose
    (cctx n => Nest.wrap 1 n 2)
    (cctx xs => Nest.tip xs) ++. [3, 4]

public def runTests : IO Unit := do
  -- Scalar siblings; hole is boxed `List Nat` (source index ≠ boxed slot for `mid`).
  assertEq "mixed mid"
    ((cctx xs => Mixed.mid 7 xs 99) ++. [1, 2])
    (Mixed.mid 7 [1, 2] 99)
  assertEq "mixed before"
    ((cctx xs => Mixed.before 1.5 (USize.ofNat 42) xs) ++. [3])
    (Mixed.before 1.5 (USize.ofNat 42) [3])
  assertEq "mixed after"
    ((cctx xs => Mixed.after xs 5 1000) ++. [8, 9])
    (Mixed.after [8, 9] 5 1000)
  assertEq "mixed wide"
    ((cctx xs => Mixed.wide 1 f32_2_25 xs 3 4 5 (USize.ofNat 6)) ++. [7])
    (Mixed.wide 1 f32_2_25 [7] 3 4 5 (USize.ofNat 6))

  assertEq "share mixed mid"
    (testShareApply (cctx xs => Mixed.mid 7 xs 99) [1, 2])
    (Mixed.mid 7 [1, 2] 99)
  assertEq "share mixed wide"
    (testShareApply
      (cctx xs => Mixed.wide 1 f32_2_25 xs 3 4 5 (USize.ofNat 6)) [7])
    (Mixed.wide 1 f32_2_25 [7] 3 4 5 (USize.ofNat 6))

  assertEq "nest mixed layouts"
    ((cctx xs => Nest.wrap 9 (.tip xs) 11) ++. [1, 2])
    (Nest.wrap 9 (.tip [1, 2]) 11)
  assertEq "nest compose across layouts"
    (((cctx n => Nest.wrap 1 n 2) ++ (cctx xs => Nest.tip xs)) ++. [3, 4])
    (Nest.wrap 1 (.tip [3, 4]) 2)
  assertEq "share nest"
    (testShareApply (cctx xs => Nest.wrap 9 (.tip xs) 11) [1, 2])
    (Nest.wrap 9 (.tip [1, 2]) 11)
  assertEq "share compose nest" shareComposeNest
    (Nest.wrap 1 (.tip [3, 4]) 2)

  -- Trivial structure frames (runtime identity).
  assertEq "trivial box"
    ((cctx xs => Box.mk xs) ++. [1, 2])
    (Box.mk [1, 2])
  assertEq "trivial box under cons"
    ((cctx xs => Box.mk xs :: []) ++. [1, 2])
    [Box.mk [1, 2]]
  assertEq "trivial box over cons"
    ((cctx xs => Box.mk (1 :: xs)) ++. [2, 3])
    (Box.mk [1, 2, 3])
  assertEq "share trivial box"
    (testShareApply (cctx xs => Box.mk xs) [4, 5])
    (Box.mk [4, 5])

  -- Erased sibling: source field 1 is object slot 0.
  assertEq "erased sibling then boxed hole"
    ((cctx xs => ErasedSibling.mk True.intro xs) ++. [1, 2])
    (ErasedSibling.mk True.intro [1, 2])

end CCtx.Examples.Mixed

/--
-/
#guard_msgs in
#eval CCtx.Examples.Mixed.runTests
