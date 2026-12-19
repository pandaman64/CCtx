module

import CCtx.Examples.List
import CCtx.Examples.Tree
import CCtx.Examples.Mixed
import CCtx.Examples.DList
import CCtx.Examples.Share
import CCtx.Examples.Elab
import CCtx.Examples.PathShapes
import CCtx.Examples.Spill

public def main : IO Unit := do
  CCtx.Examples.List.runTests
  CCtx.Examples.Tree.runTests
  CCtx.Examples.Mixed.runTests
  CCtx.Examples.DList.runTests
  CCtx.Examples.Share.runTests
  CCtx.Examples.Elab.runTests
  CCtx.Examples.PathShapes.runTests
  CCtx.Examples.Spill.runTests
  IO.println "all tests passed"
