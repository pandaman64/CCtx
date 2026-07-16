module

import CCtx.Examples.List
import CCtx.Examples.Tree
import CCtx.Examples.Mixed
import CCtx.Examples.DList
import CCtx.Examples.Share
import CCtx.Examples.Elab

public def main : IO Unit := do
  CCtx.Examples.List.runTests
  CCtx.Examples.Tree.runTests
  CCtx.Examples.Mixed.runTests
  CCtx.Examples.DList.runTests
  CCtx.Examples.Share.runTests
  CCtx.Examples.Elab.runTests
  IO.println "all tests passed"
