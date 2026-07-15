import Lake
open System Lake DSL

package «CCtx»

input_file lean_cctx.c where
  path := "c" / "lean_cctx.c"
  text := true

target lean_cctx.o pkg : FilePath := do
  let srcJob ← lean_cctx.c.fetch
  let oFile := pkg.buildDir / "c" / "lean_cctx.o"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-fPIC"] "cc" getLeanTrace

/-- Native C library; required for `@[extern]` + `#eval` via `precompileModules`. -/
extern_lib liblean_cctx pkg := do
  let o ← lean_cctx.o.fetch
  let name := nameToStaticLib "lean_cctx"
  buildStaticLib (pkg.staticLibDir / name) #[o]

@[default_target]
lean_lib CCtx where
  -- Build per-module shared libs so the interpreter can resolve `@[extern]`.
  precompileModules := true

@[test_driver]
lean_exe cctxTests where
  root := `Main
