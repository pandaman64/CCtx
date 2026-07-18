import Lake
open System Lake DSL

package «CCtx»

input_file lean_cctx.c where
  path := "c" / "lean_cctx.c"
  text := true

target lean_cctx.o pkg : FilePath := do
  let srcJob ← lean_cctx.c.fetch
  let stats :=
    match (← IO.getEnv "CCTX_STATS").getD "0" with
    | "1" | "true" | "yes" => "-DLEAN_CCTX_PATH_STATS=1"
    | _ => "-DLEAN_CCTX_PATH_STATS=0"
  let oFile := pkg.buildDir / "c" / "lean_cctx.o"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  -- `-O2` for realistic timing; `-g` / frame pointers for local profiling of
  -- the deque path implementation. `CCTX_STATS=1` enables path counters.
  let moreArgs := #[
    "-fPIC", "-O2", "-g", "-fno-omit-frame-pointer",
    stats
  ]
  buildO oFile srcJob weakArgs moreArgs "cc" getLeanTrace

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
