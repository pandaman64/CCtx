#!/usr/bin/env bash
# Generate .clangd with Lean toolchain include path for clangd IntelliSense.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

if ! command -v lean >/dev/null 2>&1; then
  echo "error: lean not found on PATH (install elan / select toolchain)" >&2
  exit 1
fi

lean_include="$(lean --print-prefix)/include"
if [[ ! -f "$lean_include/lean/lean.h" ]]; then
  echo "error: lean.h not found under $lean_include" >&2
  exit 1
fi

cat >"$root/.clangd" <<EOF
CompileFlags:
  Add:
    - -I
    - $lean_include
    - -I
    - c
    - -std=c17
EOF

echo "wrote $root/.clangd (Lean include: $lean_include)"
