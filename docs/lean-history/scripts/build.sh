#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean}"
packages=../../paper-rapid-mixing/lean/.lake/packages
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for dir in "$packages"/*; do
  if [ -d "$dir/.lake/build/lib/lean" ]; then
    LEAN_PATH="$LEAN_PATH:$PWD/$dir/.lake/build/lib/lean"
  fi
done
export LEAN_PATH
mkdir -p .lake/build/lib/lean/DG
"$LEAN_BIN" --version
"$LEAN_BIN" -o .lake/build/lib/lean/DG/Core.olean DG/Core.lean
"$LEAN_BIN" -o .lake/build/lib/lean/DG/Spec.olean DG/Spec.lean
"$LEAN_BIN" -o .lake/build/lib/lean/DG/Audit.olean DG/Audit.lean
"$LEAN_BIN" -o .lake/build/lib/lean/DG.olean DG.lean
