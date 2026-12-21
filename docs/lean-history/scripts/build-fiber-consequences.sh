#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean}"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for dir in ../../paper-rapid-mixing/lean/.lake/packages/*; do
  if [ -d "$dir/.lake/build/lib/lean" ]; then
    LEAN_PATH="$LEAN_PATH:$PWD/$dir/.lake/build/lib/lean"
  fi
done
export LEAN_PATH
"$LEAN_BIN" --version
"$LEAN_BIN" -o .lake/build/lib/lean/DG/FiberConsequences.olean DG/FiberConsequences.lean
"$LEAN_BIN" -o .lake/build/lib/lean/DG/FiberConsequencesAudit.olean DG/FiberConsequencesAudit.lean
