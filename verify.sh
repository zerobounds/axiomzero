#!/usr/bin/env bash
set -euo pipefail

# Verify every Lean 4 solution in solutions/ under strict Prove2Me settings:
#   - Lean v4.33.1 + Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
#   - autoImplicit := false, warningAsError := true
#   - Zero sorry / admit / axiom / native_decide
#
# Usage:
#   ./verify.sh [path/to/mathlib-workspace]
# Defaults to the repository directory (run `lake exe cache get` once if building here).

ROOT="$(cd "$(dirname "$0")" && pwd)"
WS="${1:-$ROOT}"

echo "Verifying AxiomZero solutions using Lake workspace: $WS"
count=0
for f in "$ROOT"/solutions/*.lean; do
  [ -e "$f" ] || continue
  base="$(basename "$f")"
  if grep -Eq '\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b' "$f"; then
    echo "FAIL ($base): forbidden token detected"
    exit 1
  fi
  echo -n "  [Lean 4.33.1] $base ... "
  (cd "$WS" && lake env lean -DautoImplicit=false -DwarningAsError=true "$f")
  echo "OK"
  count=$((count + 1))
done
echo "All $count solution(s) verified with 0 errors and 0 warnings."
