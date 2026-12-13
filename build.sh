#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
UPSTREAM="$(cd "${1:?usage: bash build.sh /path/to/openai-math/lean}" && pwd)"
test "$(git -C "$UPSTREAM" rev-parse HEAD)" = 0a7d702ba75db81ba09de7600adeefcd637588c1
cmp "$ROOT/upstream-lake-manifest.json" "$UPSTREAM/lake-manifest.json"
cd "$UPSTREAM"
lean --version
mapfile -t modules < <(awk '/^(public |private )?import OAI\./ {print $NF}' "$ROOT"/*.lean | sort -u)
for m in "${modules[@]}"; do lake build "+$m"; done
export PROOF_ROOT="$ROOT"
lake env bash -c '
set -euo pipefail
work="$(mktemp -d)"
cp "$PROOF_ROOT"/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
for m in RationalPrime RationalValuation RationalRadical SignedRadical RadicalInvariance RationalChartBridge PowerArithmetic PowerCollision Scaling19 PositiveClosure19 FinalConditional SurfaceGlue CurveNondegenerate TwoPlaceDivisorExport CurveMarks InitialSuffClosure FormsClosure TargetAudit FinalUnconditional; do
  lean -j 1 -o "$m.olean" "$m.lean"
done
'
