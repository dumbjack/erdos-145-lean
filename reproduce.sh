#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=${1:?fresh workspace path required}
mkdir -p "$root"
root=$(cd "$root" && pwd)
elan toolchain install leanprover/lean4:v4.34.1
git clone --filter=blob:none https://github.com/openai/math.git "$root/openai-math"
git -C "$root/openai-math" checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
cd "$root/openai-math/lean"
cp -a "$src/Analysis" Analysis
cat >> lakefile.lean <<'LAKE'

lean_lib Analysis where
  globs := #[`Analysis.+]
  leanOptions := #[⟨`autoImplicit, true⟩]
LAKE
lake exe cache get
lake build +Analysis.OpenAIABCBridge 2>&1 | tee "$root/final-build.log"
