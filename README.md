# JSP-000146 / Erdős Problem 145 — Lean 4 formalization

**Human-directed project · AI-generated Lean proofs**

Hong Haomiao (洪浩淼, [@dumbjack](https://github.com/dumbjack)) selected the problem, defined the criteria for ranking research problems, and organized the multi-agent workflow. He maintains this repository and provided the computing resources and model budget.

ChatGPT generated the Lean proofs for the squarefree gap moments, building on Granville’s argument and the ABC theorem formalized by OpenAI and its contributors. The maintainer relies on the reported mechanical checks. He has not independently reviewed the mathematical argument and does not claim to understand the full proof.

Round 17 migrates the earlier conditional development and links it to the actual OpenAI ABC theorem. Mathematical background: Andrew Granville, *ABC Allows Us to Count Squarefrees* (1998). The upstream ABC proof belongs to OpenAI and its contributors; it is not claimed as our own. No independent mathematical audit of that upstream result is claimed.

## Target and verification

The final theorem is `JSP146.AgentB.Analysis.erdos145_unconditional` in [Analysis/OpenAIABCBridge.lean](Analysis/OpenAIABCBridge.lean). It asserts convergence of normalized moments of gaps between consecutive squarefree integers for every real exponent α ≥ 0. See [Erdős #145](https://www.erdosproblems.com/145) and [Formal Conjectures #145](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/145.lean). It uses `Nat.nth Squarefree` and the same finite-set cutoff convention as the benchmark. The final theorem has no ABC premise.

On 2026-12-13, the target dependency closure compiled in Colab: 4804 jobs, exit code 0. The target axiom audit lists only propext, Classical.choice, Quot.sound. See [final-audit-excerpt.log](final-audit-excerpt.log). Prize verification and independent review remain pending. Historical modules outside the target closure are included but not all were rebuilt.

## Reproduction

Run `bash reproduce.sh /absolute/path/to/fresh-workspace` with Git, elan, network access and sufficient RAM/disk. The script checks out the pinned OpenAI repository, overlays the Analysis modules, extends its Lake configuration, restores Mathlib cache and builds the target.

- OpenAI upstream: [0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1)
- Lean 4.34.1: [lean-toolchain](lean-toolchain)
- Mathlib: d13f23b723b8a846827a245b89c10fc7d3f11612
- Full upstream dependency lock: [lake-manifest.json](lake-manifest.json)
- Target check: `lake env lean Analysis/OpenAIABCBridge.lean` in the resulting upstream lean directory.
- Source reconstruction checksums: [SHA256SUMS.txt](SHA256SUMS.txt), [COLAB_CHANGED_SHA256.txt](COLAB_CHANGED_SHA256.txt).

This is the dedicated public proof repository. The earlier public evidence commit remains at https://github.com/dumbjack/awards/commit/cf7fce423fd47ea4e044e82cbd3fbd21b0371d96 . Original project code is offered under Apache-2.0; all upstream material retains its existing licenses. The original Round 16 proof and the Round 17 verification records are retained separately.
