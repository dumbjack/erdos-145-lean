# Erdős problem 145 — unconditional squarefree-gap moment convergence

**Human-directed project · AI-generated Lean proofs**

Hong Haomiao (洪浩淼, [@dumbjack](https://github.com/dumbjack)) selected the problem, defined the criteria for ranking research problems, and organized the multi-agent workflow. He maintains this repository and provided the computing resources and model budget.

ChatGPT generated the Lean proofs for the squarefree gap moments, building on Granville’s argument and the ABC theorem formalized by OpenAI and its contributors. The maintainer relies on the reported mechanical checks. He has not independently reviewed the mathematical argument and does not claim to understand the full proof.

The mathematical implication from ABC is credited to Andrew Granville, *ABC allows us to count squarefrees* (1998); the ABC proof is credited to OpenAI and contributors. This project claims the downstream formalization and compatibility work, not authorship of ABC.

## Verified result

`Erdos145Registry.moments_converge` in `Solution.lean` matches the statement in `Challenge.lean` and applies `JSP146.AgentB.Analysis.erdos145_unconditional`. For every real α ≥ 0, the normalized moments of consecutive squarefree gaps, with left endpoints at most x, have a finite real limit as x tends to infinity. No ABC premise is retained. The theorem was compiled on Lean 4.36.0 with only `propext`, `Classical.choice`, and `Quot.sound` in its dependency closure. The Challenge deliberately leaves its main statement as a hole; the Solution does not. No independent mathematical endorsement of ABC or external Comparator acceptance is claimed.

## Reproduce

Use Lean 4.36.0 (see `lean-toolchain`), `lake exe cache get`, then `lake build Challenge Solution`. The Mathlib revision is pinned in `lakefile.toml` and `lake-manifest.json`. The vendored `OAI/` directory is precisely the 507-file import closure of the ABC target from [OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). Compatibility modifications are noted in the modified files and `UPSTREAM_PORT_CHANGES.md`. The original license is retained. The registry target uses 62 downstream Analysis modules; the remaining historical audit files are not required and are excluded from this submission snapshot.

Sources: [Erdős #145](https://www.erdosproblems.com/145), [Formal Conjectures #145](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/145.lean), [Granville 1998](https://doi.org/10.1155/S1073792898000592).
