# JSP-000270 — Erdős problem 324: polynomial Sidon sequences

Original project contribution by GitHub user **dumbjack**, developed with AI assistance. This contribution uses, and does not claim authorship of, upstream OpenAI mathematical results and Mathlib.

## Statement

Entry point: [FinalUnconditional.lean](FinalUnconditional.lean), theorem `JSP000270.Round20.erdos324`.

```lean
∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
  (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ))
```

This agrees with the main question of [Erdős 324](https://www.erdosproblems.com/324) and [Formal Conjectures, Erdos324.erdos_324](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/324.lean). It does not claim the separate quintic variant.

## Proof outline

The upstream uniform linear-forms theorem gives initial four-term estimates outside a polynomial locus and the three-term bound needed for curve sufficiency. For every nondegenerate irreducible component of the initial exceptional polynomial, the function-field coordinate argument forces at least three marked places. With D the degree of the initial equation, slope D+3 suffices on all such components, including genus zero. Combining these estimates with the estimate off the exceptional locus yields a uniform four-term height bound on nondegenerate points. Rational chart and radical comparisons transfer this bound to primitive integer collisions. A primitive collision of positive k-th powers has logarithmic height at least k log H, where H is the maximum base and H≥2, and logarithmic radical at most 4 log H. For sufficiently large k, these contradict the uniform estimate. Common-divisor descent handles arbitrary positive collisions, and shifting the argument by one gives (X+1)^k on nonnegative integers.

## Evidence and limitations

The Round 20 source build (2026-12-13 UTC) exited 0 on Lean 4.34.1. The final theorem, target adapter and upstream uniform linear-forms theorem report only `propext`, `Classical.choice`, and `Quot.sound`. See [final log](evidence/final-unconditional.build.log), [axiom audit](evidence/axioms.log), [environment evidence](evidence/Environment.evidence.txt), and [round report](evidence/round20-report.md). These are historical local build logs, not a clean CI receipt for this public commit. The complete original source environment was not independently restored; cached Mathlib was used; additional exact-module replay timed out. Clean pinned build and independent replay remain outstanding. No assertion of prize priority, acceptance, or independent verification is made.

## Reproduction (proposed procedure, not yet executed)

Install elan and Lean `leanprover/lean4:v4.34.1`. Clone [openai/math](https://github.com/openai/math) at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. Its lean/lake-manifest.json pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The public upstream manifest is copied here for comparison. Follow upstream dependency setup, then run `bash build.sh /absolute/path/to/openai-math/lean`. This proposed script builds the imported upstream modules and compiles all 19 local sources in dependency order; it has not yet been executed. The final source includes the axiom audit.

License: Apache-2.0 for the project contribution; upstream dependencies retain their original licenses and attribution.
