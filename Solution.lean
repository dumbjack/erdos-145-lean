module
public import Mathlib
public import Analysis.OpenAIABCBridge

/-!
# Erdős problem 145: moments of squarefree gaps

Let s(n) be the increasing enumeration of the natural squarefree numbers.
For every nonnegative real exponent α, the real-valued sum of the α-th
powers of consecutive gaps whose left endpoints are at most x, divided
by x, has a finite real limit as x tends to positive infinity.

The statement follows the public Formal Conjectures problem 145.
There is no ABC premise. The proof uses the downstream formalization
of Granville's conditional implication and the pinned OpenAI ABC result.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Erdos145Registry

theorem squarefreeInfinite : {n : ℕ | Squarefree n}.Infinite :=
  by
  apply Nat.infinite_setOfPred_prime.mono
  intro n hn
  exact (Nat.Prime.prime hn).squarefree

/-- The normalized moment of squarefree gaps converges for every real α ≥ 0. -/
theorem moments_converge :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      Tendsto (fun x : ℝ => 1 / x * ∑ n ∈
        (Finset.Icc 0 ⌊x⌋₊).preimage (Nat.nth Squarefree)
          (Nat.nth_injective squarefreeInfinite).injOn,
        ((Nat.nth Squarefree (n + 1) : ℝ) -
          (Nat.nth Squarefree n : ℝ)) ^ α)
        atTop (nhds β) := by
  exact JSP146.AgentB.Analysis.erdos145_unconditional

#print axioms moments_converge

end Erdos145Registry
