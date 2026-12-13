module

public import Analysis.Erdos145Final

@[expose] public section

open Filter
open scoped BigOperators
namespace JSP146.AgentB.Analysis

-- Independent check matching the public Formal Conjectures #145 expression,
-- with the positive-coprime real-epsilon ABC statement as the sole hypothesis.
theorem erdos145_exact_statement_of_ABC (hABC : ABCConjecture) :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      Tendsto (fun x : ℝ => 1/x * ∑ n ∈
        (Finset.Icc 0 ⌊x⌋₊).preimage (Nat.nth Squarefree)
          (Nat.nth_injective squarefreeSet_infinite).injOn,
          ((Nat.nth Squarefree (n+1) : ℝ) - (Nat.nth Squarefree n : ℝ)) ^ α)
        atTop (nhds β) := by
  simpa only [erdos145Indices, nthCutoff] using erdos145_of_ABC hABC

#print ABCConjecture
#print natRadical
#print StandardABC
#print axioms consecutiveRawBelyiCertificate_all
#print axioms pointwiseGapPowerBound_of_ABC
#print axioms squarefree_real_moment_of_ABC
#print axioms standardABC_of_ABCConjecture
#print axioms coreRadical_eq_natRadical
#print axioms squarefree_density_tendsto
#print axioms nth_squarefree_eq_sequence
#print axioms cutoffMomentNat_tendsto
#print axioms erdos145_of_ABC
#print axioms erdos145_exact_statement_of_ABC
#check erdos145_exact_statement_of_ABC
end JSP146.AgentB.Analysis
