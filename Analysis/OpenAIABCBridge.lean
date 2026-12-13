module

public import Analysis.Round16Audit
public import OAI.NumberTheory.ABC.Main

@[expose] public section

open Filter
open scoped BigOperators
namespace JSP146.AgentB.Analysis

/-- Convert OpenAI's classical strict-bound theorem to the exact Round16 premise. -/
theorem abcConjecture_of_OpenAI : ABCConjecture := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  refine ⟨max K 1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right K 1), ?_⟩
  intro a b c ha hb hs hab
  have hc : 0 < c := by omega
  have hac : Nat.Coprime a c := by
    rw [← hs, Nat.coprime_self_add_right]
    exact hab
  have hbc : Nat.Coprime b c := by
    rw [← hs, Nat.add_comm a b, Nat.coprime_self_add_right]
    exact hab.symm
  have hp : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | contradiction | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  have hbound := hK a b c ha hb hc hp hs
  have hR : 0 ≤ (OAI.NumberTheory.ABC.radical (a*b*c) : ℝ) ^ (1+ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle := hbound.le.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) hR)
  simpa only [OAI.NumberTheory.ABC.radical, natRadical, id_eq] using hle

/-- Unconditional candidate: exactly the Round16 target, with no ABC premise. -/
theorem erdos145_unconditional :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      Tendsto (fun x : ℝ => 1/x * ∑ n ∈
        (Finset.Icc 0 ⌊x⌋₊).preimage (Nat.nth Squarefree)
          (Nat.nth_injective squarefreeSet_infinite).injOn,
          ((Nat.nth Squarefree (n+1) : ℝ) - (Nat.nth Squarefree n : ℝ)) ^ α)
        atTop (nhds β) :=
  erdos145_exact_statement_of_ABC abcConjecture_of_OpenAI

#print axioms abcConjecture_of_OpenAI
#print axioms erdos145_unconditional
#check erdos145_unconditional
end JSP146.AgentB.Analysis
