module
public import RationalValuation
public import OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
@[expose] public section
noncomputable section
namespace JSP000270.Round19
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped BigOperators

/-- Bound the actual upstream projective radical on an integer tuple by
 the logarithm of the radical of any nonzero integer covering its primes.
 No gcd or primitivity assumption is required for this upper bound. -/
theorem rational_radical_le_of_prime_cover {ι : Type} (z : ι → ℤ) (n : ℕ)
    (hn : n ≠ 0)
    (hcover : ∀ (p : ℕ), p.Prime → (∃ i, p ∣ (z i).natAbs) → p ∣ n) :
    OAI.NumberTheory.Vojta.Unbounded.radical (fun i => (z i : ℚ)) ≤
      Real.log ((radical n : ℕ) : ℝ) := by
  classical
  let V := HeightOneSpectrum (𝓞 ℚ)
  let N : V → ℕ := fun v => Ideal.absNorm v.asIdeal
  let s := n.primeFactors
  have hs : (N ⁻¹' (↑s : Set ℕ)).Finite :=
    s.finite_toSet.preimage (fun _ _ _ _ h => rational_place_norm_injective h)
  let t := hs.toFinset
  have ht (v : V) : v ∈ t ↔ N v ∈ s := by simp [t]
  let f : V → ℝ := fun v =>
    if ∀ i j, v.valuation ℚ (z i : ℚ) = v.valuation ℚ (z j : ℚ) then 0
    else Real.log (N v)
  have hsup : Function.support f ⊆ (↑t : Set V) := by
    intro v hv
    change v ∈ t
    rw [ht]
    obtain ⟨p, hp, _, hpN⟩ := rational_place_prime v
    by_contra hnot
    have hnd (i : ι) : ¬ N v ∣ (z i).natAbs := by
      intro hdiv
      apply hnot
      have hNP : (N v).Prime := by change (Ideal.absNorm v.asIdeal).Prime; rw [hpN]; exact hp
      exact Nat.mem_primeFactors.mpr ⟨hNP, hcover (N v) hNP ⟨i, hdiv⟩, hn⟩
    have hval (i : ι) : v.valuation ℚ (z i : ℚ) = 1 :=
      (rational_valuation_intCast_eq_one_iff v (z i)).mpr (hnd i)
    have heq (i j : ι) : v.valuation ℚ (z i : ℚ) = v.valuation ℚ (z j : ℚ) :=
      (hval i).trans (hval j).symm
    exact hv (if_pos heq)
  have hrad : OAI.NumberTheory.Vojta.Unbounded.radical (fun i => (z i : ℚ)) = ∑ᶠ v, f v := by
    unfold OAI.NumberTheory.Vojta.Unbounded.radical
    apply finsum_congr
    intro v
    simp only [f, N, Module.finrank_self, Nat.cast_one, div_one]
  rw [hrad, finsum_eq_sum_of_support_subset f hsup]
  have hnonneg (v : V) : 0 ≤ Real.log (N v) := by
    obtain ⟨p, hp, _, hpN⟩ := rational_place_prime v
    apply Real.log_nonneg
    change (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
    rw [hpN]
    exact_mod_cast hp.one_le
  have hsub : t.image N ⊆ s := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (ht v).mp hv
  calc
    ∑ v ∈ t, f v ≤ ∑ v ∈ t, Real.log (N v) := by
      apply Finset.sum_le_sum
      intro v _
      unfold f
      split
      · exact hnonneg v
      · exact le_rfl
    _ = ∑ p ∈ t.image N, Real.log p := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => rational_place_norm_injective h)
    _ ≤ ∑ p ∈ s, Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
    _ = Real.log ((radical n : ℕ) : ℝ) := by
      rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

#print axioms rational_radical_le_of_prime_cover
end JSP000270.Round19
