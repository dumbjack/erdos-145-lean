module
public import RationalRadical
@[expose] public section
noncomputable section
namespace JSP000270.Round19
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped BigOperators

/-- The requested finite tuple inequality, stated directly for the genuine OAI radical. -/
theorem rational_radical_le_product {ι : Type} [Fintype ι] (z : ι → ℤ)
    (hz : ∀ i, z i ≠ 0) :
    OAI.NumberTheory.Vojta.Unbounded.radical (fun i => (z i : ℚ)) ≤
      Real.log ((radical (∏ i, (z i).natAbs) : ℕ) : ℝ) := by
  classical
  apply rational_radical_le_of_prime_cover
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => by simpa using hz i)
  · rintro p hp ⟨i, hi⟩
    exact hi.trans (Finset.dvd_prod_of_mem (fun i => (z i).natAbs) (Finset.mem_univ i))

/-- A common nonzero factor leaves the actual OAI projective radical unchanged.
This proof works over every number field, without a choice of coordinates. -/
theorem radical_common_mul {ι E : Type} [Field E] [NumberField E]
    (z : ι → E) (c : E) (hc : c ≠ 0) :
    OAI.NumberTheory.Vojta.Unbounded.radical (fun i => c * z i) =
      OAI.NumberTheory.Vojta.Unbounded.radical z := by
  classical
  unfold OAI.NumberTheory.Vojta.Unbounded.radical
  apply finsum_congr
  intro v
  have hcv : v.valuation E c ≠ 0 := by
    intro hz
    have hm := (v.valuation E).map_mul c c⁻¹
    rw [mul_inv_cancel₀ hc, map_one, hz, zero_mul] at hm
    exact one_ne_zero hm
  have heq : (∀ i j, v.valuation E (c * z i) = v.valuation E (c * z j)) ↔
      (∀ i j, v.valuation E (z i) = v.valuation E (z j)) := by
    simp only [map_mul]
    constructor
    · intro h i j
      exact mul_left_cancel₀ hcv (h i j)
    · intro h i j
      rw [h i j]
  rw [heq]

#print axioms rational_radical_le_product
#print axioms radical_common_mul
end JSP000270.Round19
