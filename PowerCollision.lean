module
public import PowerArithmetic
import Mathlib.Tactic.FinCases
@[expose] public section
namespace JSP000270.Round19
open UniqueFactorizationMonoid
open scoped BigOperators

/-- A nontrivial ordered positive collision has no vanishing coordinate or
 two-term subsum. The output is directly in the tuple form of the height premise. -/
theorem signed_collision_nondegenerate (k a b c d : ℕ) (hk : k ≠ 0)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (heq : a^k+b^k=c^k+d^k) (hne : ¬ (a=c ∧ b=d)) :
    (∀ i, signedPowers k a b c d i ≠ 0) ∧
    (∑ i, signedPowers k a b c d i = 0) ∧
    (∀ i j, i ≠ j → signedPowers k a b c d i + signedPowers k a b c d j ≠ 0) := by
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  have hap : 0 < a^k := Nat.pow_pos ha
  have hbp : 0 < b^k := Nat.pow_pos hb
  have hcp : 0 < c^k := Nat.pow_pos hc
  have hdp : 0 < d^k := Nat.pow_pos hd
  have habp := Nat.pow_lt_pow_left hab hk
  have hcdp := Nat.pow_lt_pow_left hcd hk
  have hac : a^k ≠ c^k := by
    intro h
    have e1 := Nat.pow_left_injective hk h
    have h' : b^k = d^k := by omega
    have e2 := Nat.pow_left_injective hk h'
    exact hne ⟨e1,e2⟩
  have hbd : b^k ≠ d^k := by omega
  have had : a^k ≠ d^k := by omega
  have hbc : b^k ≠ c^k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [signedPowers, ha.ne', hb.ne', hc.ne', hd.ne']
  · simp only [Fin.sum_univ_four]
    simp [signedPowers] <;> simp only [← Int.natCast_pow]
    omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [signedPowers] <;> simp only [← Int.natCast_pow] at * <;> omega

/-- The ordinary radical of the signed power tuple is independent of a positive exponent. -/
theorem signedPowers_product_radical (k a b c d : ℕ) (hk : k ≠ 0) :
    radical (∏ i, (signedPowers k a b c d i).natAbs) = radical (a*b*c*d) := by
  rw [Fin.prod_univ_four]
  change radical (((a:ℤ)^k).natAbs * ((b:ℤ)^k).natAbs * (-((c:ℤ)^k)).natAbs * (-((d:ℤ)^k)).natAbs) = _
  simp only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
  rw [← mul_pow, ← mul_pow, ← mul_pow, radical_pow _ hk]

#print axioms signed_collision_nondegenerate
#print axioms signedPowers_product_radical
end JSP000270.Round19
