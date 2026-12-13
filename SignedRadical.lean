module
public import RationalRadical
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace JSP000270.Round19
open UniqueFactorizationMonoid

/-- Signed integer tuple associated to a positive power collision. -/
def signedPowers (k a b c d : ℕ) : Fin 4 → ℤ :=
  ![(a : ℤ)^k, (b : ℤ)^k, -((c : ℤ)^k), -((d : ℤ)^k)]

theorem prime_dvd_base_product_of_signedPower (k a b c d p : ℕ) (hp : p.Prime)
    (h : ∃ i, p ∣ (signedPowers k a b c d i).natAbs) : p ∣ a*b*c*d := by
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> simp [signedPowers, Int.natAbs_pow] at hi
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hi) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _) _
  · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _

/-- The actual projective radical of signed kth powers is controlled by the
 radical of the product of their bases, uniformly in the exponent. -/
theorem signedPowers_radical_le (k a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    OAI.NumberTheory.Vojta.Unbounded.radical (fun i => (signedPowers k a b c d i : ℚ)) ≤
      Real.log ((radical (a*b*c*d) : ℕ) : ℝ) := by
  apply rational_radical_le_of_prime_cover
  · positivity
  · exact fun p hp h => prime_dvd_base_product_of_signedPower k a b c d p hp h

/-- Uniform logarithmic radical bound in terms of the largest base. -/
theorem signedPowers_radical_le_log_max (k a b c d H : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haH : a ≤ H) (hbH : b ≤ H) (hcH : c ≤ H) (hdH : d ≤ H) :
    OAI.NumberTheory.Vojta.Unbounded.radical (fun i => (signedPowers k a b c d i : ℚ)) ≤
      4 * Real.log H := by
  refine (signedPowers_radical_le k a b c d ha hb hc hd).trans ?_
  have hp : 0 < a*b*c*d := by positivity
  have hr : 0 < radical (a*b*c*d) := Nat.radical_pos _
  have hle : radical (a*b*c*d) ≤ H^4 := by
    calc
      radical (a*b*c*d) ≤ a*b*c*d := Nat.radical_le_self_iff.mpr (ne_of_gt hp)
      _ ≤ H*H*H*H := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul haH hbH) hcH) hdH
      _ = H^4 := by ring
  have hreal : ((radical (a*b*c*d) : ℕ) : ℝ) ≤ (H : ℝ)^4 := by exact_mod_cast hle
  calc
    Real.log ((radical (a*b*c*d) : ℕ) : ℝ) ≤ Real.log ((H : ℝ)^4) :=
      Real.log_le_log (by exact_mod_cast hr) hreal
    _ = 4 * Real.log H := by rw [Real.log_pow]; norm_num

#print axioms prime_dvd_base_product_of_signedPower
#print axioms signedPowers_radical_le
#print axioms signedPowers_radical_le_log_max
end JSP000270.Round19
