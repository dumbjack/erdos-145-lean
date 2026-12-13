module
public import SignedRadical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
namespace JSP000270.Round19
open scoped BigOperators
/-- The elementary four-coordinate primitivity condition used in Round07. -/
def Primitive (a b c d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → ¬ p ∣ d

/-- A prime common to the signed powers is common to the bases. -/
theorem signedPowers_gcd_one (k a b c d : ℕ) (h : Primitive a b c d) :
    Finset.univ.gcd (signedPowers k a b c d) = 1 := by
  classical
  let g : ℤ := Finset.univ.gcd (signedPowers k a b c d)
  have hgn : 0 ≤ g := by
    change 0 ≤ Finset.univ.gcd (signedPowers k a b c d)
    exact (Int.nonneg_iff_normalize_eq_self _).mp Finset.normalize_gcd
  by_contra hg
  have hg' : g.natAbs ≠ 1 := by
    intro e
    apply hg
    change g = 1
    omega
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg'
  have hpi : (p : ℤ) ∣ g := by
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hpg)
  have hd (i : Fin 4) : (p : ℤ) ∣ signedPowers k a b c d i :=
    hpi.trans (Finset.gcd_dvd (f := signedPowers k a b c d) (Finset.mem_univ i))
  have ha : p ∣ a^k := by exact_mod_cast (show (p : ℤ) ∣ (a : ℤ)^k from hd 0)
  have hb : p ∣ b^k := by exact_mod_cast (show (p : ℤ) ∣ (b : ℤ)^k from hd 1)
  have hc : p ∣ c^k := by
    have h' : (p : ℤ) ∣ (c : ℤ)^k := by simpa [signedPowers] using hd 2
    exact_mod_cast h'
  have he : p ∣ d^k := by
    have h' : (p : ℤ) ∣ (d : ℤ)^k := by simpa [signedPowers] using hd 3
    exact_mod_cast h'
  exact h p hp (hp.dvd_of_dvd_pow ha) (hp.dvd_of_dvd_pow hb)
    (hp.dvd_of_dvd_pow hc) (hp.dvd_of_dvd_pow he)

/-- A lower bound on the actual rational projective logarithmic height. -/
theorem signedPowers_height_ge (k a b c d : ℕ) (hb : 0 < b)
    (h : Primitive a b c d) :
    (k : ℝ) * Real.log b ≤ Height.logHeight (fun i => (signedPowers k a b c d i : ℚ)) := by
  rw [show (fun i => (signedPowers k a b c d i : ℚ)) =
    ((↑) : ℤ → ℚ) ∘ signedPowers k a b c d from rfl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one (signedPowers_gcd_one k a b c d h)]
  have hle : (b : ℤ)^k ≤ ⨆ i, |signedPowers k a b c d i| := by
    apply Finite.le_ciSup_of_le (1 : Fin 4)
    simp [signedPowers, abs_of_nonneg (by positivity : 0 ≤ (b : ℤ)^k)]
  have hle' : (b : ℝ)^k ≤ ((⨆ i, |signedPowers k a b c d i| : ℤ) : ℝ) := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hb) _) hle'


/-- Height lower bound using the maximum of the larger coordinate in each pair. -/
theorem signedPowers_height_ge_max (k a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : Primitive a b c d) :
    (k : ℝ) * Real.log ((max b d : ℕ) : ℝ) ≤ Height.logHeight (fun i => (signedPowers k a b c d i : ℚ)) := by
  rcases le_total d b with hdb | hbd
  · rw [max_eq_left hdb]
    exact signedPowers_height_ge k a b c d hb h
  · rw [max_eq_right hbd]
    rw [show (fun i => (signedPowers k a b c d i : ℚ)) = ((↑) : ℤ → ℚ) ∘ signedPowers k a b c d from rfl,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one (signedPowers_gcd_one k a b c d h)]
    have hle : (d : ℤ)^k ≤ ⨆ i, |signedPowers k a b c d i| := by
      apply Finite.le_ciSup_of_le (3 : Fin 4)
      simp [signedPowers, abs_of_nonneg (by positivity : 0 ≤ (d : ℤ)^k)]
    have hle' : (d : ℝ)^k ≤ ((⨆ i, |signedPowers k a b c d i| : ℤ) : ℝ) := by exact_mod_cast hle
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast hd) _) hle'

#print axioms signedPowers_gcd_one
#print axioms signedPowers_height_ge
#print axioms signedPowers_height_ge_max
end JSP000270.Round19
