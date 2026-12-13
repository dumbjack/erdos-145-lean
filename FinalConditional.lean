module
public import PowerCollision
public import RationalChartBridge
public import PositiveClosure19
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
namespace JSP000270.Round19
open UniqueFactorizationMonoid
open scoped BigOperators
open Polynomial
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded

/-- Ordinary logarithmic radical bound from Round17, exported for final assembly. -/
theorem log_radical_product_le (a b c d H : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (haH : a ≤ H) (hbH : b ≤ H)
    (hcH : c ≤ H) (hdH : d ≤ H) :
    Real.log ((radical (a*b*c*d) : ℕ) : ℝ) ≤ 4 * Real.log H := by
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

/-- The uniform four-term height inequality excludes every sufficiently large
 positive exponent collision. All assumptions appear explicitly. -/
theorem positive_sidon_of_uniform_height (h : UniformFourHeight) :
    ∃ k : ℕ, 0 < k ∧ JSP000270.Round15.PositiveSidon k := by
  obtain ⟨slope,C,hslope,hbound⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (4*slope + max C 0 / Real.log 2 + 1)
  have hm : 0 ≤ max C 0 / Real.log 2 := div_nonneg (le_max_right _ _) hl.le
  have hkpos : 0 < k := by
    have hkr : 0 < (k : ℝ) := by linarith
    exact_mod_cast hkr
  have hk4 : 0 ≤ (k : ℝ)-4*slope := by linarith
  have hkC : C < ((k : ℝ)-4*slope)*Real.log 2 := by
    have hlt : max C 0 / Real.log 2 < (k : ℝ)-4*slope := by linarith
    exact (le_max_left C 0).trans_lt ((div_lt_iff₀ hl).mp hlt)
  refine ⟨k,hkpos,JSP000270.Round15.positive_primitive_implies_all k ?_⟩
  intro a b c d ha hab hc hcd prim eq
  by_contra ne
  let H : ℕ := max b d
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  have hH : 2 ≤ H := by dsimp [H]; omega
  have hBH : b ≤ H := le_max_left _ _
  have hDH : d ≤ H := le_max_right _ _
  have pprim : Primitive a b c d := by
    intro p hp hpa hpb hpc hpd
    exact prim p hp.one_lt ⟨hpa,hpb,hpc,hpd⟩
  let z := signedPowers k a b c d
  have hG : Finset.univ.gcd z = 1 := signedPowers_gcd_one k a b c d pprim
  obtain ⟨hnz,hzsum,hzpair⟩ := signed_collision_nondegenerate k a b c d hkpos.ne' ha hab hc hcd eq ne
  have hrad : UniqueFactorizationMonoid.radical (∏ i, (z i).natAbs) = UniqueFactorizationMonoid.radical (a*b*c*d) :=
    signedPowers_product_radical k a b c d hkpos.ne'
  have hHheight : (k : ℝ)*Real.log (H : ℝ) ≤ Height.logHeight (fun i => (z i : ℚ)) :=
    signedPowers_height_ge_max k a b c d hb hd pprim
  have hradle := log_radical_product_le a b c d H ha hb hc hd (hab.le.trans hBH) hBH (hcd.le.trans hDH) hDH
  have hu := hbound z hG hnz hzsum hzpair
  rw [hrad] at hu
  have hrmul := mul_le_mul_of_nonneg_left hradle hslope
  have hlogH := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hH : (2:ℝ)≤H)
  have hmull := mul_le_mul_of_nonneg_left hlogH hk4
  nlinarith

/-- Exact locked candidate statement, proved conditionally on the one upstream
 geometric estimate. This is not a proof of the unconditional theorem. -/
theorem erdos324_of_estimate
    (h : ∃ c : ℝ, 1 < c ∧ Estimate c {x | Nondegenerate x}) :
    ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)) := by
  obtain ⟨k,_,hk⟩ := positive_sidon_of_uniform_height (uniformFourHeight_of_estimate h)
  refine ⟨(X+1)^k, ?_⟩
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  simp only [Set.mem_ofPred_eq] at hab hcd
  simp only [eval_pow, eval_add, eval_X, eval_one] at heq
  have e : (a+1)^k+(b+1)^k=(c+1)^k+(d+1)^k := by exact_mod_cast heq
  obtain ⟨h1,h2⟩ := JSP000270.Round15.shifted_sidon k hk a b c d hab hcd e
  exact Prod.ext h1 h2

#print axioms log_radical_product_le
#print axioms positive_sidon_of_uniform_height
#print axioms erdos324_of_estimate
end JSP000270.Round19
