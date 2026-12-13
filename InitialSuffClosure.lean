module
public import CurveMarks
public import FinalConditional
public import OAI.NumberTheory.Vojta.Unbounded.Four.TripleBound
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Degree
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
public import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded.Four
open JSP000270.Round19
open Polynomial

/-- The degree bound of the initial exceptional equation gives a common slope
large enough on every nondegenerate irreducible component, including genus 0. -/
theorem log_genus_slope (s : Curve) (D : ℕ) (hD : s.m ≤ D) (hr : 3 ≤ s.r) :
    (s.m : ℝ) < ((D : ℝ) + 3) * (2 * (s.g : ℝ) - 2 + s.r) := by
  have hD' : (s.m : ℝ) ≤ D := by exact_mod_cast hD
  have hr' : (3 : ℝ) ≤ s.r := by exact_mod_cast hr
  have hg' : (0 : ℝ) ≤ s.g := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hlog : (1 : ℝ) ≤ 2 * (s.g : ℝ) - 2 + s.r := by linarith
  calc
    (s.m : ℝ) ≤ D := hD'
    _ < (D : ℝ) + 3 := by linarith
    _ = ((D : ℝ) + 3) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by linarith)

/-- Actual OAI `Sufficiency` applied via point lifting on each component. -/
theorem curve_estimate_of_suff [DivisorTheory] (hsuff : Sufficiency)
    (s : Curve) (D : ℕ) (hD : s.m ≤ D)
    (h : (locus s.poly ∩ {x | Nondegenerate x}).Nonempty) :
    Estimate ((D : ℝ) + 3) (locus s.poly ∩ {x | Nondegenerate x}) := by
  have hr := curve_three_marks s h
  have hc : 0 < ((D : ℝ) + 3) := by positivity
  have hineq : (deg (lineDiv s.f) : ℝ) < ((D : ℝ) + 3) *
      (2 * (genus s.Fn : ℝ) - 2 + (marks s.f).ncard) := by
    rw [s.deg_lineDiv, Int.cast_natCast]
    exact log_genus_slope s D hD hr
  intro u hu
  obtain ⟨C,hC⟩ := hsuff s.Fn s.f s.f_ne_zero s.f_generate _ hc (Or.inr hineq) u hu
  refine ⟨C,fun E _ x _ hx hmem => ?_⟩
  obtain ⟨P,hP⟩ := s.exists_lift hx.1
  rw [← hP] at hmem ⊢
  exact hC P E hmem

/-- No `Smallest`, necessity, low-genus classification, or computable
minimal exception is required: the actual initial inequality and curve
sufficiency give the global nondegenerate estimate. -/
theorem nondegenerate_estimate_of_initial_suff [DivisorTheory] {D : ℕ → ℕ}
    (hinit : Initial D) (hsuff : Sufficiency) :
    ∃ c : ℝ, 1 < c ∧ Estimate c {x | Nondegenerate x} := by
  obtain ⟨p,hp,_,hest⟩ := hinit.2 1 (by decide) 2 (by norm_num)
  let c : ℝ := (p.totalDegree : ℝ) + 3
  have hc : 2 ≤ c := by dsimp [c]; linarith [(Nat.cast_nonneg p.totalDegree : (0 : ℝ) ≤ p.totalDegree)]
  refine ⟨c,by linarith, estimate_of_initial_equation p hp c hc hest ?_⟩
  intro s hD h
  exact curve_estimate_of_suff hsuff s p.totalDegree hD h

/-- Original polynomial Sidon target, with the precise upstream hypotheses
remaining explicit. -/
theorem erdos324_of_initial_suff [DivisorTheory] {D : ℕ → ℕ}
    (hinit : Initial D) (hsuff : Sufficiency) :
    ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)) :=
  erdos324_of_estimate (nondegenerate_estimate_of_initial_suff hinit hsuff)

#print axioms log_genus_slope
#print axioms curve_estimate_of_suff
#print axioms nondegenerate_estimate_of_initial_suff
#print axioms erdos324_of_initial_suff
end JSP000270.Round20
