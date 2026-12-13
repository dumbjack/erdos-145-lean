module
public import RationalChartBridge
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveBounds
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.CoordinateRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded.Four
open JSP000270.Round19
open MvPolynomial

/-- A larger slope retains an actual OAI estimate, since the radical is nonnegative. -/
theorem estimate_mono_slope {c d : ℝ} {S : Set (Fin 2 → K)}
    (h : Estimate c S) (hcd : c ≤ d) : Estimate d S := by
  intro u hu
  obtain ⟨C,hC⟩ := h u hu
  refine ⟨C,fun E _ x hx hS hmem => ?_⟩
  exact (hC E x hx hS hmem).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hcd (rad_nonneg E _)) _)

/-- Cover a polynomial locus by its irreducible normalized factors, needing estimates
only for components meeting the chosen set. No minimal exceptional locus needed. -/
theorem estimate_polynomial_locus (c : ℝ) (S : Set (Fin 2 → K)) (D : ℕ)
    (good : ∀ s : Curve, s.m ≤ D → (locus s.poly ∩ S).Nonempty →
      Estimate c (locus s.poly ∩ S))
    (p : Poly) (hp : p ≠ 0) (hD : p.totalDegree ≤ D) : Estimate c (locus p ∩ S) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit p hu =>
    apply Estimate.empty.subset
    intro x hx
    exact ((hu.map (eval x)).ne_zero hx.1.2).elim
  | mul q p hq hi ih =>
    have hp' := hi.ne_zero
    have hqD : q.totalDegree ≤ D := (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left q p) hp).trans hD
    have hpD : p.totalDegree ≤ D := (totalDegree_le_of_dvd_of_isDomain (dvd_mul_right p q) hp).trans hD
    have hEst : Estimate c (locus p ∩ S) := by
      rcases (locus p ∩ S).eq_empty_or_nonempty with he | ⟨x,hx,hS⟩
      · rw [he]; exact Estimate.empty
      · obtain ⟨s,hs⟩ := exists_curve hi ⟨x,hx⟩
        have hle := locus_subset_of_dvd hs.dvd
        have hsD : s.m ≤ D := (totalDegree_le_of_dvd_of_isDomain hs.symm.dvd hp').trans hpD
        exact (good s hsD ⟨x,hle hx,hS⟩).subset fun _ hy => ⟨hle hy.1,hy.2⟩
    apply ((ih hq hqD).union hEst).subset
    rintro x ⟨⟨hx,he⟩,hS⟩
    rw [map_mul, mul_eq_zero] at he
    exact he.symm.imp (fun e => ⟨⟨hx,e⟩,hS⟩) (fun e => ⟨⟨hx,e⟩,hS⟩)

/-- A bounded-degree initial equation and per-curve estimates at one common slope
suffice for the original global nondegenerate estimate. -/
theorem estimate_of_initial_equation (p : Poly) (hp : p ≠ 0) (c : ℝ) (hc : 2 ≤ c)
    (init : Estimate 2 (locus p)ᶜ)
    (good : ∀ s : Curve, s.m ≤ p.totalDegree →
      (locus s.poly ∩ {x | Nondegenerate x}).Nonempty →
      Estimate c (locus s.poly ∩ {x | Nondegenerate x})) :
    Estimate c {x | Nondegenerate x} := by
  apply ((estimate_mono_slope init hc).union
    (estimate_polynomial_locus c _ _ good p hp le_rfl)).subset
  intro x hx
  by_cases h : x ∈ locus p
  · exact Or.inr ⟨h,hx⟩
  · exact Or.inl h

#print axioms estimate_mono_slope
#print axioms estimate_polynomial_locus
#print axioms estimate_of_initial_equation
end JSP000270.Round20
