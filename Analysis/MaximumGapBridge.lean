module

public import Analysis.MomentCauchy

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- The precise pointwise small-gap consequence of the ABC route needed here.
A constant depending on D is allowed; the power 2D leaves room to absorb it.
This is a hypothesis, not an assertion that ABC has already been formalized. -/
def PointwiseGapPowerBound : Prop :=
  ∀ D : Nat, ∃ C : Nat, ∀ n t, 0 < n → 0 < t →
    exactGapIndicator trueSquarefree n t = true → t^(2*D) ≤ C*n

theorem count_pos_witness (x t : Nat) (h : trueGapCount x t ≠ 0) :
    ∃ n, 0 < n ∧ n ≤ x ∧ exactGapIndicator trueSquarefree n t = true := by
  classical
  unfold trueGapCount at h
  by_cases he : ∃ m ∈ List.range x, exactGapIndicator trueSquarefree (m+1) t = true
  · obtain ⟨m,hm,hg⟩ := he
    exact ⟨m+1,by omega,by have hm' := List.mem_range.mp hm; omega,hg⟩
  · have hz : (List.range x).countP (fun m => exactGapIndicator trueSquarefree (m+1) t) = 0 := by
      apply List.countP_eq_zero.mpr
      intro m hm hg
      exact he ⟨m,hm,hg⟩
    exact False.elim (h hz)

/-- Absorb the pointwise constant into an eventual threshold, preserving the
strict dyadic range condition even for gaps whose right endpoint exceeds x. -/
theorem eventualSmallGaps_of_pointwise (h : PointwiseGapPowerBound) : EventualSmallGaps := by
  intro D
  obtain ⟨C,hC⟩ := h D
  refine ⟨C+2,by omega,?_⟩
  intro x hx t ht hn
  obtain ⟨n,hn0,hnx,hg⟩ := count_pos_witness x t hn
  have hb : t^(2*D) ≤ C*x := Nat.le_trans (hC n t hn0 ht hg) (Nat.mul_le_mul_left C hnx)
  rw [Nat.mul_comm 2 D, Nat.pow_mul, Nat.pow_two] at hb
  by_cases ht' : t^D < x
  · exact ht'
  · have hm : x*x ≤ t^D*t^D := Nat.mul_le_mul (by omega) (by omega)
    have hh := Nat.le_trans hm hb
    have hc : C < x := by omega
    have hp : 0 < x := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right hc hp
    omega

/-- A finite moment sum with a canonical cutoff x. Under the maximum-gap
input this contains every actual positive gap with start at most x eventually. -/
noncomputable def integerMomentSum (w : Nat → Nat) (x : Nat) : Nat := windowMass w x 1 x

theorem positive_gap_count_zero_above_x (h : EventualSmallGaps) :
    ∃ X : Nat, 0 < X ∧ ∀ x t, X ≤ x → x ≤ t → trueGapCount x t = 0 := by
  obtain ⟨X,hX,hx⟩ := h 1
  refine ⟨X,hX,?_⟩
  intro x t hXx hxt
  by_cases hz : trueGapCount x t = 0
  · exact hz
  · have ht : 0 < t := by omega
    have hh := hx x hXx t ht hz
    simp only [Nat.pow_one] at hh
    omega

/-- Stability of the finite sum once its cutoff contains the entire support. -/
theorem integerMoment_cutoff_stable (w : Nat → Nat) (h : EventualSmallGaps) :
    ∃ X : Nat, 0 < X ∧ ∀ x L, X ≤ x → x ≤ L → windowMass w x 1 L = integerMomentSum w x := by
  obtain ⟨X,hX,hz⟩ := positive_gap_count_zero_above_x h
  refine ⟨X,hX,?_⟩
  intro x L hXx hxL
  have he := windowMass_add w x 1 x (L-x)
  rw [Nat.add_sub_of_le hxL] at he
  have htail : windowMass w x (1+x) (L-x) = 0 := by
    unfold windowMass
    have hm := sumN_mono (List.range (L-x)) (fun j => w (1+x+j)*trueGapCount x (1+x+j)) (fun _ => 0) (by
      intro j hj
      simp [hz x (1+x+j) hXx (by omega)])
    rw [sumN_const, Nat.mul_zero] at hm
    exact Nat.eq_zero_of_le_zero hm
  rw [htail, Nat.add_zero] at he
  exact he

/-- Conditional full integer moment Cauchy criterion, with a canonical
cutoff rather than an independently supplied truncation parameter. -/
theorem integerMoment_cauchy_of_pointwise (w : Nat → Nat) (k d : Nat)
    (hd : 0 < d) (hw : ∀ t, w t ≤ t^k) (h : PointwiseGapPowerBound) :
    ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      d*(integerMomentSum w x*z) ≤ d*(integerMomentSum w z*x)+x*z ∧
      d*(integerMomentSum w z*x) ≤ d*(integerMomentSum w x*z)+x*z := by
  obtain ⟨R,X,hR,hX,hh⟩ := weightedMoment_uniform_cauchy w k d hd hw (eventualSmallGaps_of_pointwise h)
  refine ⟨R+X,by omega,?_⟩
  intro x z hx hz
  exact hh x z x z (by omega) (by omega) (by omega) (by omega)

theorem integerPowerMoment_cauchy (k d : Nat) (hd : 0 < d) (h : PointwiseGapPowerBound) :
    ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      d*(integerMomentSum (fun t => t^k) x*z) ≤ d*(integerMomentSum (fun t => t^k) z*x)+x*z ∧
      d*(integerMomentSum (fun t => t^k) z*x) ≤ d*(integerMomentSum (fun t => t^k) x*z)+x*z :=
  integerMoment_cauchy_of_pointwise (fun t => t^k) k d hd (fun _ => Nat.le_refl _) h

#print axioms count_pos_witness
#print axioms eventualSmallGaps_of_pointwise
#print axioms positive_gap_count_zero_above_x
#print axioms integerMoment_cutoff_stable
#print axioms integerMoment_cauchy_of_pointwise
#print axioms integerPowerMoment_cauchy
end JSP146.AgentB.Analysis
