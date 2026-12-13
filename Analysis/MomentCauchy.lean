module

public import Analysis.MomentTail

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- One term of a finite weighted moment inherits the exact density Cauchy
criterion, for an arbitrary fixed natural weight. -/
theorem weightedTerm_cauchy (w t k : Nat) (hk : 0 < k) :
    ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      k*((w*trueGapCount x t)*z) ≤ k*((w*trueGapCount z t)*x)+x*z ∧
      k*((w*trueGapCount z t)*x) ≤ k*((w*trueGapCount x t)*z)+x*z := by
  by_cases hw : w = 0
  · exact ⟨1,by decide,fun x z _ _ => by simp [hw]⟩
  · obtain ⟨X,hX,h⟩ := trueGap_density_cauchy (k*w) t (Nat.mul_pos hk (by omega))
    refine ⟨X,hX,fun x z hx hz => ?_⟩
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h x z hx hz

/-- Finite weighted windows have a quantitative Cauchy criterion. -/
theorem windowMass_cauchy (w : Nat → Nat) (R L k : Nat) (hk : 0 < k) :
    ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      k*(windowMass w x R L*z) ≤ k*(windowMass w z R L*x)+x*z ∧
      k*(windowMass w z R L*x) ≤ k*(windowMass w x R L*z)+x*z := by
  induction L generalizing k with
  | zero => exact ⟨1,by decide,fun x z _ _ => by simp [windowMass,sumN]⟩
  | succ L ih =>
    obtain ⟨X,hX,h⟩ := ih (2*k) (by omega)
    obtain ⟨Y,hY,j⟩ := weightedTerm_cauchy (w (R+L)) (R+L) (2*k) (by omega)
    refine ⟨X+Y,by omega,fun x z hx hz => ?_⟩
    have a := h x z (by omega) (by omega)
    have b := j x z (by omega) (by omega)
    have he (v : Nat) : windowMass w v R (L+1) = windowMass w v R L + w (R+L)*trueGapCount v (R+L) := by
      rw [windowMass_add]
      simp [windowMass,sumN, List.range_succ]
    rw [he x, he z]
    simp only [Nat.add_mul,Nat.mul_add]
    have aux (p q r s d : Nat) (ha : 2*k*p ≤ 2*k*q+d) (hb : 2*k*r ≤ 2*k*s+d) :
        k*p+k*r ≤ k*q+k*s+d := by
      simp only [Nat.mul_assoc] at ha hb
      omega
    constructor
    · exact aux _ _ _ _ _ a.1 b.1
    · exact aux _ _ _ _ _ a.2 b.2

/-- The sole remaining number-theoretic hypothesis: eventually every positive
actual gap lies in the dyadic validity range, for each fixed exponent. -/
def EventualSmallGaps : Prop :=
  ∀ D : Nat, ∃ X : Nat, 0 < X ∧ ∀ x, X ≤ x → ∀ t, 0 < t → trueGapCount x t ≠ 0 → t^D < x

/-- The whole truncated moment is Cauchy uniformly in both truncation bounds,
provided the bounds exceed the fixed head and the maximum-gap input holds.
No assumption about an infinite series or real limit is used here. -/
theorem weightedMoment_uniform_cauchy (w : Nat → Nat) (k d : Nat)
    (hd : 0 < d) (hw : ∀ t, w t ≤ t^k) (hsmall : EventualSmallGaps) :
    ∃ R X : Nat, 0 < R ∧ 0 < X ∧ ∀ x z L M,
      X ≤ x → X ≤ z → R ≤ L → R ≤ M →
      d*(windowMass w x 1 L*z) ≤ d*(windowMass w z 1 M*x)+x*z ∧
      d*(windowMass w z 1 M*x) ≤ d*(windowMass w x 1 L*z)+x*z := by
  let A := k+2
  let C := momentConstant A k
  let R := 4*d*C+1
  obtain ⟨X,hX,h⟩ := hsmall (2*A*(A+1))
  obtain ⟨Y,hY,j⟩ := windowMass_cauchy w 1 R (2*d) (by omega)
  refine ⟨R,X+Y,by dsimp [R]; omega,by omega,?_⟩
  intro x z L M hx hz hL hM
  have hh := j x z (by omega) (by omega)
  have hxmax := h x (by omega)
  have hzmax := h z (by omega)
  have tx := windowMass_tail_scaled w x (1+R) (L-R) A k (by omega) (by dsimp [A]; omega) (by dsimp [A]; omega) hw hxmax
  have tz := windowMass_tail_scaled w z (1+R) (M-R) A k (by omega) (by dsimp [A]; omega) (by dsimp [A]; omega) hw hzmax
  have hR : 4*d*C ≤ 1+R := by dsimp [R]; omega
  have aux (v b : Nat) (ht : (1+R)*windowMass w v (1+R) b ≤ 2*C*v) :
      2*d*windowMass w v (1+R) b ≤ v := by
    have h1 := Nat.mul_le_mul_right (windowMass w v (1+R) b) hR
    have h2 : 4*d*C*windowMass w v (1+R) b ≤ 2*C*v := Nat.le_trans h1 ht
    by_cases hC : C = 0
    · have h0 : windowMass w v (1+R) b = 0 := by
        simp [hC] at ht
        have hpos : 0 < 1+R := by omega
        exact (Nat.mul_eq_zero.mp ht).resolve_left (by omega)
      simp [h0]
    · apply Nat.le_of_mul_le_mul_left (c := 2*C) _ (Nat.mul_pos (by decide) (by omega))
      calc
        2*C*(2*d*windowMass w v (1+R) b) = 4*d*C*windowMass w v (1+R) b := by
          have he : (2:Nat)*2 = 4 := by decide
          rw [← he]
          ac_rfl
        _ ≤ 2*C*v := h2
  have tx' := aux x (L-R) tx
  have tz' := aux z (M-R) tz
  have hxsplit : windowMass w x 1 L = windowMass w x 1 R + windowMass w x (1+R) (L-R) := by
    have he := windowMass_add w x 1 R (L-R)
    rwa [Nat.add_sub_of_le hL] at he
  have hzsplit : windowMass w z 1 M = windowMass w z 1 R + windowMass w z (1+R) (M-R) := by
    have he := windowMass_add w z 1 R (M-R)
    rwa [Nat.add_sub_of_le hM] at he
  rw [hxsplit,hzsplit]
  simp only [Nat.add_mul,Nat.mul_add]
  have tx'' := Nat.mul_le_mul_right z tx'
  have tz'' := Nat.mul_le_mul_right x tz'
  have ha := hh.1
  have hb := hh.2
  simp only [Nat.mul_assoc] at ha hb tx'' tz''
  rw [Nat.mul_comm z x] at tz''
  omega

#print axioms weightedTerm_cauchy
#print axioms windowMass_cauchy
#print axioms weightedMoment_uniform_cauchy
end JSP146.AgentB.Analysis
