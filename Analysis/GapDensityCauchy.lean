module

public import Analysis.ConcreteSievePeriod

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- The square-root remainder is at most x/y after an explicit threshold. -/
theorem mul_root_le (x t y N : Nat) (h1 : 2*y*y ≤ x) (h2 : t ≤ x)
    (hN : N*N ≤ x+t) : y*N ≤ x := by
  by_cases h : N ≤ 2*y
  · calc
      y*N ≤ y*(2*y) := Nat.mul_le_mul_left _ h
      _ = 2*y*y := by ac_rfl
      _ ≤ x := h1
  · have hh : (2*y)*N ≤ N*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.mul_assoc] at hh
    omega

/-- One-period count is bounded by its period. -/
theorem cutoff_period_count_le (t y : Nat) :
    cutoffGapCount (sievePeriod y) t y ≤ sievePeriod y := by
  unfold cutoffGapCount
  simpa using (List.countP_le_length (p := fun m => exactGapIndicator (cutoffSquarefree y) (m+1) t) (l := List.range (sievePeriod y)))

/-- For any integer accuracy d, one fixed cutoff gives a normalized error
at most 1/d beyond an explicit threshold. No real-number axioms needed. -/
theorem fixed_cutoff_scaled_error (d t : Nat) (hd : 0 < d) :
    ∃ y X : Nat, 0 < y ∧ 0 < X ∧ ∀ x, X ≤ x →
      let q := sievePeriod y
      let c := cutoffGapCount q t y
      d*(trueGapCount x t*q) ≤ d*(c*x)+q*x ∧
      d*(c*x) ≤ d*(trueGapCount x t*q)+q*x := by
  let y := 4*d*(t+1)
  let q := sievePeriod y
  let c := cutoffGapCount q t y
  let X := 2*y*y+t+2*d*q+1
  have hy : 0 < y := Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)
  refine ⟨y,X,hy,by dsimp [X]; omega,?_⟩
  intro x hx
  change d*(trueGapCount x t*q) ≤ d*(c*x)+q*x ∧ d*(c*x) ≤ d*(trueGapCount x t*q)+q*x
  obtain ⟨N,hN,hroot⟩ := square_root_bracket (x+t)
  let E := (t+1)*(x/y+(N-y))
  have hx1 : 2*y*y ≤ x := by dsimp [X] at hx; omega
  have hx2 : t ≤ x := by dsimp [X] at hx; omega
  have hrootmul := mul_root_le x t y N hx1 hx2 hN
  have hEraw : y*(x/y+(N-y)) ≤ 2*x := by
    rw [Nat.mul_add]
    have ha := Nat.mul_div_le x y
    have hb := Nat.mul_le_mul_left y (Nat.sub_le N y)
    omega
  have hEq : y*(x/y+(N-y)) = 2*(2*d*E) := by
    dsimp [y,E]
    change (2*2*d*(t+1))*(x/(4*d*(t+1))+(N-4*d*(t+1))) = 2*(2*d*((t+1)*(x/(4*d*(t+1))+(N-4*d*(t+1)))))
    ac_rfl
  have hE : 2*d*E ≤ x := by rw [hEq] at hEraw; omega
  have hc : c ≤ q := cutoff_period_count_le t y
  have hcmul := Nat.mul_le_mul_left (2*d) hc
  have hc' : 2*d*c ≤ x := by dsimp [X] at hx; omega
  have herr : d*(c+E) ≤ x := by
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hE hc'
    omega
  have h := trueGap_periodic_approximation x t y N hy hroot
  change trueGapCount x t*q ≤ c*x+q*c+E*q ∧ c*x ≤ trueGapCount x t*q+q*c+E*q at h
  have herr' : d*(q*c+E*q) ≤ q*x := by
    calc
      d*(q*c+E*q) = q*(d*(c+E)) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
      _ ≤ q*x := Nat.mul_le_mul_left _ herr
  have hleft := Nat.mul_le_mul_left d h.1
  have hright := Nat.mul_le_mul_left d h.2
  rw [Nat.mul_add, Nat.mul_add] at hleft hright
  rw [Nat.mul_add] at herr'
  omega

/-- A fully quantitative Cauchy criterion for the actual fixed-gap densities
S(x,t)/x, expressed by clearing positive denominators. -/
theorem trueGap_density_cauchy (k t : Nat) (hk : 0 < k) :
    ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      k*(trueGapCount x t*z) ≤ k*(trueGapCount z t*x)+x*z ∧
      k*(trueGapCount z t*x) ≤ k*(trueGapCount x t*z)+x*z := by
  obtain ⟨y,X,hy,hX,h⟩ := fixed_cutoff_scaled_error (2*k) t (by omega)
  let q := sievePeriod y
  let c := cutoffGapCount q t y
  refine ⟨X,hX,?_⟩
  intro x z hx hz
  have ha := h x hx
  have hb := h z hz
  change (2*k)*(trueGapCount x t*q) ≤ (2*k)*(c*x)+q*x ∧ (2*k)*(c*x) ≤ (2*k)*(trueGapCount x t*q)+q*x at ha
  change (2*k)*(trueGapCount z t*q) ≤ (2*k)*(c*z)+q*z ∧ (2*k)*(c*z) ≤ (2*k)*(trueGapCount z t*q)+q*z at hb
  have aux (a b : Nat) (ha : (2*k)*(trueGapCount a t*q) ≤ (2*k)*(c*a)+q*a)
      (hb : (2*k)*(c*b) ≤ (2*k)*(trueGapCount b t*q)+q*b) :
      k*(trueGapCount a t*b) ≤ k*(trueGapCount b t*a)+a*b := by
    have h1 := Nat.mul_le_mul_right b ha
    have h2 := Nat.mul_le_mul_right a hb
    rw [Nat.add_mul] at h1 h2
    have h1' : 2*q*(k*(trueGapCount a t*b)) ≤ 2*k*c*a*b+q*(a*b) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h2' : 2*k*c*a*b ≤ 2*q*(k*(trueGapCount b t*a))+q*(a*b) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2
    apply Nat.le_of_mul_le_mul_left (c := 2*q) _ (Nat.mul_pos (by decide) (sievePeriod_pos y))
    rw [Nat.mul_add, Nat.mul_assoc 2 q (a*b)]
    omega
  exact ⟨aux x z ha.1 hb.2, by simpa [Nat.mul_comm x z] using aux z x hb.1 ha.2⟩

#print axioms mul_root_le
#print axioms cutoff_period_count_le
#print axioms fixed_cutoff_scaled_error
#print axioms trueGap_density_cauchy
end JSP146.AgentB.Analysis
