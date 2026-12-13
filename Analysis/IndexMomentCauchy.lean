module

public import Analysis.SequenceMoment

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Cauchy criterion for nonnegative rational frequencies f(x)/x,
expressed entirely by exact natural-number inequalities. -/
def FrequencyCauchy (f : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
    d*(f x*z) ≤ d*(f z*x)+x*z ∧ d*(f z*x) ≤ d*(f x*z)+x*z

theorem frequencyCauchy_eventual_linear (f : Nat → Nat) (h : FrequencyCauchy f) :
    ∃ K X : Nat, 0 < X ∧ ∀ x, X ≤ x → f x ≤ K*x := by
  obtain ⟨X,hX,hc⟩ := h 1 (by decide)
  refine ⟨f X+X,X,hX,?_⟩
  intro x hx
  have hb := (hc x X hx (Nat.le_refl X)).1
  simp only [Nat.one_mul] at hb
  have hl : f x ≤ f x*X := by simpa using Nat.mul_le_mul_left (f x) (show 1 ≤ X by omega)
  apply Nat.le_trans hl
  rw [Nat.add_mul]
  simpa only [Nat.mul_comm x X] using hb

/-- Ratio of Cauchy frequencies, with denominator bounded below by x/8.
No real completeness is used; this is the exact quantitative quotient rule. -/
theorem frequencyCauchy_ratio (f g : Nat → Nat) (hf : FrequencyCauchy f) (hg : FrequencyCauchy g)
    (hgUpper : ∀ x, g x ≤ x) (hgLower : ∀ x, 64 ≤ x → x ≤ 8*g x) :
    ∀ d : Nat, 0 < d → ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      d*(f x*g z) ≤ d*(f z*g x)+g x*g z ∧ d*(f z*g x) ≤ d*(f x*g z)+g x*g z := by
  intro d hd
  obtain ⟨K,Y,hY,hfK⟩ := frequencyCauchy_eventual_linear f hf
  let c := 64*(K+1)
  let m := c*d
  have hc : 0 < c := by dsimp [c]; omega
  have hm : 0 < m := Nat.mul_pos hc hd
  obtain ⟨U,hU,hu⟩ := hf m hm
  obtain ⟨V,hV,hv⟩ := hg m hm
  let X := Y+U+V+64
  refine ⟨X,by dsimp [X]; omega,?_⟩
  have aux (x z : Nat) (hx : X ≤ x) (hz : X ≤ z) :
      d*(f x*g z) ≤ d*(f z*g x)+g x*g z := by
    have hU' : U ≤ x ∧ U ≤ z := by dsimp [X] at hx hz; omega
    have hV' : V ≤ x ∧ V ≤ z := by dsimp [X] at hx hz; omega
    have hfz := hfK z (by dsimp [X] at hz; omega)
    have hz0 : 0 < z := by dsimp [X] at hz; omega
    have h1 := Nat.mul_le_mul_right (g z) (hu x z hU'.1 hU'.2).1
    have h2 := Nat.mul_le_mul_right (f z) (hv x z hV'.1 hV'.2).2
    rw [Nat.add_mul] at h1 h2
    have h1' : z*(m*(f x*g z)) ≤ m*(f z*x*g z)+(x*z)*g z := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1
    have h2' : m*(f z*x*g z) ≤ z*(m*(f z*g x))+(x*z)*f z := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2
    have h3 : z*(m*(f x*g z)) ≤ z*(m*(f z*g x))+(x*z)*(g z+f z) := by
      rw [Nat.mul_add]
      omega
    have hbound : g z+f z ≤ (K+1)*z := by
      rw [Nat.add_mul,Nat.one_mul]
      have hgz := hgUpper z
      omega
    have h4 : z*(m*(f x*g z)) ≤ z*(m*(f z*g x))+(x*z)*((K+1)*z) :=
      Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hbound) _)
    have h5 : m*(f x*g z) ≤ m*(f z*g x)+(K+1)*(x*z) := by
      apply Nat.le_of_mul_le_mul_left (c := z) _ hz0
      rw [Nat.mul_add]
      calc
        z*(m*(f x*g z)) ≤ z*(m*(f z*g x))+(x*z)*((K+1)*z) := h4
        _ = z*(m*(f z*g x))+z*((K+1)*(x*z)) := by congr 1; ac_rfl
    have hgx := hgLower x (by dsimp [X] at hx; omega)
    have hgz := hgLower z (by dsimp [X] at hz; omega)
    have h6 : (K+1)*(x*z) ≤ c*(g x*g z) := by
      calc
        (K+1)*(x*z) ≤ (K+1)*((8*g x)*(8*g z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hgx hgz)
        _ = c*(g x*g z) := by dsimp [c]; calc
          (K+1)*(8*g x*(8*g z)) = (8*8)*(K+1)*(g x*g z) := by ac_rfl
          _ = 64*(K+1)*(g x*g z) := rfl
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    rw [Nat.mul_add]
    have h7 := Nat.le_trans h5 (Nat.add_le_add_left h6 _)
    simpa only [m,Nat.mul_assoc] using h7
  intro x z hx hz
  exact ⟨aux x z hx hz, by simpa [Nat.mul_comm (g x) (g z)] using aux z x hz hx⟩

theorem startWeightedMoment_frequencyCauchy (w : Nat → Nat) (k : Nat)
    (hw : ∀ t, w t ≤ t^k) (h : PointwiseGapPowerBound) : FrequencyCauchy (startMomentSum w) := by
  intro d hd
  obtain ⟨X,hX,hc⟩ := integerMoment_cauchy_of_pointwise w k d hd hw h
  obtain ⟨Y,hY,he⟩ := integerMoment_eq_startEventually w (eventualSmallGaps_of_pointwise h)
  refine ⟨X+Y,by omega,?_⟩
  intro x z hx hz
  have hh := hc x z (by omega) (by omega)
  rw [he x (by omega),he z (by omega)] at hh
  exact hh

theorem squarefreeCount_frequencyCauchy : FrequencyCauchy (fun x => trueGapCount x 0) := by
  intro d hd
  exact trueGap_density_cauchy d 0 hd

/-- Actual sequence-index moments, divided by the number of gaps rather than
an ambient integer cutoff, satisfy the conditional Cauchy criterion. -/
theorem sequenceWeightedMoment_cauchy (w : Nat → Nat) (k : Nat)
    (hw : ∀ t, w t ≤ t^k) (h : PointwiseGapPowerBound) : FrequencyCauchy (sequenceMomentSum w) := by
  intro d hd
  have hgUpper (x : Nat) : trueGapCount x 0 ≤ x := by
    unfold trueGapCount
    simpa using (List.countP_le_length (p := fun m => exactGapIndicator trueSquarefree (m+1) 0) (l := List.range x))
  obtain ⟨X,hX,hc⟩ := frequencyCauchy_ratio (startMomentSum w) (fun x => trueGapCount x 0)
    (startWeightedMoment_frequencyCauchy w k hw h) squarefreeCount_frequencyCauchy hgUpper squarefree_count_lower d hd
  refine ⟨X,hX,?_⟩
  intro i j hi hj
  have hsi := squarefreeSequence_lower i
  have hsj := squarefreeSequence_lower j
  have hh := hc (squarefreeSequence i-1) (squarefreeSequence j-1) (by omega) (by omega)
  rw [← sequenceMoment_eq_startMoment,← sequenceMoment_eq_startMoment,squarefree_count_before_sequence,squarefree_count_before_sequence] at hh
  exact hh

theorem sequencePowerMoment_cauchy (k : Nat) (h : PointwiseGapPowerBound) :
    FrequencyCauchy (sequenceMomentSum (fun t => t^k)) :=
  sequenceWeightedMoment_cauchy _ k (fun _ => Nat.le_refl _) h

#print axioms frequencyCauchy_eventual_linear
#print axioms frequencyCauchy_ratio
#print axioms startWeightedMoment_frequencyCauchy
#print axioms squarefreeCount_frequencyCauchy
#print axioms sequenceWeightedMoment_cauchy
#print axioms sequencePowerMoment_cauchy
end JSP146.AgentB.Analysis
