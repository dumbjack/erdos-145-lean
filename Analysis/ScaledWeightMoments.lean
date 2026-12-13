module

public import Analysis.IndexMomentCauchy

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Addition is continuous in the exact rational-frequency Cauchy criterion. -/
theorem frequencyCauchy_add (f g : Nat → Nat) (hf : FrequencyCauchy f) (hg : FrequencyCauchy g) :
    FrequencyCauchy (fun x => f x+g x) := by
  intro d hd
  obtain ⟨X,hX,hf'⟩ := hf (2*d) (by omega)
  obtain ⟨Y,hY,hg'⟩ := hg (2*d) (by omega)
  refine ⟨X+Y,by omega,?_⟩
  intro x z hx hz
  have a := hf' x z (by omega) (by omega)
  have b := hg' x z (by omega) (by omega)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at a b ⊢
  omega

theorem frequencyCauchy_zero : FrequencyCauchy (fun _ => 0) := by
  intro d hd
  exact ⟨1,by decide,fun _ _ _ _ => by simp⟩

theorem sequenceMomentSum_add (w v : Nat → Nat) (i : Nat) :
    sequenceMomentSum (fun t => w t+v t) i = sequenceMomentSum w i+sequenceMomentSum v i := by
  unfold sequenceMomentSum
  rw [sumN_add']

theorem sequenceMomentSum_zero (i : Nat) : sequenceMomentSum (fun _ => 0) i = 0 := by
  simp [sequenceMomentSum,sumN_const]

/-- Polynomial domination by an arbitrary fixed multiplicative constant.
This removes the normalization w(t)<=t^k, which is inconvenient for integer
numerators of rational approximations to real weights. -/
theorem sequenceScaledWeightMoment_cauchy (w : Nat → Nat) (k C : Nat)
    (hw : ∀ t, w t ≤ C*t^k) (h : PointwiseGapPowerBound) : FrequencyCauchy (sequenceMomentSum w) := by
  induction C generalizing w with
  | zero =>
    have hz : w = fun _ => 0 := by
      funext t
      have hh := hw t
      simp at hh
      exact hh
    subst w
    have he : sequenceMomentSum (fun _ => 0) = fun _ => 0 := funext sequenceMomentSum_zero
    rw [he]
    exact frequencyCauchy_zero
  | succ C ih =>
    let a : Nat → Nat := fun t => min (w t) (t^k)
    let b : Nat → Nat := fun t => w t-t^k
    have ha (t : Nat) : a t ≤ t^k := Nat.min_le_right _ _
    have hb (t : Nat) : b t ≤ C*t^k := by
      have hh := hw t
      rw [Nat.succ_mul] at hh
      dsimp [b]
      omega
    have he : w = fun t => a t+b t := by
      funext t
      dsimp [a,b]
      by_cases hh : w t ≤ t^k
      · rw [Nat.min_eq_left hh, Nat.sub_eq_zero_of_le hh,Nat.add_zero]
      · rw [Nat.min_eq_right (by omega)]
        omega
    have hc := frequencyCauchy_add (sequenceMomentSum a) (sequenceMomentSum b)
      (sequenceWeightedMoment_cauchy a k ha h) (ih b hb)
    have he' : sequenceMomentSum w = fun i => sequenceMomentSum a i+sequenceMomentSum b i := by
      funext i
      calc
        sequenceMomentSum w i = sequenceMomentSum (fun t => a t+b t) i := congrArg (fun v => sequenceMomentSum v i) he
        _ = _ := sequenceMomentSum_add a b i
    rwa [he']

/-- A rational weight function w(t)/q, with polynomially bounded numerator,
obeys the Cauchy criterion for averages with denominator q*i.  The result
uses no real or rational library and keeps every denominator explicit. -/
theorem sequenceRationalWeightMoment_cauchy (w : Nat → Nat) (q k C : Nat)
    (hq : 0 < q) (hw : ∀ t, w t ≤ C*t^k) (h : PointwiseGapPowerBound) :
    ∀ d : Nat, 0 < d → ∃ X : Nat, 0 < X ∧ ∀ i j, X ≤ i → X ≤ j →
      d*(sequenceMomentSum w i*(q*j)) ≤ d*(sequenceMomentSum w j*(q*i))+(q*i)*(q*j) ∧
      d*(sequenceMomentSum w j*(q*i)) ≤ d*(sequenceMomentSum w i*(q*j))+(q*i)*(q*j) := by
  intro d hd
  obtain ⟨X,hX,hc⟩ := sequenceScaledWeightMoment_cauchy w k C hw h d hd
  refine ⟨X,hX,?_⟩
  intro i j hi hj
  have hh := hc i j hi hj
  have hq1 : 1 ≤ q := by omega
  have aux (a b i j : Nat) (hab : d*(a*j) ≤ d*(b*i)+i*j) :
      d*(a*(q*j)) ≤ d*(b*(q*i))+(q*i)*(q*j) := by
    have hmul := Nat.mul_le_mul_left q hab
    rw [Nat.mul_add] at hmul
    have h1 : d*(a*(q*j)) ≤ d*(b*(q*i))+q*(i*j) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul
    have h2 : q*(i*j) ≤ (q*i)*(q*j) := by
      calc
        q*(i*j) = (q*i)*j := by ac_rfl
        _ ≤ (q*i)*(q*j) := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right j hq1)
    exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)
  exact ⟨aux _ _ _ _ hh.1,by simpa only [Nat.mul_comm (q*j) (q*i),Nat.mul_comm j i] using aux (sequenceMomentSum w j) (sequenceMomentSum w i) j i (by simpa only [Nat.mul_comm j i] using hh.2)⟩

#print axioms frequencyCauchy_add
#print axioms frequencyCauchy_zero
#print axioms sequenceMomentSum_add
#print axioms sequenceMomentSum_zero
#print axioms sequenceScaledWeightMoment_cauchy
#print axioms sequenceRationalWeightMoment_cauchy
end JSP146.AgentB.Analysis
