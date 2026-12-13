module

public import Analysis.DyadicGapCount
public import Analysis.GapDensityCauchy

@[expose] public section
namespace JSP146.AgentB.Analysis

def gapBand (T : Nat) : List Nat := (List.range (2*T)).filter (fun t => decide (T ≤ t))

noncomputable def weightedBand (w : Nat → Nat) (x T : Nat) : Nat :=
  sumN (gapBand T) (fun t => w t * trueGapCount x t)

def momentConstant (A k : Nat) : Nat := 2^k * dyadicConstant A

/-- Even when the dyadic range condition fails, a band with no actual gaps
has zero mass. Thus only a support-wise maximum-gap hypothesis is needed. -/
theorem weightedBand_scaled (w : Nat → Nat) (x T A k : Nat)
    (hT : 1 ≤ T) (hA : 2 ≤ A) (hk : k ≤ A)
    (hw : ∀ t, w t ≤ t^k)
    (hmax : ∀ t, T ≤ t → t < 2*T → trueGapCount x t ≠ 0 → t^(2*A*(A+1)) < x) :
    T * weightedBand w x T ≤ momentConstant A k * x := by
  classical
  by_cases hr : T^(2*A*(A+1)) < x
  · have h := trueGap_dyadic_tail T A x hT hA hr
    have hm : ∀ t ∈ gapBand T, w t * trueGapCount x t ≤
        (2^k*T^k)*trueGapCount x t := by
      intro t ht
      have ht' := List.mem_range.mp (List.mem_filter.mp ht).1
      have hp := Nat.pow_le_pow_left (Nat.le_of_lt ht') k
      rw [Nat.mul_pow] at hp
      exact Nat.mul_le_mul_right _ (Nat.le_trans (hw t) hp)
    have hsum := sumN_mono (gapBand T) _ _ hm
    rw [sumN_mul] at hsum
    have hpow : T^k ≤ T^A := Nat.pow_le_pow_right (by omega) hk
    unfold weightedBand momentConstant
    calc
      T * sumN (gapBand T) (fun t => w t * trueGapCount x t) ≤ T*((2^k*T^k)*sumN (gapBand T) (fun t => trueGapCount x t)) := Nat.mul_le_mul_left _ hsum
      _ ≤ T*((2^k*T^A)*sumN (gapBand T) (fun t => trueGapCount x t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
      _ = 2^k*(T^(A+1)*sumN (gapBand T) (fun t => trueGapCount x t)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2^k*(dyadicConstant A*x) := Nat.mul_le_mul_left _ h
      _ = (2^k*dyadicConstant A)*x := by ac_rfl
  · have hz : ∀ t ∈ gapBand T, trueGapCount x t = 0 := by
      intro t ht
      have hlo : T ≤ t := of_decide_eq_true (List.mem_filter.mp ht).2
      have hhi : t < 2*T := List.mem_range.mp (List.mem_filter.mp ht).1
      by_cases hn : trueGapCount x t = 0
      · exact hn
      · 
        have hx := hmax t hlo hhi hn
        exact False.elim (hr (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hlo _) hx))
    have hm := sumN_mono (gapBand T) (fun t => w t * trueGapCount x t) (fun _ => 0) (by
      intro t ht; simp [hz t ht])
    rw [sumN_const, Nat.mul_zero] at hm
    have he : weightedBand w x T = 0 := by exact Nat.eq_zero_of_le_zero hm
    simp [he]

noncomputable def dyadicWeightedTail (w : Nat → Nat) (x R : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weightedBand w x R + dyadicWeightedTail w x (2*R) n

/-- Exact integer geometric-series bound, uniform in the number of bands. -/
theorem dyadicWeightedTail_scaled (w : Nat → Nat) (x R A k n : Nat)
    (hR : 1 ≤ R) (hA : 2 ≤ A) (hk : k ≤ A)
    (hw : ∀ t, w t ≤ t^k)
    (hmax : ∀ t, 0 < t → trueGapCount x t ≠ 0 → t^(2*A*(A+1)) < x) :
    R * dyadicWeightedTail w x R n ≤ 2 * momentConstant A k * x := by
  induction n generalizing R with
  | zero => simp [dyadicWeightedTail]
  | succ n ih =>
    have hb := weightedBand_scaled w x R A k hR hA hk hw (fun t ht _ hne => hmax t (by omega) hne)
    have ht := ih (2*R) (by omega)
    rw [Nat.mul_assoc] at ht
    have ht' : R * dyadicWeightedTail w x (2*R) n ≤ momentConstant A k*x := by
      rw [Nat.mul_assoc] at ht
      omega
    simp only [dyadicWeightedTail, Nat.mul_add]
    rw [Nat.mul_assoc]
    omega


theorem gapBand_eq_shifted (T : Nat) : gapBand T = (List.range T).map (fun j => T+j) := by
  unfold gapBand
  rw [show 2*T = T+T by omega, List.range_add, List.filter_append]
  have h0 : (List.range T).filter (fun t => decide (T ≤ t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    have hh := List.mem_range.mp ht
    simp [show ¬ T ≤ t by omega]
  rw [h0, List.nil_append]
  apply List.filter_eq_self.mpr
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp

noncomputable def windowMass (w : Nat → Nat) (x R L : Nat) : Nat :=
  sumN (List.range L) (fun j => w (R+j)*trueGapCount x (R+j))

theorem weightedBand_eq_window (w : Nat → Nat) (x R : Nat) : weightedBand w x R = windowMass w x R R := by
  unfold weightedBand windowMass
  rw [gapBand_eq_shifted, sumN_map]

theorem windowMass_add (w : Nat → Nat) (x R a b : Nat) :
    windowMass w x R (a+b) = windowMass w x R a + windowMass w x (R+a) b := by
  unfold windowMass
  rw [List.range_add, sumN_append, sumN_map]
  simp only [Nat.add_assoc]

theorem windowMass_mono (w : Nat → Nat) (x R a b : Nat) (h : a ≤ b) :
    windowMass w x R a ≤ windowMass w x R b := by
  rw [← Nat.add_sub_of_le h, windowMass_add]
  omega

def dyadicLength (R : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => R + dyadicLength (2*R) n

theorem dyadicLength_ge (R n : Nat) (hR : 1 ≤ R) : n ≤ dyadicLength R n := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    have h := ih (2*R) (by omega)
    simp only [dyadicLength]
    omega

theorem dyadicWeightedTail_eq_window (w : Nat → Nat) (x R n : Nat) :
    dyadicWeightedTail w x R n = windowMass w x R (dyadicLength R n) := by
  induction n generalizing R with
  | zero => simp [dyadicWeightedTail, dyadicLength, windowMass, sumN]
  | succ n ih =>
    simp only [dyadicWeightedTail, dyadicLength, weightedBand_eq_window, ih, windowMass_add]
    rw [show R+R = 2*R by omega]

/-- Uniform tail bound for the actual consecutive-length weighted sum,
not just sums over a specially chosen family of full dyadic bands. -/
theorem windowMass_tail_scaled (w : Nat → Nat) (x R L A k : Nat)
    (hR : 1 ≤ R) (hA : 2 ≤ A) (hk : k ≤ A) (hw : ∀ t, w t ≤ t^k)
    (hmax : ∀ t, 0 < t → trueGapCount x t ≠ 0 → t^(2*A*(A+1)) < x) :
    R*windowMass w x R L ≤ 2*momentConstant A k*x := by
  have hm := windowMass_mono w x R L (dyadicLength R L) (dyadicLength_ge R L hR)
  rw [← dyadicWeightedTail_eq_window] at hm
  exact Nat.le_trans (Nat.mul_le_mul_left R hm) (dyadicWeightedTail_scaled w x R A k L hR hA hk hw hmax)

#print axioms weightedBand_scaled
#print axioms dyadicWeightedTail_scaled
#print axioms gapBand_eq_shifted
#print axioms weightedBand_eq_window
#print axioms windowMass_add
#print axioms windowMass_mono
#print axioms dyadicLength_ge
#print axioms dyadicWeightedTail_eq_window
#print axioms windowMass_tail_scaled
end JSP146.AgentB.Analysis
