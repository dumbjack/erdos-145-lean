module

public import Analysis.MaximumGapBridge
public import Analysis.SquarefreeSuccessor

@[expose] public section
namespace JSP146.AgentB.Analysis

theorem sumN_cons' (a : α) (l : List α) (f : α → Nat) :
    sumN (a::l) f = f a + sumN l f := rfl

theorem sumN_add' (l : List α) (f g : α → Nat) :
    sumN l (fun a => f a+g a) = sumN l f+sumN l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumN_cons',ih]; ac_rfl

theorem sumN_swap' (l : List α) (m : List β) (f : α → β → Nat) :
    sumN l (fun a => sumN m (f a)) = sumN m (fun b => sumN l (fun a => f a b)) := by
  induction l with
  | nil => change 0 = sumN m (fun _ => 0); rw [sumN_const,Nat.mul_zero]
  | cons a l ih =>
    simp only [sumN_cons',ih]
    rw [sumN_add']

theorem sumN_countP_weight (l : List α) (p : α → Bool) (w : Nat) :
    w*l.countP p = sumN l (fun a => if p a then w else 0) := by
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    simp only [List.countP_cons,sumN_cons']
    cases h : p a <;> simp [h,Nat.mul_add,ih,Nat.add_comm]

theorem sumN_single_hit (l : List Nat) (v : Nat) (w : Nat → Nat) (hn : l.Nodup) :
    sumN l (fun j => if j=v then w j else 0) = if v ∈ l then w v else 0 := by
  classical
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    have h := List.nodup_cons.mp hn
    rw [sumN_cons',ih h.2]
    by_cases he : a=v
    · subst a; simp [h.1]
    · simp [he,Ne.symm he]

noncomputable def startMomentSum (w : Nat → Nat) (x : Nat) : Nat :=
  sumN (List.range x) (fun m => if trueSquarefree (m+1) then w (nextSquarefree (m+1)-(m+1)) else 0)

/-- Reindex the exact-gap histogram by actual squarefree starting points.
No gap with length outside the cutoff may be present. -/
theorem moment_eq_startMoment (w : Nat → Nat) (x L : Nat)
    (hcover : ∀ n, 0 < n → n ≤ x → trueSquarefree n = true → nextSquarefree n-n ≤ L) :
    windowMass w x 1 L = startMomentSum w x := by
  classical
  unfold windowMass startMomentSum
  have hrew : ∀ j, w (1+j)*trueGapCount x (1+j) =
      sumN (List.range x) (fun m => if exactGapIndicator trueSquarefree (m+1) (1+j) then w (1+j) else 0) := by
    intro j
    exact sumN_countP_weight _ _ _
  simp only [hrew]
  rw [sumN_swap']
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  have hm' := List.mem_range.mp hm
  let n := m+1
  let t := nextSquarefree n-n
  have ht : 0 < t := by have h := (nextSquarefree_spec n).1; dsimp [t]; omega
  by_cases hn : trueSquarefree n = true
  · have htL := hcover n (by dsimp [n]; omega) (by dsimp [n]; omega) hn
    have he : ∀ j : Nat, exactGapIndicator trueSquarefree n (1+j) = true ↔ j=t-1 := by
      intro j
      rw [exactGap_iff_nextSquarefree n (1+j) (by omega)]
      have ht' : n+t = nextSquarefree n := by dsimp [t]; have h := (nextSquarefree_spec n).1; omega
      simp only [hn,true_and]
      omega
    change sumN (List.range L) (fun j => if exactGapIndicator trueSquarefree n (1+j) then w (1+j) else 0) =
      (if trueSquarefree n then w t else 0)
    simp only [hn,if_true]
    have hf : (fun j => if exactGapIndicator trueSquarefree n (1+j) then w (1+j) else 0) =
        (fun j => if j=t-1 then w (1+j) else 0) := by
      funext j
      by_cases h : j=t-1
      · have hh := (he j).2 h; rw [if_pos hh,if_pos h]
      · have h' : exactGapIndicator trueSquarefree n (1+j) = false := by
          cases hb : exactGapIndicator trueSquarefree n (1+j)
          · rfl
          · exact False.elim (h ((he j).1 hb))
        simp [h,h']
    rw [hf,sumN_single_hit _ _ _ List.nodup_range]
    have hmem : t-1 ∈ List.range L := List.mem_range.mpr (by omega)
    simp [hmem,show 1+(t-1)=t by omega]
  · change sumN (List.range L) (fun j => if exactGapIndicator trueSquarefree n (1+j) then w (1+j) else 0) =
      (if trueSquarefree n then w t else 0)
    have hf : ∀ j, exactGapIndicator trueSquarefree n (1+j) = false := by
      intro j
      cases h : exactGapIndicator trueSquarefree n (1+j)
      · rfl
      · exact False.elim (hn (gap_left_squarefree n (1+j) h))
    simp [hn,hf,sumN_const]

theorem integerMoment_eq_startEventually (w : Nat → Nat) (h : EventualSmallGaps) :
    ∃ X : Nat, 0 < X ∧ ∀ x, X ≤ x → integerMomentSum w x = startMomentSum w x := by
  obtain ⟨X,hX,hz⟩ := positive_gap_count_zero_above_x h
  refine ⟨X,hX,?_⟩
  intro x hx
  unfold integerMomentSum
  apply moment_eq_startMoment
  intro n hn hnx hsf
  let t := nextSquarefree n-n
  have ht : 0 < t := by dsimp [t]; have h := (nextSquarefree_spec n).1; omega
  have he : exactGapIndicator trueSquarefree n t = true :=
    (exactGap_iff_nextSquarefree n t ht).2 ⟨hsf,by dsimp [t]; have h := (nextSquarefree_spec n).1; omega⟩
  by_cases hle : t ≤ x
  · exact hle
  · have hzero := hz x t hx (by omega)
    unfold trueGapCount at hzero
    have hmem : n-1 ∈ List.range x := List.mem_range.mpr (by omega)
    have hno := (List.countP_eq_zero.mp hzero) (n-1) hmem
    have hplus : n-1+1=n := by omega
    rw [hplus] at hno
    exact False.elim (hno he)

/-- The conditional Cauchy criterion now applies directly to sums of true
successor gaps, with no auxiliary truncation in the statement. -/
theorem startPowerMoment_cauchy (k d : Nat) (hd : 0 < d) (h : PointwiseGapPowerBound) :
    ∃ X : Nat, 0 < X ∧ ∀ x z, X ≤ x → X ≤ z →
      d*(startMomentSum (fun t => t^k) x*z) ≤ d*(startMomentSum (fun t => t^k) z*x)+x*z ∧
      d*(startMomentSum (fun t => t^k) z*x) ≤ d*(startMomentSum (fun t => t^k) x*z)+x*z := by
  obtain ⟨X,hX,hc⟩ := integerPowerMoment_cauchy k d hd h
  obtain ⟨Y,hY,he⟩ := integerMoment_eq_startEventually (fun t => t^k) (eventualSmallGaps_of_pointwise h)
  refine ⟨X+Y,by omega,?_⟩
  intro x z hx hz
  have hh := hc x z (by omega) (by omega)
  rw [he x (by omega),he z (by omega)] at hh
  exact hh

#print axioms startPowerMoment_cauchy
#print axioms sumN_cons'
#print axioms sumN_add'
#print axioms sumN_swap'
#print axioms sumN_countP_weight
#print axioms sumN_single_hit
#print axioms moment_eq_startMoment
#print axioms integerMoment_eq_startEventually
end JSP146.AgentB.Analysis
