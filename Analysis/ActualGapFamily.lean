module

public import Analysis.LowCutoffTail

@[expose] public section
namespace JSP146.AgentB.Analysis

abbrev GapPair := Nat × Nat

def validGap (T x : Nat) (g : GapPair) : Prop :=
  0 < g.1 ∧ T ≤ g.2 ∧ g.2 < 2*T ∧ g.1+g.2 ≤ x ∧ exactGapIndicator trueSquarefree g.1 g.2 = true

theorem gap_left_squarefree (n t : Nat) (h : exactGapIndicator trueSquarefree n t = true) :
    trueSquarefree n = true := by
  simp only [exactGapIndicator,Bool.and_eq_true] at h
  exact h.1.1

theorem gap_right_squarefree (n t : Nat) (h : exactGapIndicator trueSquarefree n t = true) :
    trueSquarefree (n+t) = true := by
  simp only [exactGapIndicator,Bool.and_eq_true] at h
  exact h.1.2

theorem gap_interior_false (n t a : Nat) (h : exactGapIndicator trueSquarefree n t = true)
    (hlo : n < a) (hhi : a < n+t) : trueSquarefree a = false := by
  have hh := actual_gap_interior_not_squarefree n t (a-n-1) h (by omega)
  have he : n+(a-n-1)+1 = a := by omega
  rwa [he] at hh

theorem validGap_same_start (T x : Nat) (g h : GapPair) (hg : validGap T x g)
    (hh : validGap T x h) (he : g.1 = h.1) : g = h := by
  have hg' := hg.2.2.2.2
  have hh' := hh.2.2.2.2
  apply Prod.ext he
  by_cases h₁ : g.2 = h.2
  · exact h₁
  · by_cases h₂ : g.2 < h.2
    · have hf := gap_interior_false h.1 h.2 (g.1+g.2) hh' (by have h := hg.2.1; have j := hg.2.2.1; omega) (by omega)
      rw [gap_right_squarefree _ _ hg'] at hf
      contradiction
    · have hf := gap_interior_false g.1 g.2 (h.1+h.2) hg' (by have h := hh.2.1; have j := hh.2.2.1; omega) (by omega)
      rw [gap_right_squarefree _ _ hh'] at hf
      contradiction

theorem validGap_ordered (T x : Nat) (g h : GapPair) (hg : validGap T x g)
    (hh : validGap T x h) (he : g.1 < h.1) : g.1+g.2 ≤ h.1 := by
  by_cases hle : g.1+g.2 ≤ h.1
  · exact hle
  · have hf := gap_interior_false g.1 g.2 h.1 hg.2.2.2.2 he (by omega)
    rw [gap_left_squarefree _ _ hh.2.2.2.2] at hf
    contradiction

theorem validGap_disjoint (T x : Nat) (g h : GapPair) (hg : validGap T x g)
    (hh : validGap T x h) (hne : g ≠ h) (a : Nat)
    (hga : g.1 < a ∧ a < g.1+g.2) (hha : h.1 < a ∧ a < h.1+h.2) : False := by
  by_cases he : g.1 = h.1
  · exact hne (validGap_same_start T x g h hg hh he)
  · by_cases hlt : g.1 < h.1
    · have ho := validGap_ordered T x g h hg hh hlt
      omega
    · have ho := validGap_ordered T x h g hh hg (by omega)
      omega

/-- The high cutoff is not prime when T>=2 and A>=2, so inclusive large
classification can feed the strict-tail estimate. -/
theorem not_corePrime_pow (T A : Nat) (hT : 2 ≤ T) (hA : 2 ≤ A) : ¬ CorePrime (T^A) := by
  intro hp
  have ht : T ∣ T^A := by
    cases A with
    | zero => omega
    | succ a => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  rcases hp.2 T ht with he | he
  · omega
  · have hp2 : T^2 ≤ T^A := Nat.pow_le_pow_right (by omega) hA
    have hm := Nat.mul_le_mul_left T hT
    rw [Nat.pow_two] at hp2
    omega

noncomputable def mediumList (T A : Nat) (g : GapPair) : List Nat :=
  ((List.range (g.2-1)).filter (fun j => mediumPosition (T/100) (T^A) (g.1+j+1))).map
    (fun j => g.1+j+1)

noncomputable def largeList (T A : Nat) (g : GapPair) : List Nat :=
  ((List.range (g.2-1)).filter (fun j => largePosition (T^A) (g.1+j+1))).map
    (fun j => g.1+j)

theorem mediumList_mem (T A : Nat) (g : GapPair) (a : Nat) (ha : a ∈ mediumList T A g) :
    g.1 < a ∧ a < g.1+g.2 ∧ ∃ p, CorePrime p ∧ T/100 < p ∧ p < T^A ∧ p*p ∣ a := by
  classical
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,hp⟩ := List.mem_filter.mp hj
  have hj' := List.mem_range.mp hj
  exact ⟨by omega,by omega,of_decide_eq_true hp⟩

theorem largeList_mem (T A : Nat) (g : GapPair) (a : Nat) (ha : a ∈ largeList T A g) :
    g.1 < a+1 ∧ a+1 < g.1+g.2 ∧ ∃ p, CorePrime p ∧ T^A ≤ p ∧ p*p ∣ a+1 := by
  classical
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,hp⟩ := List.mem_filter.mp hj
  have hj' := List.mem_range.mp hj
  exact ⟨by omega,by omega,of_decide_eq_true hp⟩

theorem mediumList_nodup (T A : Nat) (g : GapPair) : (mediumList T A g).Nodup := by
  classical
  apply nodup_map_of_inj_on
  · exact List.Pairwise.sublist List.filter_sublist List.nodup_range
  · intro a ha b hb he; omega

theorem largeList_nodup (T A : Nat) (g : GapPair) : (largeList T A g).Nodup := by
  classical
  apply nodup_map_of_inj_on
  · exact List.Pairwise.sublist List.filter_sublist List.nodup_range
  · intro a ha b hb he; omega

theorem actual_gap_list_classification (T A x : Nat) (g : GapPair) (hT : 200 ≤ T) (hg : validGap T x g) :
    T ≤ 10*(mediumList T A g).length ∨ T ≤ 10*(largeList T A g).length := by
  have h := actual_gap_classification T g.1 g.2 (T^A) hT hg.2.1 hg.2.2.2.2
  simpa [mediumList,largeList,List.countP_eq_length_filter] using h

#print axioms validGap_same_start
#print axioms validGap_ordered
#print axioms validGap_disjoint
#print axioms not_corePrime_pow
#print axioms actual_gap_list_classification
end JSP146.AgentB.Analysis
