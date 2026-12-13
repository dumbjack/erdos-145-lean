module

public import Analysis.ActualDyadicTail

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- The original counting convention: positive starts <= x and lengths in
[T,2T), allowing the right endpoint to exceed x. -/
noncomputable def dyadicStartGaps (T x : Nat) : List GapPair := by
  classical
  exact ((List.range (2*T)).flatMap (fun t => ((List.range x).filter
    (fun n => exactGapIndicator trueSquarefree (n+1) t)).map (fun n => (n+1,t)))).filter
    (fun g => decide (T ≤ g.2))

theorem dyadicStartGaps_mem (T x : Nat) (g : GapPair) :
    g ∈ dyadicStartGaps T x ↔ 0 < g.1 ∧ g.1 ≤ x ∧ T ≤ g.2 ∧ g.2 < 2*T ∧
      exactGapIndicator trueSquarefree g.1 g.2 = true := by
  classical
  unfold dyadicStartGaps
  simp only [List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t,ht,n,⟨hn,hg⟩,rfl⟩,hT⟩
    exact ⟨by omega,by omega,hT,ht,hg⟩
  · rintro ⟨hp,hx,hT,ht,hg⟩
    refine ⟨⟨g.2,ht,g.1-1,⟨by omega,?_⟩,?_⟩,hT⟩
    · have he : g.1-1+1 = g.1 := by omega
      rwa [he]
    · apply Prod.ext
      · omega
      · rfl

theorem dyadicStartGaps_nodup (T x : Nat) : (dyadicStartGaps T x).Nodup := by
  classical
  unfold dyadicStartGaps
  apply List.Pairwise.sublist List.filter_sublist
  apply nodup_flatMap_of_disjoint _ _ List.nodup_range
  · intro t ht
    apply nodup_map_of_inj_on
    · exact List.Pairwise.sublist List.filter_sublist List.nodup_range
    · intro a ha b hb he
      have hh := congrArg Prod.fst he
      simp at hh
      omega
  · intro t ht u hu hne g hg hu'
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hg
    obtain ⟨b,hb,he'⟩ := List.mem_map.mp hu'
    exact hne (congrArg Prod.snd (he.trans he'.symm))

theorem dyadicStartGaps_valid (T x : Nat) (g : GapPair) (hg : g ∈ dyadicStartGaps T x) :
    validGap T (x+2*T) g := by
  obtain ⟨hp,hx,hT,ht,he⟩ := (dyadicStartGaps_mem T x g).1 hg
  exact ⟨hp,hT,ht,by omega,he⟩

theorem dyadicStartGaps_length_le (T x : Nat) : (dyadicStartGaps T x).length ≤ x := by
  have hn := nodup_map_of_inj_on (dyadicStartGaps T x) (fun g => g.1-1) (dyadicStartGaps_nodup T x) (by
    intro g hg h hh he
    have hg' := (dyadicStartGaps_mem T x g).1 hg
    have hh' := (dyadicStartGaps_mem T x h).1 hh
    change g.1-1 = h.1-1 at he
    exact validGap_same_start T (x+2*T) g h (dyadicStartGaps_valid T x g hg)
      (dyadicStartGaps_valid T x h hh) (by omega))
  have hsub : ∀ a ∈ (dyadicStartGaps T x).map (fun g => g.1-1), a ∈ List.range x := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    have hh := (dyadicStartGaps_mem T x g).1 hg
    exact List.mem_range.mpr (by omega)
  have h := nodup_length_le_of_mem _ _ hn hsub
  simpa using h

theorem dyadicStartGaps_count_eq (T x : Nat) : (dyadicStartGaps T x).length =
    sumN ((List.range (2*T)).filter (fun t => decide (T ≤ t))) (fun t => trueGapCount x t) := by
  classical
  unfold dyadicStartGaps
  have h (ts : List Nat) : ((ts.flatMap (fun t => ((List.range x).filter
      (fun n => exactGapIndicator trueSquarefree (n+1) t)).map (fun n => (n+1,t)))).filter
      (fun g => decide (T ≤ g.2))).length =
      sumN (ts.filter (fun t => decide (T ≤ t))) (fun t => trueGapCount x t) := by
    induction ts with
    | nil => simp [sumN]
    | cons t ts ih =>
      simp only [List.flatMap_cons,List.filter_append,List.length_append]
      rw [ih]
      by_cases ht : T ≤ t
      · have he : (((List.range x).filter (fun n => exactGapIndicator trueSquarefree (n+1) t)).map
            (fun n => (n+1,t))).filter (fun g => decide (T ≤ g.2)) =
            ((List.range x).filter (fun n => exactGapIndicator trueSquarefree (n+1) t)).map (fun n => (n+1,t)) := by
          apply List.filter_eq_self.mpr
          intro g hg
          obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hg
          exact decide_eq_true ht
        rw [he]
        simp [ht,sumN,trueGapCount,List.countP_eq_length_filter]
      · have he : (((List.range x).filter (fun n => exactGapIndicator trueSquarefree (n+1) t)).map
            (fun n => (n+1,t))).filter (fun g => decide (T ≤ g.2)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro g hg
          obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hg
          simp [ht]
        rw [he]
        simp [ht,sumN]
  exact h _

def dyadicConstant (A : Nat) : Nat :=
  (40000+20*A)^(A+1) + 2*(10*(2+400*800^(A-1))+39^A*(2+400*800^(A-1)))

/-- Uniform H2 bound in the original start-count convention, including small
T and intervals crossing x. All constants depend only on the exponent A. -/
theorem trueGap_dyadic_tail (T A x : Nat) (hT : 1 ≤ T) (hA : 2 ≤ A)
    (hTx : T^(2*A*(A+1)) < x) :
    T^(A+1)*sumN ((List.range (2*T)).filter (fun t => decide (T ≤ t))) (fun t => trueGapCount x t)
       ≤ dyadicConstant A*x := by
  rw [← dyadicStartGaps_count_eq]
  by_cases hsmall : T ≤ 40000+20*A
  · have hpow := Nat.pow_le_pow_left hsmall (A+1)
    have hlen := dyadicStartGaps_length_le T x
    exact Nat.le_trans (Nat.mul_le_mul hpow hlen) (Nat.mul_le_mul_right x (Nat.le_add_right _ _))
  · let k := A-1
    have hk : k+1 = A := by dsimp [k]; omega
    have hlarge : 40000 ≤ T := by omega
    have hwidth : 2*T ≤ x := by
      have hexp : 2 ≤ 2*A*(A+1) := by
        have h := Nat.mul_le_mul (show 2 ≤ 2*A by omega) (show 1 ≤ A+1 by omega)
        simpa using h
      have hh := Nat.pow_le_pow_right (show 0 < T by omega) hexp
      have hm := Nat.mul_le_mul_left T (show 2 ≤ T by omega)
      rw [Nat.pow_two] at hh
      omega
    have hh := actual_gap_family_dyadic_tail T A k (x+2*T) (dyadicStartGaps T x)
      (by rw [hk]; omega) hlarge hA (by omega) (by omega) (by omega)
      (dyadicStartGaps_nodup T x) (dyadicStartGaps_valid T x)
    rw [hk] at hh
    calc
      T^(A+1)*(dyadicStartGaps T x).length ≤
          (10*(2+400*800^k)+39^A*(2+400*800^k))*(x+2*T) := hh
      _ ≤ (10*(2+400*800^k)+39^A*(2+400*800^k))*(2*x) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(10*(2+400*800^k)+39^A*(2+400*800^k))*x := by ac_rfl
      _ ≤ dyadicConstant A*x := by
        apply Nat.mul_le_mul_right
        exact Nat.le_add_left _ _

#print axioms dyadicStartGaps_mem
#print axioms dyadicStartGaps_nodup
#print axioms dyadicStartGaps_length_le
#print axioms dyadicStartGaps_count_eq
#print axioms trueGap_dyadic_tail
end JSP146.AgentB.Analysis
