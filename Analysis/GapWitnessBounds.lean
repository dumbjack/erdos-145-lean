module

public import Analysis.DistinctWords
public import Analysis.IntervalModuliTail
public import Analysis.GranvilleTailAssembly

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- No two distinct lists in a family share a position. -/
def DisjointLists (gs : List (List Nat)) : Prop :=
  ∀ g ∈ gs, ∀ h ∈ gs, g ≠ h → ∀ a ∈ g, a ∉ h

def goodWitnesses (k : Nat) (gs : List (List Nat)) (p : Nat → Nat) : List (TupleWitness k) :=
  gs.flatMap fun g => (distinctWords g (k+1)).map fun m => (m, fun i => p (m i))

theorem goodWitnesses_nodup (k : Nat) (gs : List (List Nat)) (p : Nat → Nat)
    (hn : gs.Nodup) (hg : ∀ g ∈ gs, g.Nodup) (hd : DisjointLists gs) :
    (goodWitnesses k gs p).Nodup := by
  unfold goodWitnesses
  apply nodup_flatMap_of_disjoint _ _ hn
  · intro g hgm
    apply nodup_map_of_inj_on _ _ (distinctWords_nodup g (k+1) (hg g hgm))
    intro a ha b hb e
    exact congrArg Prod.fst e
  · intro g hgm h hhm hne w hw hw'
    obtain ⟨m,hm,he⟩ := List.mem_map.mp hw
    obtain ⟨n,hmem,he'⟩ := List.mem_map.mp hw'
    have eq : m = n := congrArg Prod.fst (he.trans he'.symm)
    have hmg := (distinctWords_valid g (k+1) m (hg g hgm) hm).1 0
    have hnh := (distinctWords_valid h (k+1) n (hg h hhm) hmem).1 0
    exact hd g hgm h hhm hne (m 0) hmg (eq.symm ▸ hnh)

theorem goodWitnesses_lower (T k : Nat) (gs : List (List Nat)) (p : Nat → Nat)
    (hT : 4*(k+1) ≤ T) (hsize : ∀ g ∈ gs, T/2 ≤ g.length) :
    (T/4)^(k+1) * gs.length ≤ (goodWitnesses k gs p).length := by
  simp only [goodWitnesses, List.length_flatMap, List.length_map]
  change (T/4)^(k+1)*gs.length ≤ sumN gs (fun g => (distinctWords g (k+1)).length)
  rw [Nat.mul_comm ((T/4)^(k+1)), ← sumN_const]
  exact sumN_mono _ _ _ (fun g hg => good_gap_tuple_count g T (k+1) hT (hsize g hg))

theorem goodWitnesses_scaled_le (T A k x : Nat) (gs : List (List Nat)) (p : Nat → Nat)
    (hT : 1 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x)
    (hn : gs.Nodup) (hg : ∀ g ∈ gs, g.Nodup) (hd : DisjointLists gs)
    (hspan : ∀ g ∈ gs, ∃ L, ∀ a ∈ g, L ≤ a ∧ a < L+2*T)
    (hx : ∀ g ∈ gs, ∀ a ∈ g, a < x)
    (hp : ∀ g ∈ gs, ∀ a ∈ g, CorePrime (p a) ∧ 2*T < p a ∧ p a < T^A ∧ p a^2 ∣ a) :
    T * (goodWitnesses k gs p).length ≤ 2^k*x := by
  apply actual_witnesses_scaled_le T A k x (T^A) _ hT hB hTx (goodWitnesses_nodup k gs p hn hg hd)
  intro w hw
  obtain ⟨g,hgm,hw'⟩ := List.mem_flatMap.mp hw
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw'
  have hv := distinctWords_valid g (k+1) m (hg g hgm) hm
  obtain ⟨L,hL⟩ := hspan g hgm
  exact ⟨L, fun i => hL _ (hv.1 i), hx g hgm _ (hv.1 0), hv.2,
    fun i => (hp g hgm _ (hv.1 i)).1,
    fun i => (hp g hgm _ (hv.1 i)).2.1,
    fun i => (hp g hgm _ (hv.1 i)).2.2.1,
    fun i => by
      change p (m i) ≤ 2*T+T^A
      have hh := (hp g hgm _ (hv.1 i)).2.2.1
      omega,
    fun i => (hp g hgm _ (hv.1 i)).2.2.2⟩

/-- Each bad list contains distinct positive-position indices m (actual
integer m+1) with a divisor square above T^A. Disjoint lists prevent double
counting. No aggregate bad-count hypothesis is needed. -/
theorem badWitnesses_bounds (T A x N : Nat) (bs : List (List Nat))
    (hT : 1 ≤ T) (hA : 1 ≤ A) (hTx : T^(2*A*(A+1)) < x)
    (hN : N*N ≤ x) (hroot : x < (N+1)*(N+1))
    (hn : bs.Nodup) (hg : ∀ g ∈ bs, g.Nodup) (hd : DisjointLists bs)
    (hsize : ∀ g ∈ bs, T ≤ 10*g.length)
    (hw : ∀ g ∈ bs, ∀ m ∈ g, m < x ∧ ∃ p, T^A < p ∧ p*p ∣ m+1) :
    ∃ W, T*bs.length ≤ 10*W ∧ T^A*W ≤ 2*x := by
  let W := (bs.flatMap id).length
  refine ⟨W, ?_, ?_⟩
  · have hh : T*bs.length ≤ 10*sumN bs List.length := by
      rw [Nat.mul_comm T, ← sumN_const, ← sumN_mul]
      exact sumN_mono _ _ _ hsize
    simpa [W, List.length_flatMap, sumN] using hh
  · let bad : Nat → Bool := fun m => ([0] : List Nat).any (fun a =>
        (intervalModuli (T^A) (N-T^A)).any (fun p => decide (p*p ∣ m+1+a)))
    have hnd : (bs.flatMap id).Nodup := nodup_flatMap_of_disjoint bs id hn hg hd
    have hsub : ∀ m ∈ bs.flatMap id, m ∈ (List.range x).filter bad := by
      intro m hm
      obtain ⟨g,hgm,hmem⟩ := List.mem_flatMap.mp hm
      have hh := hw g hgm m hmem
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hh.1, ?_⟩
      have hh' := shifted_square_divisor_implies_interval_any m 0 x 0 (T^A) N hh.1 (by omega) (by omega)
        (by simpa using hh.2)
      simpa [bad] using hh'
    have hle := nodup_length_le_of_mem _ _ hnd hsub
    rw [← List.countP_eq_length_filter] at hle
    have htail := dyadic_shifted_square_union_scaled_le [0] T A x N hT hA hTx hN hroot
    have ht : T^A*(List.range x).countP bad ≤ 2*x := by simpa [bad] using htail
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) ht

/-- H2 arithmetic assembly for genuinely enumerated disjoint good and bad
witness lists. The remaining mathematical interface is the local gap
classification producing these lists and prime assignments. -/
theorem gapWitness_tail (T A k x N : Nat) (gs bs : List (List Nat)) (p : Nat → Nat)
    (hT : 4*(k+1) ≤ T) (hA : 1 ≤ A) (hAB : A ≤ k+1) (hB : k+1 ≤ A+1)
    (hTx : T^(2*A*(A+1)) < x) (hN : N*N ≤ x) (hroot : x < (N+1)*(N+1))
    (hgn : gs.Nodup) (hgg : ∀ g ∈ gs, g.Nodup) (hgd : DisjointLists gs)
    (hgsize : ∀ g ∈ gs, T/2 ≤ g.length)
    (hspan : ∀ g ∈ gs, ∃ L, ∀ a ∈ g, L ≤ a ∧ a < L+2*T)
    (hx : ∀ g ∈ gs, ∀ a ∈ g, a < x)
    (hp : ∀ g ∈ gs, ∀ a ∈ g, CorePrime (p a) ∧ 2*T < p a ∧ p a < T^A ∧ p a^2 ∣ a)
    (hbn : bs.Nodup) (hbg : ∀ g ∈ bs, g.Nodup) (hbd : DisjointLists bs)
    (hbsize : ∀ g ∈ bs, T ≤ 10*g.length)
    (hbw : ∀ g ∈ bs, ∀ m ∈ g, m < x ∧ ∃ q, T^A < q ∧ q*q ∣ m+1) :
    T^(A+1)*(gs.length+bs.length) ≤ (10*(2+2^k)+7^(k+1)*(2+2^k))*x := by
  obtain ⟨W,hbw',hW⟩ := badWitnesses_bounds T A x N bs (by omega) hA hTx hN hroot hbn hbg hbd hbsize hbw
  have hU := goodWitnesses_scaled_le T A k x gs p (by omega) hB hTx hgn hgg hgd hspan hx hp
  apply granville_tail_assembly T A (k+1) x (2+2^k) gs.length bs.length W (goodWitnesses k gs p).length
    (by omega) hAB hbw' _ (goodWitnesses_lower T k gs p hT hgsize) _
  · exact Nat.le_trans hW (Nat.mul_le_mul_right x (Nat.le_add_right 2 (2^k)))
  · exact Nat.le_trans hU (Nat.mul_le_mul_right x (Nat.le_add_left (2^k) 2))

#print axioms goodWitnesses_nodup
#print axioms goodWitnesses_lower
#print axioms goodWitnesses_scaled_le
#print axioms badWitnesses_bounds
#print axioms gapWitness_tail
end JSP146.AgentB.Analysis
