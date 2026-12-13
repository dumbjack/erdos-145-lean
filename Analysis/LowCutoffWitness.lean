module

public import Analysis.LowCutoffAggregate

@[expose] public section
namespace JSP146.AgentB.Analysis

theorem low_actual_tuple_candidate (T A k L : Nat) (m p : Fin (k+1) → Nat)
    (hT : 40000 ≤ T) (hspan : ∀ i, L ≤ m i ∧ m i < L+2*T)
    (hm : InjectiveOnFin m) (hp : ∀ i, CorePrime (p i))
    (hlarge : ∀ i, T/100 < p i) (hbound : ∀ i, p i < T^A)
    (hdiv : ∀ i, p i^2 ∣ m i) :
    codeCandidate T A k p (fun i => packOffset (m 0) (m i.succ)) (m 0) = true := by
  classical
  have hi := lowCutoff_distinct_primes T L (k+1) m p hT hspan hm hlarge hdiv
  unfold codeCandidate
  apply decide_eq_true
  refine ⟨fun i => ⟨hp i, hbound i⟩, hi, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fullCode, codeSide, codeDist]
    · simp only [fullCode, Fin.cases_succ]
      intro hs
      have h : packOffset (m 0) (m j.succ) / 2 = offsetMagnitude (m 0) (m j.succ) := by
        unfold packOffset
        split <;> omega
      rw [codeDist, h]
      unfold offsetMagnitude
      by_cases hh : m j.succ < m 0
      · simp [hh]
      · have hfalse : belowAnchor (m 0) (m j.succ) = false := by simp [belowAnchor, hh]
        simp [codeSide, packOffset, hfalse] at hs
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [fullCode, codeSide, codeDist, decodeOffset] using hdiv 0
    · change p j.succ ^ 2 ∣ decodeOffset (m 0) (decide (packOffset (m 0) (m j.succ) % 2 = 1)) (packOffset (m 0) (m j.succ) / 2)
      rw [unpackOffset]
      exact hdiv j.succ

noncomputable def lowCodeUniverse (T A k x n : Nat) : List (TupleCode k) :=
  (words (moduli (T/100) n) (k+1)).flatMap fun p =>
    (words (List.range (4*T)) k).flatMap fun o =>
      ((List.range x).filter (codeCandidate T A k p o)).map fun r => (p,o,r)

theorem lowCodeUniverse_length (T A k x n : Nat) :
    (lowCodeUniverse T A k x n).length = lowCodeTotal T A k x n := by
  simp only [lowCodeUniverse, lowCodeTotal, List.length_flatMap, List.length_map, List.countP_eq_length_filter, sumN]

theorem low_actual_tuple_code_mem (T A k x n L : Nat) (w : TupleWitness k)
    (hT : 40000 ≤ T) (hspan : ∀ i, L ≤ w.1 i ∧ w.1 i < L+2*T)
    (hx : w.1 0 < x) (hm : InjectiveOnFin w.1)
    (hp : ∀ i, CorePrime (w.2 i)) (hlarge : ∀ i, T/100 < w.2 i)
    (hbound : ∀ i, w.2 i < T^A) (hmod : ∀ i, w.2 i ≤ T/100+n)
    (hdiv : ∀ i, w.2 i^2 ∣ w.1 i) : encodeTuple w ∈ lowCodeUniverse T A k x n := by
  unfold lowCodeUniverse encodeTuple
  apply List.mem_flatMap.mpr
  refine ⟨w.2, mem_words _ _ _ (fun i => mem_moduli _ _ _ (hlarge i) (hmod i)), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_, actual_offsets_mem L T k w.1 hspan, ?_⟩
  apply List.mem_map.mpr
  refine ⟨w.1 0, List.mem_filter.mpr ⟨List.mem_range.mpr hx, ?_⟩, rfl⟩
  exact low_actual_tuple_candidate T A k L w.1 w.2 hT hspan hm hp hlarge hbound hdiv

/-- Global count for an actual duplicate-free family of witnesses. Each
witness includes its chosen prime assignment. No CRT counting assumption. -/
theorem low_actual_witnesses_scaled_le (T A k x n : Nat) (ws : List (TupleWitness k))
    (hT : 40000 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x)
    (hn : ws.Nodup)
    (hgood : ∀ w ∈ ws, ∃ L, (∀ i, L ≤ w.1 i ∧ w.1 i < L+2*T) ∧
      w.1 0 < x ∧ InjectiveOnFin w.1 ∧ (∀ i, CorePrime (w.2 i)) ∧
      (∀ i, T/100 < w.2 i) ∧ (∀ i, w.2 i < T^A) ∧
      (∀ i, w.2 i ≤ T/100+n) ∧ (∀ i, w.2 i^2 ∣ w.1 i)) :
    T * ws.length ≤ 400*800^k*x := by
  have hn' := nodup_map_of_inj_on ws encodeTuple hn (fun a _ b _ => encodeTuple_injective a b)
  have hs : ∀ c ∈ ws.map encodeTuple, c ∈ lowCodeUniverse T A k x n := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    obtain ⟨L, hspan, hx, hm, hp, hl, hb, hmod, hd⟩ := hgood w hw
    exact low_actual_tuple_code_mem T A k x n L w hT hspan hx hm hp hl hb hmod hd
  have hlen := nodup_length_le_of_mem _ _ hn' hs
  rw [List.length_map, lowCodeUniverse_length] at hlen
  exact Nat.le_trans (Nat.mul_le_mul_left T hlen) (lowCodeTotal_scaled_le T A k x n (by omega) hB hTx)

theorem lowGoodWitnesses_scaled_le (T A k x : Nat) (gs : List (List Nat)) (p : Nat → Nat)
    (hT : 40000 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x)
    (hn : gs.Nodup) (hg : ∀ g ∈ gs, g.Nodup) (hd : DisjointLists gs)
    (hspan : ∀ g ∈ gs, ∃ L, ∀ a ∈ g, L ≤ a ∧ a < L+2*T)
    (hx : ∀ g ∈ gs, ∀ a ∈ g, a < x)
    (hp : ∀ g ∈ gs, ∀ a ∈ g, CorePrime (p a) ∧ T/100 < p a ∧ p a < T^A ∧ p a^2 ∣ a) :
    T * (goodWitnesses k gs p).length ≤ 400*800^k*x := by
  apply low_actual_witnesses_scaled_le T A k x (T^A) _ hT hB hTx (goodWitnesses_nodup k gs p hn hg hd)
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
      change p (m i) ≤ T/100+T^A
      have hh := (hp g hgm _ (hv.1 i)).2.2.1
      omega,
    fun i => (hp g hgm _ (hv.1 i)).2.2.2⟩


#print axioms low_actual_tuple_candidate
#print axioms low_actual_tuple_code_mem
#print axioms low_actual_witnesses_scaled_le
#print axioms lowGoodWitnesses_scaled_le
end JSP146.AgentB.Analysis
