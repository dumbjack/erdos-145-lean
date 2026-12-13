module

public import Analysis.CodeFibers

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- A duplicate-free list contained in a second list has no greater length. -/
theorem nodup_length_le_of_mem {α : Type} (l r : List α) (hn : l.Nodup)
    (hs : ∀ a ∈ l, a ∈ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ r := hs a (by simp)
    have hsub : ∀ b ∈ l, b ∈ r.erase a := by
      intro b hb
      have hne : b ≠ a := by
        intro e; subst b; exact (List.nodup_cons.mp hn).1 hb
      exact (List.mem_erase_of_ne hne).2 (hs b (by simp [hb]))
    have hlen := ih (r.erase a) (List.nodup_cons.mp hn).2 hsub
    rw [List.length_erase_of_mem ha] at hlen
    have hpos : 0 < r.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj_on {α β : Type} (l : List α) (f : α → β) (hn : l.Nodup)
    (hi : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      have hba := hi b (by simp [hb]) a (by simp) he
      subst b
      exact (List.nodup_cons.mp hn).1 hb
    · exact ih (List.nodup_cons.mp hn).2 (fun b hb c hc he => hi b (by simp [hb]) c (by simp [hc]) he)

abbrev TupleWitness (k : Nat) := (Fin (k+1) → Nat) × (Fin (k+1) → Nat)
abbrev TupleCode (k : Nat) := (Fin (k+1) → Nat) × (Fin k → Nat) × Nat

def encodeTuple {k : Nat} (w : TupleWitness k) : TupleCode k :=
  (w.2, fun i => packOffset (w.1 0) (w.1 i.succ), w.1 0)

theorem encodeTuple_injective {k : Nat} (w v : TupleWitness k)
    (he : encodeTuple w = encodeTuple v) : w = v := by
  have hp : w.2 = v.2 := congrArg Prod.fst he
  have hr : w.1 0 = v.1 0 := congrArg (fun c => c.2.2) he
  have ho : (fun i : Fin k => packOffset (w.1 0) (w.1 i.succ)) =
      (fun i : Fin k => packOffset (v.1 0) (v.1 i.succ)) := congrArg (fun c => c.2.1) he
  apply Prod.ext _ hp
  funext i
  refine Fin.cases hr (fun j => ?_) i
  have hj := congrFun ho j
  have hw := unpackOffset (w.1 0) (w.1 j.succ)
  have hv := unpackOffset (v.1 0) (v.1 j.succ)
  rw [hj, hr] at hw
  exact hw.symm.trans hv

noncomputable def codeUniverse (T A k x n : Nat) : List (TupleCode k) :=
  (words (moduli (2*T) n) (k+1)).flatMap fun p =>
    (words (List.range (4*T)) k).flatMap fun o =>
      ((List.range x).filter (codeCandidate T A k p o)).map fun r => (p,o,r)

theorem codeUniverse_length (T A k x n : Nat) :
    (codeUniverse T A k x n).length = codeTotal T A k x n := by
  simp only [codeUniverse, codeTotal, List.length_flatMap, List.length_map, List.countP_eq_length_filter, sumN]

theorem actual_tuple_code_mem (T A k x n L : Nat) (w : TupleWitness k)
    (hspan : ∀ i, L ≤ w.1 i ∧ w.1 i < L+2*T)
    (hx : w.1 0 < x) (hm : InjectiveOnFin w.1)
    (hp : ∀ i, CorePrime (w.2 i)) (hlarge : ∀ i, 2*T < w.2 i)
    (hbound : ∀ i, w.2 i < T^A) (hmod : ∀ i, w.2 i ≤ 2*T+n)
    (hdiv : ∀ i, w.2 i^2 ∣ w.1 i) : encodeTuple w ∈ codeUniverse T A k x n := by
  unfold codeUniverse encodeTuple
  apply List.mem_flatMap.mpr
  refine ⟨w.2, mem_words _ _ _ (fun i => mem_moduli _ _ _ (hlarge i) (hmod i)), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_, actual_offsets_mem L T k w.1 hspan, ?_⟩
  apply List.mem_map.mpr
  refine ⟨w.1 0, List.mem_filter.mpr ⟨List.mem_range.mpr hx, ?_⟩, rfl⟩
  exact actual_tuple_candidate T A k L w.1 w.2 hspan hm hp hlarge hbound hdiv

/-- Global count for an actual duplicate-free family of witnesses. Each
witness includes its chosen prime assignment. No CRT counting assumption. -/
theorem actual_witnesses_scaled_le (T A k x n : Nat) (ws : List (TupleWitness k))
    (hT : 1 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x)
    (hn : ws.Nodup)
    (hgood : ∀ w ∈ ws, ∃ L, (∀ i, L ≤ w.1 i ∧ w.1 i < L+2*T) ∧
      w.1 0 < x ∧ InjectiveOnFin w.1 ∧ (∀ i, CorePrime (w.2 i)) ∧
      (∀ i, 2*T < w.2 i) ∧ (∀ i, w.2 i < T^A) ∧
      (∀ i, w.2 i ≤ 2*T+n) ∧ (∀ i, w.2 i^2 ∣ w.1 i)) :
    T * ws.length ≤ 2^k*x := by
  have hn' := nodup_map_of_inj_on ws encodeTuple hn (fun a _ b _ => encodeTuple_injective a b)
  have hs : ∀ c ∈ ws.map encodeTuple, c ∈ codeUniverse T A k x n := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    obtain ⟨L, hspan, hx, hm, hp, hl, hb, hmod, hd⟩ := hgood w hw
    exact actual_tuple_code_mem T A k x n L w hspan hx hm hp hl hb hmod hd
  have hlen := nodup_length_le_of_mem _ _ hn' hs
  rw [List.length_map, codeUniverse_length] at hlen
  exact Nat.le_trans (Nat.mul_le_mul_left T hlen) (codeTotal_scaled_le T A k x n hT hB hTx)

#print axioms nodup_length_le_of_mem
#print axioms nodup_map_of_inj_on
#print axioms encodeTuple_injective
#print axioms codeUniverse_length
#print axioms actual_tuple_code_mem
#print axioms actual_witnesses_scaled_le
end JSP146.AgentB.Analysis
