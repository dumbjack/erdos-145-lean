module

public import Analysis.WitnessInjection

@[expose] public section
namespace JSP146.AgentB.Analysis

theorem nodup_flatMap_of_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hn : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ z ∈ f a, z ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (f a ++ l.flatMap f).Nodup
    apply List.pairwise_append.mpr
    refine ⟨hf a (by simp), ih (List.nodup_cons.mp hn).2 (fun b hb => hf b (by simp [hb]))
      (fun b hb c hc hne => hd b (by simp [hb]) c (by simp [hc]) hne), ?_⟩
    intro z hz w hw he
    subst w
    obtain ⟨b,hb,hzb⟩ := List.mem_flatMap.mp hw
    have hne : a ≠ b := by intro e; subst b; exact (List.nodup_cons.mp hn).1 hb
    exact hd a (by simp) b (by simp [hb]) hne z hz hzb

theorem not_mem_erase_of_nodup (l : List Nat) (a : Nat) (hn : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases he : b = a
    · subst b; rw [List.erase_cons_head]; exact (List.nodup_cons.mp hn).1
    · simp [List.erase_cons, he, Ne.symm he, ih (List.nodup_cons.mp hn).2]

def distinctWords (l : List Nat) : (k : Nat) → List (Fin k → Nat)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => l.flatMap fun a => (distinctWords (l.erase a) k).map fun w => Fin.cases a w

theorem distinctWords_valid (l : List Nat) (k : Nat) (w : Fin k → Nat)
    (hn : l.Nodup) (hw : w ∈ distinctWords l k) : (∀ i, w i ∈ l) ∧ InjectiveOnFin w := by
  induction k generalizing l with
  | zero => exact ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have hval := ih (l.erase a) v (hn.erase a) hv
    constructor
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using List.mem_of_mem_erase (hval.1 j)
    · intro i j he
      revert he
      refine Fin.cases ?_ (fun u => ?_) i
      · refine Fin.cases (by simp) (fun v' => ?_) j
        intro e
        have e' : a = v v' := by simpa using e
        exact False.elim (not_mem_erase_of_nodup l a hn (e' ▸ hval.1 v'))
      · refine Fin.cases ?_ (fun v' => ?_) j
        · intro e
          have e' : v u = a := by simpa using e
          exact False.elim (not_mem_erase_of_nodup l a hn (e' ▸ hval.1 u))
        · intro e
          have e' : v u = v v' := by simpa using e
          exact congrArg Fin.succ (hval.2 e')

theorem distinctWords_nodup (l : List Nat) (k : Nat) (hn : l.Nodup) : (distinctWords l k).Nodup := by
  induction k generalizing l with
  | zero => simp [distinctWords]
  | succ k ih =>
    unfold distinctWords
    apply nodup_flatMap_of_disjoint _ _ hn
    · intro a ha
      apply nodup_map_of_inj_on _ _ (ih _ (hn.erase a))
      intro u hu v hv e
      funext j
      exact congrFun e j.succ
    · intro a ha b hb hne z hz hz'
      obtain ⟨v,hv,he⟩ := List.mem_map.mp hz
      obtain ⟨w,hw,he'⟩ := List.mem_map.mp hz'
      have eq := congrFun (he.trans he'.symm) 0
      exact hne (by simpa using eq)

theorem distinctWords_lower (l : List Nat) (q k : Nat) (h : q+k ≤ l.length) :
    q^k ≤ (distinctWords l k).length := by
  induction k generalizing l with
  | zero => simp [distinctWords]
  | succ k ih =>
    simp only [distinctWords, List.length_flatMap, List.length_map]
    change q^(k+1) ≤ sumN l (fun a => (distinctWords (l.erase a) k).length)
    calc
      q^(k+1) ≤ l.length * q^k := by
        rw [Nat.pow_succ, Nat.mul_comm (q^k)]
        exact Nat.mul_le_mul_right _ (by omega)
      _ = sumN l (fun _ => q^k) := (sumN_const l (q^k)).symm
      _ ≤ sumN l (fun a => (distinctWords (l.erase a) k).length) := by
        apply sumN_mono
        intro a ha
        apply ih
        rw [List.length_erase_of_mem ha]
        omega

theorem good_gap_tuple_count (l : List Nat) (T B : Nat) (hT : 4*B ≤ T)
    (hl : T/2 ≤ l.length) : (T/4)^B ≤ (distinctWords l B).length := by
  apply distinctWords_lower
  omega

#print axioms nodup_flatMap_of_disjoint
#print axioms distinctWords_valid
#print axioms distinctWords_nodup
#print axioms distinctWords_lower
#print axioms good_gap_tuple_count
end JSP146.AgentB.Analysis
