module

public import Analysis.ActualGapFamily

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- A deterministic (noncomputable) global witness selection; a repeated
integer uses the same selected prime. -/
noncomputable def selectedPrime (T A a : Nat) : Nat := by
  classical
  exact if h : ∃ p, CorePrime p ∧ T/100 < p ∧ p < T^A ∧ p*p ∣ a then Classical.choose h else 0

theorem selectedPrime_spec (T A a : Nat)
    (h : ∃ p, CorePrime p ∧ T/100 < p ∧ p < T^A ∧ p*p ∣ a) :
    CorePrime (selectedPrime T A a) ∧ T/100 < selectedPrime T A a ∧
    selectedPrime T A a < T^A ∧ (selectedPrime T A a)^2 ∣ a := by
  classical
  unfold selectedPrime
  rw [dif_pos h]
  simpa [Nat.pow_two] using Classical.choose_spec h

/-- Map a family of genuine disjoint gaps to nonempty lists contained in
its interiors. The offset s converts list coordinates into actual integers. -/
theorem actual_gap_family_map (T x s : Nat) (gs : List GapPair) (f : GapPair → List Nat)
    (hn : gs.Nodup) (hv : ∀ g ∈ gs, validGap T x g)
    (hpos : ∀ g ∈ gs, 0 < (f g).length)
    (hi : ∀ g ∈ gs, ∀ a ∈ f g, g.1 < a+s ∧ a+s < g.1+g.2) :
    (gs.map f).Nodup ∧ DisjointLists (gs.map f) := by
  constructor
  · apply nodup_map_of_inj_on _ _ hn
    intro g hg h hh he
    by_cases e : g = h
    · exact e
    · exfalso
      have ha : ∃ a, a ∈ f g := by
        cases hf : f g with
        | nil => have hp := hpos g hg; simp [hf] at hp
        | cons a as => exact ⟨a,by simp [hf]⟩
      obtain ⟨a,ha⟩ := ha
      have hb : a ∈ f h := he ▸ ha
      exact validGap_disjoint T x g h (hv g hg) (hv h hh) e (a+s) (hi g hg a ha) (hi h hh a hb)
  · intro g hg h hh hne a ha hb
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    obtain ⟨h',hh',rfl⟩ := List.mem_map.mp hh
    exact validGap_disjoint T x g' h' (hv g' hg') (hv h' hh') (fun e => hne (congrArg f e))
      (a+s) (hi g' hg' a ha) (hi h' hh' a hb)

theorem filter_partition_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun a => !p a)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

/-- H2 finite dyadic tail for any duplicate-free list of actual consecutive
squarefree gaps contained in [1,x]. All witness conditions in the old
assembly are now derived, not assumed. -/
theorem actual_gap_family_dyadic_tail (T A k x : Nat) (gaps : List GapPair)
    (hT : 20*(k+1) ≤ T) (hTlarge : 40000 ≤ T) (hA : 2 ≤ A)
    (hAB : A ≤ k+1) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x)
    (hn : gaps.Nodup) (hv : ∀ g ∈ gaps, validGap T x g) :
    T^(A+1)*gaps.length ≤ (10*(2+400*800^k)+39^(k+1)*(2+400*800^k))*x := by
  classical
  let pred : GapPair → Bool := fun g => decide (T ≤ 10*(mediumList T A g).length)
  let gs := gaps.filter pred
  let bs := gaps.filter (fun g => !pred g)
  let good := gs.map (mediumList T A)
  let bad := bs.map (largeList T A)
  have hgm : ∀ g ∈ gs, validGap T x g := fun g hg => hv g (List.mem_filter.mp hg).1
  have hbm : ∀ g ∈ bs, validGap T x g := fun g hg => hv g (List.mem_filter.mp hg).1
  have hgs : ∀ g ∈ gs, T ≤ 10*(mediumList T A g).length := by
    intro g hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have hbs : ∀ g ∈ bs, T ≤ 10*(largeList T A g).length := by
    intro g hg
    have hc := actual_gap_list_classification T A x g (by omega) (hbm g hg)
    have hn : ¬ T ≤ 10*(mediumList T A g).length := by
      have hh := (List.mem_filter.mp hg).2
      simpa [pred] using hh
    exact hc.resolve_left hn
  have hgood := actual_gap_family_map T x 0 gs (mediumList T A)
    (List.Pairwise.sublist List.filter_sublist hn) hgm (fun g hg => by have hh := hgs g hg; omega)
    (fun g hg a ha => by have hh := mediumList_mem T A g a ha; simpa using And.intro hh.1 hh.2.1)
  have hbad := actual_gap_family_map T x 1 bs (largeList T A)
    (List.Pairwise.sublist List.filter_sublist hn) hbm (fun g hg => by have hh := hbs g hg; omega)
    (fun g hg a ha => by have hh := largeList_mem T A g a ha; exact ⟨hh.1,hh.2.1⟩)
  obtain ⟨N,hN,hroot⟩ := square_root_bracket x
  have ht := lowGapWitness_tail T A k x N good bad (selectedPrime T A) hT hTlarge (by omega) hAB hB hTx hN hroot
    hgood.1 (by
      intro l hl; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl; exact mediumList_nodup T A g)
    hgood.2 (by
      intro l hl; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl; exact hgs g hg)
    (by
      intro l hl; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
      refine ⟨g.1,?_⟩
      intro a ha
      have hh := mediumList_mem T A g a ha
      have hv' := (hgm g hg).2.2.1
      omega)
    (by
      intro l hl a ha; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
      have hh := mediumList_mem T A g a ha
      have hv' := (hgm g hg).2.2.2.1
      omega)
    (by
      intro l hl a ha; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
      exact selectedPrime_spec T A a (mediumList_mem T A g a ha).2.2)
    hbad.1 (by
      intro l hl; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl; exact largeList_nodup T A g)
    hbad.2 (by
      intro l hl; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl; exact hbs g hg)
    (by
      intro l hl a ha; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
      have hh := largeList_mem T A g a ha
      have hx := (hbm g hg).2.2.2.1
      obtain ⟨p,hp,hpA,hd⟩ := hh.2.2
      have hne : p ≠ T^A := by
        intro e; rw [e] at hp
        exact not_corePrime_pow T A (by omega) hA hp
      exact ⟨by omega,⟨p,by omega,hd⟩⟩)
  have hpart : good.length+bad.length = gaps.length := by
    simp only [good,bad,List.length_map,gs,bs]
    exact filter_partition_length gaps pred
  rwa [hpart] at ht

/-- Enumerate every positive-start gap of dyadic size contained in [1,x]. -/
noncomputable def actualDyadicGaps (T x : Nat) : List GapPair := by
  classical
  exact ((List.range x).flatMap (fun n => (List.range (2*T)).map (fun t => (n+1,t)))).filter
    (fun g => decide (validGap T x g))

theorem actualDyadicGaps_mem (T x : Nat) (g : GapPair) :
    g ∈ actualDyadicGaps T x ↔ validGap T x g := by
  classical
  unfold actualDyadicGaps
  rw [List.mem_filter]
  constructor
  · intro h; exact of_decide_eq_true h.2
  · intro h
    refine ⟨?_,decide_eq_true h⟩
    apply List.mem_flatMap.mpr
    refine ⟨g.1-1,List.mem_range.mpr (by have hh := h.1; have hx := h.2.2.2.1; omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨g.2,List.mem_range.mpr h.2.2.1,?_⟩
    apply Prod.ext
    · have hh := h.1; omega
    · rfl

theorem actualDyadicGaps_nodup (T x : Nat) : (actualDyadicGaps T x).Nodup := by
  classical
  unfold actualDyadicGaps
  apply List.Pairwise.sublist List.filter_sublist
  apply nodup_flatMap_of_disjoint _ _ List.nodup_range
  · intro n hn
    apply nodup_map_of_inj_on _ _ List.nodup_range
    intro a ha b hb he
    exact congrArg Prod.snd he
  · intro n hn m hm hne g hg hg'
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hg
    obtain ⟨b,hb,he'⟩ := List.mem_map.mp hg'
    have hh := congrArg Prod.fst (he.trans he'.symm)
    simp at hh
    exact hne hh

/-- The actual finite H2 dyadic bound, with an explicit constant. No local
classification, witness existence, CRT, or prime-counting premise remains. -/
theorem actualDyadicGaps_tail (T A k x : Nat)
    (hT : 20*(k+1) ≤ T) (hTlarge : 40000 ≤ T) (hA : 2 ≤ A)
    (hAB : A ≤ k+1) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x) :
    T^(A+1)*(actualDyadicGaps T x).length ≤ (10*(2+400*800^k)+39^(k+1)*(2+400*800^k))*x := by
  exact actual_gap_family_dyadic_tail T A k x _ hT hTlarge hA hAB hB hTx
    (actualDyadicGaps_nodup T x) (fun g hg => (actualDyadicGaps_mem T x g).1 hg)

#print axioms selectedPrime_spec
#print axioms actual_gap_family_map
#print axioms actual_gap_family_dyadic_tail
#print axioms actualDyadicGaps_mem
#print axioms actualDyadicGaps_nodup
#print axioms actualDyadicGaps_tail
end JSP146.AgentB.Analysis
