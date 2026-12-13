module

public import Analysis.ActualGapFamily
public import Analysis.ConcreteSievePeriod

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Elementary prime-divisor existence, using the project's exact core prime definition. -/
theorem corePrime_divisor_exists (n : Nat) (hn : 2 ≤ n) : ∃ p, CorePrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : CorePrime n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    · have hproper : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        classical
        by_cases he : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact he
        · exfalso
          apply hp
          refine ⟨hn,?_⟩
          intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (he ⟨d,hd,h1,h2⟩)
      obtain ⟨d,hd,h1,h2⟩ := hproper
      have hdp : 0 < d := by
        by_cases hz : d = 0
        · subst d; simp at hd; omega
        · omega
      have hdn := Nat.le_of_dvd (by omega : 0 < n) hd
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem corePrime_unbounded (n : Nat) : ∃ p, n < p ∧ CorePrime p := by
  have hs := sievePeriod_pos n
  obtain ⟨p,hp,hd⟩ := corePrime_divisor_exists (sievePeriod n+1) (by omega)
  refine ⟨p,?_,hp⟩
  by_cases h : n < p
  · exact h
  · have hp0 := hp.1
    have hdiv := square_dvd_sievePeriod p n (by omega) (by omega)
    have hdiv' : p ∣ sievePeriod n := Nat.dvd_trans (Nat.dvd_mul_right p p) hdiv
    have hone : p ∣ 1 := by
      have hh := Nat.dvd_sub hd hdiv'
      have he : sievePeriod n+1-sievePeriod n = 1 := by omega
      rwa [he] at hh
    have he := Nat.dvd_one.mp hone
    omega

theorem corePrime_squarefree {p : Nat} (hp : CorePrime p) : trueSquarefree p = true := by
  classical
  unfold trueSquarefree
  apply decide_eq_true
  intro q hq hd
  have hdiv : q ∣ p := Nat.dvd_trans (Nat.dvd_mul_right q q) hd
  rcases hp.2 q hdiv with he | he
  · have hh := hq.1; omega
  · subst q
    have hp2 := hp.1
    have hle := Nat.le_of_dvd (by omega : 0 < p) hd
    have hm := Nat.mul_le_mul_left p hp2
    omega

theorem squarefree_one : trueSquarefree 1 = true := by
  classical
  unfold trueSquarefree
  apply decide_eq_true
  intro p hp hd
  have h := Nat.dvd_one.mp (Nat.dvd_trans (Nat.dvd_mul_right p p) hd)
  have hp' := hp.1
  omega

theorem squarefree_unbounded (n : Nat) : ∃ m, n < m ∧ trueSquarefree m = true := by
  obtain ⟨p,hp,hprime⟩ := corePrime_unbounded n
  exact ⟨p,hp,corePrime_squarefree hprime⟩

/-- Least witness principle without Mathlib. -/
theorem least_nat_witness (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  obtain ⟨n,hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,hp⟩ := hs
      exact ih j hj hp
    · refine ⟨n,hn,?_⟩
      intro j hj
      by_cases h : j < n
      · exact False.elim (hs ⟨j,h,hj⟩)
      · omega

noncomputable def nextSquarefree (n : Nat) : Nat :=
  Classical.choose (least_nat_witness (fun m => n < m ∧ trueSquarefree m = true) (squarefree_unbounded n))

theorem nextSquarefree_spec (n : Nat) :
    n < nextSquarefree n ∧ trueSquarefree (nextSquarefree n) = true ∧
    ∀ m, n < m → trueSquarefree m = true → nextSquarefree n ≤ m := by
  have h := Classical.choose_spec (least_nat_witness (fun m => n < m ∧ trueSquarefree m = true) (squarefree_unbounded n))
  exact ⟨h.1.1,h.1.2,fun m hm hs => h.2 m ⟨hm,hs⟩⟩

/-- Positive exact gaps are precisely differences to the next squarefree integer. -/
theorem exactGap_iff_nextSquarefree (n t : Nat) (ht : 0 < t) :
    exactGapIndicator trueSquarefree n t = true ↔
      trueSquarefree n = true ∧ n+t = nextSquarefree n := by
  constructor
  · intro h
    have hs := nextSquarefree_spec n
    have hright := gap_right_squarefree n t h
    have hle := hs.2.2 (n+t) (by omega) hright
    refine ⟨gap_left_squarefree n t h,?_⟩
    by_cases he : n+t = nextSquarefree n
    · exact he
    · have hfalse := gap_interior_false n t (nextSquarefree n) h hs.1 (by omega)
      rw [hs.2.1] at hfalse
      contradiction
  · rintro ⟨hn,he⟩
    have hs := nextSquarefree_spec n
    unfold exactGapIndicator
    rw [hn,he,hs.2.1]
    simp only [Bool.true_and, Bool.not_eq_true']
    cases h : (List.range (t-1)).any (fun j => trueSquarefree (n+j+1)) with
    | false => rfl
    | true =>
      obtain ⟨j,hj,hgood⟩ := List.any_eq_true.mp h
      have hj' := List.mem_range.mp hj
      have hle := hs.2.2 (n+j+1) (by omega) hgood
      omega

noncomputable def squarefreeSequence : Nat → Nat
  | 0 => 1
  | i+1 => nextSquarefree (squarefreeSequence i)

theorem squarefreeSequence_squarefree (i : Nat) : trueSquarefree (squarefreeSequence i) = true := by
  cases i with
  | zero => exact squarefree_one
  | succ i => exact (nextSquarefree_spec (squarefreeSequence i)).2.1

theorem squarefreeSequence_step (i : Nat) : squarefreeSequence i < squarefreeSequence (i+1) :=
  (nextSquarefree_spec (squarefreeSequence i)).1

theorem squarefreeSequence_lower (i : Nat) : i+1 ≤ squarefreeSequence i := by
  induction i with
  | zero => decide
  | succ i ih => have h := squarefreeSequence_step i; omega

theorem squarefreeSequence_surjective (n : Nat) (hn : 0 < n) (hs : trueSquarefree n = true) :
    ∃ i, squarefreeSequence i = n := by
  obtain ⟨i,hi,hmin⟩ := least_nat_witness (fun i => n ≤ squarefreeSequence i)
    ⟨n,by have h := squarefreeSequence_lower n; omega⟩
  cases i with
  | zero => exact ⟨0,by change n ≤ 1 at hi; change 1 = n; omega⟩
  | succ i =>
    have hlt : squarefreeSequence i < n := by
      by_cases h : n ≤ squarefreeSequence i
      · have hm := hmin i h; omega
      · omega
    have hle := (nextSquarefree_spec (squarefreeSequence i)).2.2 n hlt hs
    refine ⟨i+1,?_⟩
    change nextSquarefree (squarefreeSequence i) = n
    change n ≤ nextSquarefree (squarefreeSequence i) at hi
    omega

#print axioms corePrime_divisor_exists
#print axioms corePrime_unbounded
#print axioms corePrime_squarefree
#print axioms squarefree_one
#print axioms squarefree_unbounded
#print axioms least_nat_witness
#print axioms nextSquarefree_spec
#print axioms exactGap_iff_nextSquarefree
#print axioms squarefreeSequence_squarefree
#print axioms squarefreeSequence_step
#print axioms squarefreeSequence_lower
#print axioms squarefreeSequence_surjective
end JSP146.AgentB.Analysis
