module

public import Analysis.ExactGapProduct

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Splitting off modulus 2 before applying the telescoping bound at 2. -/
theorem reciprocal_tail_split_two (x n : Nat) :
    reciprocalSquareTailWithOne x 1 (n+1) = x/4+1 + reciprocalSquareTailWithOne x 2 n := by
  induction n with
  | zero => simp [reciprocalSquareTailWithOne]
  | succ n ih =>
    change reciprocalSquareTailWithOne x 1 (n+1) + (x / ((1+(n+1)+1)*(1+(n+1)+1)) + 1) =
      x/4+1 + (reciprocalSquareTailWithOne x 2 n + (x/((2+n+1)*(2+n+1))+1))
    rw [ih]
    have he : 1+(n+1)+1 = 2+n+1 := by omega
    rw [he]
    omega

theorem small_square_tail_scaled (x y : Nat) (hy : 2 ≤ y) :
    4 * reciprocalSquareTailWithOne x 1 (y-1) ≤ 3*x+4*y := by
  have he : y-1 = (y-2)+1 := by omega
  rw [he,reciprocal_tail_split_two]
  have ht := reciprocalSquareTailWithOne_le_coarse x 2 (y-2) (by decide)
  have h4 := Nat.mul_div_le x 4
  have h2 := Nat.mul_div_le x 2
  omega

/-- Elementary small-square coverage, without a prime-counting estimate.
For any translated interval of length L, the union over primes <= y is
majorized by the union over all integer square moduli 2,...,y. -/
theorem small_prime_coverage (n L y : Nat) (hy : 2 ≤ y) :
    4*(List.range L).countP (fun j => !cutoffSquarefree y (n+j+1)) ≤ 3*L+4*y := by
  classical
  let bad : Nat → Bool := fun j => (intervalModuli 1 (y-1)).any (fun p => decide (p*p ∣ j+(n+1)))
  have hm := countP_mono_of_imp (fun j => !cutoffSquarefree y (n+j+1)) bad (List.range L) (by
    intro j hj hs
    have hnot : ¬ (∀ p, CorePrime p → p ≤ y → ¬ p*p ∣ n+j+1) := by
      simpa [cutoffSquarefree] using hs
    have hex : ∃ p, CorePrime p ∧ p ≤ y ∧ p*p ∣ n+j+1 := by
      by_cases h : ∃ p, CorePrime p ∧ p ≤ y ∧ p*p ∣ n+j+1
      · exact h
      · exact False.elim (hnot (fun p hp hpy hd => h ⟨p,hp,hpy,hd⟩))
    obtain ⟨p,hp,hpy,hd⟩ := hex
    apply List.any_eq_true.mpr
    refine ⟨p,(mem_intervalModuli_iff 1 (y-1) p).2 ⟨by have h := hp.1; omega,by omega⟩,?_⟩
    apply decide_eq_true
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hd)
  have h := shifted_square_union_interval_count_le [n] L 1 (y-1) (by decide)
  have hu : (List.range L).countP bad ≤ reciprocalSquareTailWithOne L 1 (y-1) := by
    have he : (fun j => ([n] : List Nat).any (fun a => (intervalModuli 1 (y-1)).any
      (fun p => decide (p*p ∣ j+1+a)))) = bad := by
      funext j
      simp only [List.any_cons,List.any_nil,Bool.or_false,bad]
      have eq : j+1+n = j+(n+1) := by omega
      rw [eq]
    rw [he] at h
    simpa using h
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans hm hu)) (small_square_tail_scaled L y hy)

noncomputable def mediumPosition (y H a : Nat) : Bool := by
  classical
  exact decide (∃ p, CorePrime p ∧ y < p ∧ p < H ∧ p*p ∣ a)

noncomputable def largePosition (H a : Nat) : Bool := by
  classical
  exact decide (∃ p, CorePrime p ∧ H ≤ p ∧ p*p ∣ a)

/-- Actual exact-gap interiors contain no squarefree integer. -/
theorem actual_gap_interior_not_squarefree (n t j : Nat)
    (hg : exactGapIndicator trueSquarefree n t = true) (hj : j < t-1) :
    trueSquarefree (n+j+1) = false := by
  simp only [exactGapIndicator,Bool.and_eq_true,Bool.not_eq_true'] at hg
  cases he : trueSquarefree (n+j+1) with
  | false => rfl
  | true =>
    have hh : (List.range (t-1)).any (fun i => trueSquarefree (n+i+1)) = true :=
      List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,he⟩
    rw [hg.2] at hh
    contradiction

theorem medium_or_large_of_survivor (y H a : Nat)
    (hs : cutoffSquarefree y a = true) (hn : trueSquarefree a = false) :
    mediumPosition y H a = true ∨ largePosition H a = true := by
  classical
  have hnot : ¬ (∀ p, CorePrime p → ¬ p*p ∣ a) := by simpa [trueSquarefree] using hn
  have hex : ∃ p, CorePrime p ∧ p*p ∣ a := by
    by_cases h : ∃ p, CorePrime p ∧ p*p ∣ a
    · exact h
    · exact False.elim (hnot (fun p hp hd => h ⟨p,hp,hd⟩))
  obtain ⟨p,hp,hd⟩ := hex
  have hsafe : ∀ p, CorePrime p → p ≤ y → ¬ p*p ∣ a := by simpa [cutoffSquarefree] using hs
  have hy : y < p := by
    by_cases h : y < p
    · exact h
    · exact False.elim (hsafe p hp (by omega) hd)
  by_cases hh : p < H
  · left; exact decide_eq_true ⟨p,hp,hy,hh,hd⟩
  · right; exact decide_eq_true ⟨p,hp,by omega,hd⟩

/-- Local dichotomy at the modified lower cutoff y=floor(T/100).
Every actual gap of length at least T supplies either T/10 medium witnesses
or T/10 large witnesses (integer-scaled). No prime asymptotics are assumed.
The large cutoff is inclusive here; for H=T^A with A>=2 equality is impossible
for a prime. This local theorem does not yet instantiate the old H2 assembly,
whose lower cutoff was 2T and whose good-list threshold was T/2. -/
theorem actual_gap_classification (T n t H : Nat) (hT : 200 ≤ T) (ht : T ≤ t)
    (hg : exactGapIndicator trueSquarefree n t = true) :
    T ≤ 10*(List.range (t-1)).countP (fun j => mediumPosition (T/100) H (n+j+1)) ∨
    T ≤ 10*(List.range (t-1)).countP (fun j => largePosition H (n+j+1)) := by
  let L := t-1
  let y := T/100
  let xs := List.range L
  let small : Nat → Bool := fun j => !cutoffSquarefree y (n+j+1)
  let med : Nat → Bool := fun j => mediumPosition y H (n+j+1)
  let large : Nat → Bool := fun j => largePosition H (n+j+1)
  have hc := small_prime_coverage n L y (by dsimp [y]; omega)
  have hcover : ∀ j ∈ xs, (small j || (med j || large j)) = true := by
    intro j hj
    cases hs : cutoffSquarefree y (n+j+1) with
    | false => simp [small,hs]
    | true =>
      have hn := actual_gap_interior_not_squarefree n t j hg (List.mem_range.mp hj)
      have hm := medium_or_large_of_survivor y H (n+j+1) hs hn
      rcases hm with hm | hm
      · simp [med,hm]
      · simp [large,hm]
  have hfull : xs.countP (fun j => small j || (med j || large j)) = L := by
    have he : xs.countP (fun j => small j || (med j || large j)) = xs.countP (fun _ => true) := by
      apply List.countP_congr
      intro j hj
      simp [hcover j hj]
    rw [he]
    simp [xs]
  have hu := countP_or_le_add small (fun j => med j || large j) xs
  have hv := countP_or_le_add med large xs
  rw [hfull] at hu
  change 4*xs.countP small ≤ 3*L+4*y at hc
  change T ≤ 10*xs.countP med ∨ T ≤ 10*xs.countP large
  dsimp [L,y] at *
  omega

#print axioms reciprocal_tail_split_two
#print axioms small_square_tail_scaled
#print axioms small_prime_coverage
#print axioms actual_gap_interior_not_squarefree
#print axioms medium_or_large_of_survivor
#print axioms actual_gap_classification
end JSP146.AgentB.Analysis
