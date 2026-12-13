module

public import Analysis.GapWitnessBounds
public import Analysis.FiniteSieveGapDensity

@[expose] public section
namespace JSP146.AgentB.Analysis

noncomputable def trueSquarefree (n : Nat) : Bool := by
  classical
  exact decide (∀ p, CorePrime p → ¬ p*p ∣ n)

noncomputable def cutoffSquarefree (y n : Nat) : Bool := by
  classical
  exact decide (∀ p, CorePrime p → p ≤ y → ¬ p*p ∣ n)

/-- When no square divisor beyond the cutoff exists, finite and infinite
prime squarefreeness agree. -/
theorem squarefree_agree (y n : Nat) (h : ∀ p, y < p → ¬ p*p ∣ n) :
    cutoffSquarefree y n = trueSquarefree n := by
  classical
  unfold cutoffSquarefree trueSquarefree
  apply congrArg (fun b : Prop => @decide b (Classical.propDecidable b))
  apply propext
  constructor
  · intro hf p hp
    by_cases hpy : p ≤ y
    · exact hf p hp hpy
    · exact h p (by omega)
  · intro ht p hp _
    exact ht p hp

theorem gapIndicator_congr_on (f g : Nat → Bool) (n t : Nat)
    (h : ∀ a, a ≤ t → f (n+a) = g (n+a)) :
    exactGapIndicator f n t = exactGapIndicator g n t := by
  unfold exactGapIndicator
  have h0 : f n = g n := by simpa using h 0 (by omega)
  rw [h0, h t (by omega)]
  have he : (List.range (t-1)).any (fun j => f (n+j+1)) =
      (List.range (t-1)).any (fun j => g (n+j+1)) := by
    have hlocal : ∀ j ∈ List.range (t-1), f (n+j+1) = g (n+j+1) := by
      intro j hj
      have hj' := List.mem_range.mp hj
      simpa [Nat.add_assoc] using h (j+1) (by omega)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨j,hj,hv⟩
    · exact ⟨j,hj,(hlocal j hj).symm ▸ hv⟩
    · exact ⟨j,hj,(hlocal j hj) ▸ hv⟩
  rw [he]

/-- A disagreement supported on the bad predicate costs at most its count. -/
theorem count_difference_le {α : Type} (xs : List α) (f g bad : α → Bool)
    (h : ∀ a ∈ xs, bad a = false → f a = g a) :
    xs.countP f ≤ xs.countP g + xs.countP bad ∧
    xs.countP g ≤ xs.countP f + xs.countP bad := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    simp only [List.countP_cons]
    cases hb : bad a <;> cases hf : f a <;> cases hg : g a <;>
      simp [hb,hf,hg] at ha ⊢ <;> omega

noncomputable def trueGapCount (x t : Nat) : Nat :=
  (List.range x).countP (fun m => exactGapIndicator trueSquarefree (m+1) t)

noncomputable def cutoffGapCount (x t y : Nat) : Nat :=
  (List.range x).countP (fun m => exactGapIndicator (cutoffSquarefree y) (m+1) t)

/-- Finite-to-infinite sieve comparison with explicit uniform error. Here
N is any upper square-root bracket for x+t. Starts are positive (m+1). -/
theorem gap_cutoff_error (x t y N : Nat) (hy : 1 ≤ y)
    (hroot : x+t < (N+1)*(N+1)) :
    trueGapCount x t ≤ cutoffGapCount x t y + (t+1)*(x/y+(N-y)) ∧
    cutoffGapCount x t y ≤ trueGapCount x t + (t+1)*(x/y+(N-y)) := by
  let shifts := List.range (t+1)
  let bad : Nat → Bool := fun m => shifts.any (fun a =>
    (intervalModuli y (N-y)).any (fun p => decide (p*p ∣ m+1+a)))
  have hpoint : ∀ m ∈ List.range x, bad m = false →
      exactGapIndicator trueSquarefree (m+1) t = exactGapIndicator (cutoffSquarefree y) (m+1) t := by
    intro m hm hb
    apply gapIndicator_congr_on
    intro a ha
    apply Eq.symm
    apply squarefree_agree
    intro p hp hdiv
    have ha' : a ∈ shifts := List.mem_range.mpr (by omega)
    have hex : (intervalModuli y (N-y)).any (fun q => decide (q*q ∣ m+1+a)) = true :=
      shifted_square_divisor_implies_interval_any m a x t y N (List.mem_range.mp hm) ha hroot ⟨p,hp,hdiv⟩
    have hh : bad m = true := List.any_eq_true.mpr ⟨a,ha',hex⟩
    simp [hb] at hh
  have hdiff := count_difference_le (List.range x)
    (fun m => exactGapIndicator trueSquarefree (m+1) t)
    (fun m => exactGapIndicator (cutoffSquarefree y) (m+1) t) bad hpoint
  have hbad : (List.range x).countP bad ≤ (t+1)*(x/y+(N-y)) := by
    have h₁ := shifted_square_union_interval_count_le shifts x y (N-y) hy
    have h₂ := reciprocalSquareTailWithOne_le_coarse x y (N-y) hy
    exact Nat.le_trans (by simpa [bad,shifts] using h₁)
      (Nat.mul_le_mul_left (t+1) h₂)
  exact ⟨Nat.le_trans hdiff.1 (Nat.add_le_add_left hbad _), Nat.le_trans hdiff.2 (Nat.add_le_add_left hbad _)⟩

/-- Existence of an integral square-root bracket, without requiring Mathlib. -/
theorem square_root_bracket (x : Nat) : ∃ N, N*N ≤ x ∧ x < (N+1)*(N+1) := by
  induction x with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ x ih =>
    obtain ⟨N, hN, hroot⟩ := ih
    by_cases h : x+1 < (N+1)*(N+1)
    · exact ⟨N, by omega, h⟩
    · refine ⟨N+1, by omega, ?_⟩
      have hmul : (N+1)*(N+1) < (N+1+1)*(N+1+1) := by
        have h1 := Nat.mul_lt_mul_of_pos_left (show N+1 < N+1+1 by omega) (show 0 < N+1 by omega)
        have h2 := Nat.mul_le_mul_right (N+1+1) (show N+1 ≤ N+1+1 by omega)
        exact Nat.lt_of_lt_of_le h1 h2
      omega

#print axioms squarefree_agree
#print axioms gapIndicator_congr_on
#print axioms count_difference_le
#print axioms gap_cutoff_error
#print axioms square_root_bracket
end JSP146.AgentB.Analysis
