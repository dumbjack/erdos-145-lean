module

public import Analysis.MomentStartIdentity

@[expose] public section
namespace JSP146.AgentB.Analysis

noncomputable def sequenceMomentSum (w : Nat → Nat) (i : Nat) : Nat :=
  sumN (List.range i) (fun j => w (squarefreeSequence (j+1)-squarefreeSequence j))

/-- A full consecutive squarefree interval contributes exactly its left endpoint. -/
theorem startMoment_between_successors (w : Nat → Nat) (n : Nat)
    (hn : 0 < n) (hs : trueSquarefree n = true) :
    startMomentSum w (nextSquarefree n-1) = startMomentSum w (n-1) + w (nextSquarefree n-n) := by
  let t := nextSquarefree n-n
  have hspec := nextSquarefree_spec n
  have ht : 0 < t := by dsimp [t]; omega
  have he : nextSquarefree n-1 = (n-1)+t := by dsimp [t]; omega
  rw [he]
  unfold startMomentSum
  rw [List.range_add,sumN_append,sumN_map]
  congr 1
  change sumN (List.range t) (fun j => if trueSquarefree (n-1+j+1) then w (nextSquarefree (n-1+j+1)-(n-1+j+1)) else 0) = w t
  have hf : ∀ j ∈ List.range t, (if trueSquarefree (n-1+j+1) then w (nextSquarefree (n-1+j+1)-(n-1+j+1)) else 0) = (if j=0 then w t else 0) := by
    intro j hj
    have hjt := List.mem_range.mp hj
    by_cases hz : j=0
    · subst j; have h : n-1+0+1=n := by omega
      simp [h,hs,t]
    · have hpos : n < n-1+j+1 := by omega
      have hlt : n-1+j+1 < nextSquarefree n := by dsimp [t] at hjt; omega
      have hnotsf : trueSquarefree (n-1+j+1) = false := by
        cases hsf : trueSquarefree (n-1+j+1)
        · rfl
        · have hle := hspec.2.2 _ hpos hsf
          omega
      simp [hnotsf,hz]
  have hcongr : sumN (List.range t) (fun j => if trueSquarefree (n-1+j+1) then w (nextSquarefree (n-1+j+1)-(n-1+j+1)) else 0) = sumN (List.range t) (fun j => if j=0 then w t else 0) := by
    unfold sumN
    rw [List.map_congr_left hf]
  rw [hcongr,sumN_single_hit _ 0 (fun _ => w t) List.nodup_range]
  simp [List.mem_range,ht]

/-- Exact reindexing, no maximum-gap or ABC hypothesis. -/
theorem sequenceMoment_eq_startMoment (w : Nat → Nat) (i : Nat) :
    sequenceMomentSum w i = startMomentSum w (squarefreeSequence i-1) := by
  induction i with
  | zero => simp [sequenceMomentSum,startMomentSum,squarefreeSequence,sumN]
  | succ i ih =>
    have hpos : 0 < squarefreeSequence i := by have h := squarefreeSequence_lower i; omega
    have hs := squarefreeSequence_squarefree i
    have he : sequenceMomentSum w (i+1) = sequenceMomentSum w i + w (squarefreeSequence (i+1)-squarefreeSequence i) := by
      unfold sequenceMomentSum
      rw [List.range_succ,sumN_append]
      simp [sumN]
    rw [he,ih]
    exact (startMoment_between_successors w (squarefreeSequence i) hpos hs).symm

theorem trueGapCount_zero_eq_startOne (x : Nat) :
    trueGapCount x 0 = startMomentSum (fun _ => 1) x := by
  unfold trueGapCount startMomentSum
  have he : (fun m => exactGapIndicator trueSquarefree (m+1) 0) = (fun m => trueSquarefree (m+1)) := by
    funext m
    simp [exactGapIndicator]
  rw [he]
  simpa using sumN_countP_weight (List.range x) (fun m => trueSquarefree (m+1)) 1

/-- Exactly i positive squarefree integers precede the i-th zero-based term. -/
theorem squarefree_count_before_sequence (i : Nat) :
    trueGapCount (squarefreeSequence i-1) 0 = i := by
  rw [trueGapCount_zero_eq_startOne,← sequenceMoment_eq_startMoment]
  simp [sequenceMomentSum,sumN_const]

private theorem countP_complement_sum (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [List.countP_cons,h] at * <;> omega

/-- Elementary positive lower density, uniform for all x>=64. -/
theorem squarefree_count_lower (x : Nat) (hx : 64 ≤ x) :
    x ≤ 8*trueGapCount x 0 := by
  obtain ⟨N,hN,hroot⟩ := square_root_bracket x
  have h8 : 8 ≤ N := by
    by_cases h : 8 ≤ N
    · exact h
    · have hl : N+1 ≤ 8 := by omega
      have hm := Nat.mul_le_mul hl hl
      omega
  have h8N : 8*N ≤ x := Nat.le_trans (Nat.mul_le_mul_right N h8) hN
  have he (j : Nat) (hj : j ∈ List.range x) : cutoffSquarefree N (j+1) = trueSquarefree (j+1) := by
    apply squarefree_agree
    intro p hp hd
    have hjx := List.mem_range.mp hj
    have hp2 := Nat.le_of_dvd (by omega : 0 < j+1) hd
    have hle := le_of_square_le_of_upper_square p N x (by omega) hroot
    omega
  have h := small_prime_coverage 0 x N (by omega)
  have heq : (List.range x).countP (fun j => !cutoffSquarefree N (0+j+1)) = (List.range x).countP (fun j => !trueSquarefree (j+1)) := by
    apply List.countP_congr
    intro j hj
    simp only [Nat.zero_add,he j hj]
  rw [heq] at h
  have hc := countP_complement_sum (List.range x) (fun j => trueSquarefree (j+1))
  simp only [List.length_range] at hc
  have hg : trueGapCount x 0 = (List.range x).countP (fun j => trueSquarefree (j+1)) := by
    unfold trueGapCount
    apply List.countP_congr
    intro j hj
    simp [exactGapIndicator]
  rw [hg]
  omega

#print axioms startMoment_between_successors
#print axioms sequenceMoment_eq_startMoment
#print axioms trueGapCount_zero_eq_startOne
#print axioms squarefree_count_before_sequence
#print axioms squarefree_count_lower
end JSP146.AgentB.Analysis
