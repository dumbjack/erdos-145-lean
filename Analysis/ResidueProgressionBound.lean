module

public import Lean
public import Analysis.PeriodicCount

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- A finite initial segment of one residue class modulo `q`. -/
def residueClassCount (q N r : Nat) : Nat :=
  (List.range N).countP (fun n => decide (n % q = r % q))

private theorem filter_range_eq_singleton (q r : Nat) (hr : r < q) :
    List.filter (fun n => decide (n = r)) (List.range q) = [r] := by
  induction q with
  | zero => omega
  | succ q ih =>
      rw [List.range_succ, List.filter_append]
      by_cases h : r < q
      · have hneq : q ≠ r := by omega
        rw [ih h]
        simp [hneq]
      · have heq : r = q := by omega
        subst r
        have hnil : List.filter (fun n => decide (n = q)) (List.range q) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          simp
          exact Nat.ne_of_lt (List.mem_range.mp ha)
        rw [hnil]
        simp

private theorem count_range_eq_one (q r : Nat) (hr : r < q) :
    (List.range q).countP (fun n => decide (n = r)) = 1 := by
  rw [List.countP_eq_length_filter, filter_range_eq_singleton q r hr]
  simp

/-- Every residue class occurs exactly once in a complete period. -/
theorem periodicCount_one_residue (q r : Nat) (hq : 0 < q) :
    (List.range q).countP (fun n => decide (n % q = r % q)) = 1 := by
  rw [List.countP_congr (q := fun n => decide (n = r % q))]
  · exact count_range_eq_one q (r % q) (Nat.mod_lt r hq)
  · intro n hn
    have hnq : n < q := List.mem_range.mp hn
    simp [Nat.mod_eq_of_lt hnq]
  
/-- Any one residue class has at most `N / q + 1` representatives below `N`. -/
theorem residueClassCount_le_div_add_one (q N r : Nat) (hq : 0 < q) :
    residueClassCount q N r ≤ N / q + 1 := by
  unfold residueClassCount
  let p : Nat → Bool := fun n => decide (n % q = r % q)
  have hperiod : (List.range q).countP p = 1 := by
    simpa [p] using periodicCount_one_residue q r hq
  have hdisc := periodicCount_discrepancy q N p hq
  have hcount : (List.range N).countP p * q ≤ N + q := by
    have h := hdisc.1
    simpa [periodicCount, p, hperiod] using h
  by_cases hgood : (List.range N).countP p ≤ N / q + 1
  · exact hgood
  · have hlarge : N / q + 2 ≤ (List.range N).countP p := by omega
    have hmul := Nat.mul_le_mul_left q hlarge
    have hdiv : q * (N / q) + N % q = N := by
      simpa [Nat.mul_comm] using Nat.div_add_mod N q
    have hrem : N % q < q := Nat.mod_lt N hq
    have hbase : q * (N / q) = N - N % q := by omega
    have hlarge' : q * (N / q + 2) = N - N % q + 2 * q := by
      calc
        q * (N / q + 2) = q * (N / q) + q * 2 := Nat.mul_add _ _ _
        _ = N - N % q + 2 * q := by rw [hbase]; omega
    have hcount' : q * (List.range N).countP p ≤ N + q := by
      simpa [Nat.mul_comm] using hcount
    omega

/-- Count of integers `n < N` in a prescribed residue class modulo `q`. -/
theorem count_residue_class_lt (q N r : Nat) (hq : 0 < q) :
    (List.range N).countP (fun n => decide (n % q = r % q)) ≤ N / q + 1 := by
  exact residueClassCount_le_div_add_one q N r hq

/-- Monotonicity of `countP` under pointwise implication on a list. -/
theorem countP_mono_of_imp {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ a, a ∈ xs → p a = true → q a = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have htail : ∀ b, b ∈ xs → p b = true → q b = true := by
        intro b hb hp
        exact h b (by simp [hb]) hp
      have ha : p a = true → q a = true := by
        intro hp
        exact h a (by simp) hp
      simp only [List.countP_cons]
      by_cases hp : p a = true
      · have hq : q a = true := ha hp
        simp [hp, hq]
        exact ih htail
      · simp [hp]
        exact Nat.le_trans (ih htail) (Nat.le_add_right _ _)

/-- If every member of a finite set of candidates lies in one residue class,
then the candidate count is bounded by the number of representatives of that
class. This is the counting interface used after the CRT step in Granville's
large-square argument. -/
theorem count_subset_residue_class_lt
    (q N r : Nat) (p : Nat → Bool) (hq : 0 < q)
    (hsub : ∀ n, n < N → p n = true → n % q = r % q) :
    (List.range N).countP p ≤ N / q + 1 := by
  have hmono := countP_mono_of_imp p (fun n => decide (n % q = r % q))
    (List.range N) (by
      intro n hn hp
      exact decide_eq_true (hsub n (List.mem_range.mp hn) hp))
  exact Nat.le_trans hmono (count_residue_class_lt q N r hq)

#print axioms periodicCount_one_residue
#print axioms residueClassCount_le_div_add_one
#print axioms count_residue_class_lt
#print axioms countP_mono_of_imp
#print axioms count_subset_residue_class_lt

end JSP146.AgentB.Analysis
