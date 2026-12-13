module

public import Lean

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- The integer indicator of a Boolean proposition. -/
def boolIndicator : Bool → Int
  | true => 1
  | false => 0

/-- Recursive inclusion-exclusion for a base condition and a finite list of
obstructions. Each obstruction is subtracted by restricting the base condition
to the obstruction. -/
def inclusionExclusionAt (base : Bool) : List Bool → Int
  | [] => boolIndicator base
  | obstruction :: rest =>
      inclusionExclusionAt base rest -
        inclusionExclusionAt (base && obstruction) rest

/-- Pointwise inclusion-exclusion identity: the alternating expansion equals
one exactly when the base condition holds and every obstruction fails. -/
theorem inclusionExclusionAt_eq_indicator
    (base : Bool) (obstructions : List Bool) :
    inclusionExclusionAt base obstructions =
      boolIndicator (base && obstructions.all (fun b => !b)) := by
  induction obstructions generalizing base with
  | nil => simp [inclusionExclusionAt, boolIndicator]
  | cons obstruction rest ih =>
      simp only [inclusionExclusionAt, List.all_cons]
      rw [ih base, ih (base && obstruction)]
      cases base <;> cases obstruction <;> simp [boolIndicator]

/-- On a list of booleans, requiring every entry to be false is the
complement of the disjunction of the entries. -/
theorem list_all_not_eq_not_any (bs : List Bool) :
    bs.all (fun b => !b) = !(bs.any id) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Finite integer sum, defined without Mathlib. -/
def listSumInt : List Int → Int
  | [] => 0
  | a :: as => a + listSumInt as

/-- Pointwise equality can be summed over a finite list. -/
theorem listSumInt_map_congr
    {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ a, a ∈ xs → f a = g a) :
    listSumInt (xs.map f) = listSumInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, listSumInt]
      have htail : ∀ b, b ∈ xs → f b = g b := by
        intro b hb
        exact h b (by simp [hb])
      rw [h a (by simp), ih htail]

/-- Summing Boolean indicators recovers the natural count. -/
theorem listSumInt_boolIndicator_eq_countP
    {α : Type} (xs : List α) (p : α → Bool) :
    listSumInt (xs.map (fun a => boolIndicator (p a))) = Int.ofNat (xs.countP p) := by
  induction xs with
  | nil => simp [listSumInt]
  | cons a xs ih =>
      simp only [List.map_cons, listSumInt, List.countP_cons]
      cases hp : p a
      · simp only [boolIndicator, hp, if_false, Int.zero_add, Int.add_zero]
        exact ih
      · simp only [boolIndicator, hp, if_true]
        change 1 + listSumInt (xs.map (fun b => boolIndicator (p b))) =
            Int.ofNat (xs.countP p) + 1
        rw [ih]
        ac_rfl

/-- The exact-gap indicator for a sequence of Boolean squarefreeness tests.
The two endpoints must be squarefree, and every interior integer must fail
that test. -/
def exactGapIndicator (squarefree : Nat → Bool) (n t : Nat) : Bool :=
  squarefree n && squarefree (n + t) &&
    !(List.range (t - 1)).any (fun j => squarefree (n + j + 1))

/-- Inclusion-exclusion identity for the exact-gap indicator. -/
theorem exactGap_inclusion_exclusion
    (squarefree : Nat → Bool) (n t : Nat) :
    inclusionExclusionAt (squarefree n && squarefree (n + t))
      ((List.range (t - 1)).map (fun j => squarefree (n + j + 1))) =
    boolIndicator (exactGapIndicator squarefree n t) := by
  rw [inclusionExclusionAt_eq_indicator]
  have h := list_all_not_eq_not_any
    ((List.range (t - 1)).map (fun j => squarefree (n + j + 1)))
  rw [List.all_map, List.any_map] at h
  unfold exactGapIndicator
  rw [List.all_map]
  simpa only [Function.comp_def, id_eq] using congrArg (fun b => boolIndicator
    (squarefree n && squarefree (n + t) && b)) h

/-- Finite-interval version of the exact-gap inclusion-exclusion formula.
The left side is the exact number of starting points with gap `t`; the right
side is the recursively expanded alternating sum over interior obstruction
sets. -/
theorem exactGap_count_inclusion_exclusion
    (squarefree : Nat → Bool) (t : Nat) (starts : List Nat) :
    Int.ofNat (starts.countP (fun n => exactGapIndicator squarefree n t)) =
      listSumInt (starts.map (fun n =>
        inclusionExclusionAt (squarefree n && squarefree (n + t))
          ((List.range (t - 1)).map (fun j => squarefree (n + j + 1))))) := by
  calc
    Int.ofNat (starts.countP (fun n => exactGapIndicator squarefree n t))
        = listSumInt (starts.map (fun n => boolIndicator (exactGapIndicator squarefree n t))) := by
          symm
          exact listSumInt_boolIndicator_eq_countP starts (fun n => exactGapIndicator squarefree n t)
    _ = listSumInt (starts.map (fun n =>
          inclusionExclusionAt (squarefree n && squarefree (n + t))
            ((List.range (t - 1)).map (fun j => squarefree (n + j + 1))))) := by
          apply listSumInt_map_congr
          intro n hn
          exact (exactGap_inclusion_exclusion squarefree n t).symm

#print axioms list_all_not_eq_not_any
#print axioms inclusionExclusionAt_eq_indicator
#print axioms exactGap_inclusion_exclusion
#print axioms exactGap_count_inclusion_exclusion

end JSP146.AgentB.Analysis
