module

public import Lean

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- Core-only sum for a finite list of natural numbers. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | a :: as => a + listSumNat as

/-- Counting a union of two predicates is bounded by the sum of their counts. -/
theorem countP_or_le_add {α : Type} (p q : α → Bool) (xs : List α) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.countP_cons]
      by_cases hp : p a = true <;> by_cases hq : q a = true <;>
        simp [hp, hq] at * <;> omega

/-- A finite union bound: the number of `x` for which at least one member of
`indices` triggers `bad` is at most the sum of the individual counts. -/
theorem countP_any_le_listSum
    {α : Type} (indices : List β) (bad : β → α → Bool) (xs : List α) :
    xs.countP (fun x => indices.any (fun i => bad i x)) ≤
      listSumNat (indices.map (fun i => xs.countP (bad i))) := by
  induction indices with
  | nil => simp [listSumNat]
  | cons i is ih =>
      simp only [List.any_cons, List.map_cons, listSumNat]
      have h := countP_or_le_add (bad i) (fun x => is.any (fun j => bad j x)) xs
      exact Nat.le_trans h (Nat.add_le_add_left ih _)

/-- Pointwise monotonicity of a list sum. -/
theorem listSumNat_map_mono
    {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a, a ∈ xs → f a ≤ g a) :
    listSumNat (xs.map f) ≤ listSumNat (xs.map g) := by
  induction xs with
  | nil => simp [listSumNat]
  | cons a xs ih =>
      simp only [List.map_cons, listSumNat]
      have htail : ∀ b, b ∈ xs → f b ≤ g b := by
        intro b hb
        exact h b (by simp [hb])
      exact Nat.add_le_add (h a (by simp)) (ih htail)

/-- Applying the union bound twice handles a finite family of shifts and a
finite family of large square divisors. -/
theorem countP_shift_prime_union_le
    (shifts primes : List Nat) (xs : List Nat)
    (bad : Nat → Nat → Nat → Bool) :
    xs.countP (fun n => shifts.any (fun a => primes.any (fun p => bad a p n))) ≤
      listSumNat (shifts.map (fun a =>
        listSumNat (primes.map (fun p => xs.countP (fun n => bad a p n))))) := by
  have h := countP_any_le_listSum shifts
    (fun a n => primes.any (fun p => bad a p n)) xs
  have hmono : ∀ a, a ∈ shifts →
      xs.countP (fun n => primes.any (fun p => bad a p n)) ≤
        listSumNat (primes.map (fun p => xs.countP (fun n => bad a p n))) := by
    intro a ha
    exact countP_any_le_listSum primes (fun p n => bad a p n) xs
  exact Nat.le_trans h (listSumNat_map_mono shifts _ _ hmono)

#print axioms countP_or_le_add
#print axioms countP_any_le_listSum
#print axioms listSumNat_map_mono
#print axioms countP_shift_prime_union_le

end JSP146.AgentB.Analysis
