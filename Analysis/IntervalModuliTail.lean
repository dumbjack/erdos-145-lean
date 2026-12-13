module

public import Lean
public import Analysis.FiniteUnionBound
public import Analysis.LargeSquareUnionBound
public import Analysis.ReciprocalSquareTail

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- The consecutive integer moduli `y+1,...,y+n`. -/
def intervalModuli (y n : Nat) : List Nat :=
  (List.range n).map (fun i => y + i + 1)

/-- Membership in the consecutive-modulus list. -/
theorem mem_intervalModuli_iff (y n p : Nat) :
    p ∈ intervalModuli y n ↔ y < p ∧ p ≤ y + n := by
  unfold intervalModuli
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨p - y - 1, ?_, ?_⟩
    · omega
    · omega

/-- If a square divisor is no larger than x and x lies below the next
square, then its base is at most the square-root bracket N. -/
theorem le_of_square_le_of_upper_square
    (p N x : Nat) (hp2 : p * p ≤ x) (hx : x < (N + 1) * (N + 1)) :
    p ≤ N := by
  by_cases h : p ≤ N
  · exact h
  · have h' : N + 1 ≤ p := by omega
    have hmul := Nat.mul_le_mul h' h'
    omega

/-- A shifted square divisor of a positive integer at most `x+K` has base
at most N whenever `x+K < (N+1)^2`. -/
theorem shifted_square_divisor_modulus_le_root
    (p m a x K N : Nat) (hm : m < x) (ha : a ≤ K)
    (hdiv : p * p ∣ m + 1 + a)
    (hroot : x + K < (N + 1) * (N + 1)) :
    p ≤ N := by
  have hpos : 0 < m + 1 + a := by omega
  have hp2 : p * p ≤ m + 1 + a := Nat.le_of_dvd hpos hdiv
  have hbound : m + 1 + a ≤ x + K := by omega
  exact le_of_square_le_of_upper_square p N (x + K)
    (Nat.le_trans hp2 hbound) hroot

/-- Every large square divisor in the relevant shifted range is represented
in the finite consecutive-modulus list. -/
theorem mem_intervalModuli_of_shifted_square_divisor
    (p m a x K y N : Nat) (hy : y < p)
    (hm : m < x) (ha : a ≤ K)
    (hdiv : p * p ∣ m + 1 + a)
    (hroot : x + K < (N + 1) * (N + 1)) :
    p ∈ intervalModuli y (N - y) := by
  have hpN := shifted_square_divisor_modulus_le_root p m a x K N hm ha hdiv hroot
  exact (mem_intervalModuli_iff y (N - y) p).2 ⟨hy, by omega⟩

/-- An actual large square divisor therefore makes the finite-modulus `any`
predicate true. -/
theorem shifted_square_divisor_implies_interval_any
    (m a x K y N : Nat) (hm : m < x) (ha : a ≤ K)
    (hroot : x + K < (N + 1) * (N + 1))
    (hex : ∃ p, y < p ∧ p * p ∣ m + 1 + a) :
    (intervalModuli y (N - y)).any (fun p => decide (p * p ∣ m + 1 + a)) = true := by
  rcases hex with ⟨p, hpy, hdiv⟩
  apply (List.any_eq_true).2
  exact ⟨p, mem_intervalModuli_of_shifted_square_divisor p m a x K y N hpy hm ha hdiv hroot,
    decide_eq_true hdiv⟩

/-- The finite list sum distributes over append. -/
theorem listSumNat_append (xs ys : List Nat) :
    listSumNat (xs ++ ys) = listSumNat xs + listSumNat ys := by
  induction xs with
  | nil => simp [listSumNat]
  | cons a xs ih => simp [listSumNat, ih, Nat.add_assoc]

/-- A constant list sum is its length times the constant. -/
theorem listSumNat_map_const {α : Type} (xs : List α) (c : Nat) :
    listSumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [listSumNat]
  | cons a xs ih =>
      simp only [List.map_cons, List.length_cons, listSumNat]
      calc
        c + listSumNat (xs.map (fun _ => c))
            = listSumNat (xs.map (fun _ => c)) + c := Nat.add_comm _ _
        _ = xs.length * c + 1 * c := by rw [ih]; simp
        _ = (xs.length + 1) * c := by rw [Nat.add_mul]

/-- Summing the progression upper bounds over consecutive moduli gives exactly
the telescoping reciprocal-square tail from `ReciprocalSquareTail`. -/
theorem intervalModuli_progression_sum_eq
    (x y n : Nat) :
    listSumNat ((intervalModuli y n).map (fun p => x / (p * p) + 1)) =
      reciprocalSquareTailWithOne x y n := by
  induction n with
  | zero => simp [intervalModuli, listSumNat, reciprocalSquareTailWithOne]
  | succ n ih =>
      rw [intervalModuli, List.range_succ, List.map_append, List.map_append, List.map_map]
      rw [listSumNat_append]
      have ih' : listSumNat ((List.range n).map
          (fun i => x / ((y + i + 1) * (y + i + 1)) + 1)) =
          reciprocalSquareTailWithOne x y n := by
        simpa [intervalModuli, Function.comp_def] using ih
      change listSumNat ((List.range n).map
        (fun i => x / ((y + i + 1) * (y + i + 1)) + 1)) +
        listSumNat (([n].map (fun i => y + i + 1)).map
          (fun p => x / (p * p) + 1)) =
        reciprocalSquareTailWithOne x y (n + 1)
      rw [ih']
      simp [listSumNat, reciprocalSquareTailWithOne]

/-- For one fixed shift, the total number of incidences `p^2 | n+a` over all
moduli `y < p ≤ y+n` is bounded by the reciprocal-square tail. -/
theorem one_shift_square_incidence_sum_le
    (x y n a : Nat) (hy : 1 ≤ y) :
    listSumNat ((intervalModuli y n).map (fun p =>
      (List.range x).countP (fun m => decide (p * p ∣ m + 1 + a)))) ≤
      reciprocalSquareTailWithOne x y n := by
  have hmono : ∀ p, p ∈ intervalModuli y n →
      (List.range x).countP (fun m => decide (p * p ∣ m + 1 + a)) ≤ x / (p * p) + 1 := by
    intro p hp
    have hpgt := (mem_intervalModuli_iff y n p).1 hp
    have hp0 : 0 < p := by omega
    have hmod0 : 0 < p * p := Nat.mul_pos hp0 hp0
    exact count_subset_residue_class_lt (p * p) x
      (p * p - (a + 1) % (p * p)) (fun m => decide (p * p ∣ m + 1 + a)) hmod0 (by
        intro m hm hdiv
        exact (residue_of_dvd_shift (p * p) (a + 1) m hmod0).1
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (of_decide_eq_true hdiv)))
  calc
    listSumNat ((intervalModuli y n).map (fun p =>
      (List.range x).countP (fun m => decide (p * p ∣ m + 1 + a))))
        ≤ listSumNat ((intervalModuli y n).map (fun p => x / (p * p) + 1)) :=
          listSumNat_map_mono (intervalModuli y n) _ _ hmono
    _ = reciprocalSquareTailWithOne x y n := intervalModuli_progression_sum_eq x y n

/-- Finite-union bound for all shifted square divisors with moduli in a
consecutive range. This is the H1 large-prime truncation estimate in a finite
form, and it also majorizes the bad-gap large-square incidence count in H2. -/
theorem shifted_square_union_interval_count_le
    (shifts : List Nat) (x y n : Nat) (hy : 1 ≤ y) :
    (List.range x).countP (fun m =>
      shifts.any (fun a => (intervalModuli y n).any
        (fun p => decide (p * p ∣ m + 1 + a)))) ≤
      shifts.length * reciprocalSquareTailWithOne x y n := by
  have hunion := countP_shift_prime_union_le shifts (intervalModuli y n)
    (List.range x) (fun a p m => decide (p * p ∣ m + 1 + a))
  have hmono : ∀ a, a ∈ shifts →
      listSumNat ((intervalModuli y n).map (fun p =>
        (List.range x).countP (fun m => decide (p * p ∣ m + 1 + a)))) ≤
      reciprocalSquareTailWithOne x y n := by
    intro a ha
    exact one_shift_square_incidence_sum_le x y n a hy
  have hsum := listSumNat_map_mono shifts _ _ hmono
  calc
    (List.range x).countP (fun m =>
      shifts.any (fun a => (intervalModuli y n).any
        (fun p => decide (p * p ∣ m + 1 + a))))
        ≤ listSumNat (shifts.map (fun a => listSumNat ((intervalModuli y n).map
            (fun p => (List.range x).countP (fun m => decide (p * p ∣ m + 1 + a)))))) := hunion
    _ ≤ listSumNat (shifts.map (fun _ => reciprocalSquareTailWithOne x y n)) := hsum
    _ = shifts.length * reciprocalSquareTailWithOne x y n :=
      listSumNat_map_const shifts _

/-- Scaled form of the finite shifted-square union estimate. -/
theorem shifted_square_union_interval_scaled_le
    (shifts : List Nat) (x y N : Nat)
    (hy : 1 ≤ y) (hyN : y ≤ N) (hN : N * N ≤ x) :
    y * (List.range x).countP (fun m =>
      shifts.any (fun a => (intervalModuli y (N - y)).any
        (fun p => decide (p * p ∣ m + 1 + a)))) ≤ 2 * shifts.length * x := by
  have hcount := shifted_square_union_interval_count_le shifts x y (N - y) hy
  have htail := reciprocalSquareTail_scaled_le_two_x x y N hy hyN hN
  calc
    y * (List.range x).countP (fun m =>
      shifts.any (fun a => (intervalModuli y (N - y)).any
        (fun p => decide (p * p ∣ m + 1 + a))))
        ≤ y * (shifts.length * reciprocalSquareTailWithOne x y (N - y)) :=
          Nat.mul_le_mul_left y hcount
    _ = shifts.length * (y * reciprocalSquareTailWithOne x y (N - y)) := by ac_rfl
    _ ≤ shifts.length * (2 * x) := Nat.mul_le_mul_left _ htail
    _ = 2 * shifts.length * x := by ac_rfl

/-- Granville's dyadic cutoff gives a uniform `2x` scaled bound for the union
of all large-square divisibility events over any fixed finite shift set. -/
theorem dyadic_shifted_square_union_scaled_le
    (shifts : List Nat) (T A x N : Nat)
    (hT : 1 ≤ T) (hA : 1 ≤ A)
    (hTx : T ^ (2 * A * (A + 1)) < x)
    (hN : N * N ≤ x) (hroot : x < (N + 1) * (N + 1)) :
    T ^ A * (List.range x).countP (fun m =>
      shifts.any (fun a => (intervalModuli (T ^ A) (N - T ^ A)).any
        (fun p => decide (p * p ∣ m + 1 + a)))) ≤ 2 * shifts.length * x := by
  have hyx := pow_A_square_lt_of_dyadic T A x hT hA hTx
  have hyN := le_of_square_lt_of_upper_square (T ^ A) N x hyx hroot
  have hTpos : 0 < T := by omega
  have hypos : 1 ≤ T ^ A := by
    have h := Nat.pow_pos (n := A) hTpos
    omega
  exact shifted_square_union_interval_scaled_le shifts x (T ^ A) N hypos hyN hN

#print axioms mem_intervalModuli_iff
#print axioms le_of_square_le_of_upper_square
#print axioms shifted_square_divisor_modulus_le_root
#print axioms mem_intervalModuli_of_shifted_square_divisor
#print axioms shifted_square_divisor_implies_interval_any
#print axioms intervalModuli_progression_sum_eq
#print axioms one_shift_square_incidence_sum_le
#print axioms shifted_square_union_interval_count_le
#print axioms shifted_square_union_interval_scaled_le
#print axioms dyadic_shifted_square_union_scaled_le

end JSP146.AgentB.Analysis
