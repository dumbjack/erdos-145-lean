module

public import Lean
public import Analysis.PeriodicCount
public import Analysis.CombinatorialTupleBound
public import Analysis.ResidueProgressionBound

@[expose] public section

namespace JSP146.AgentB.Analysis

open JSP146.AgentB.Core

/-- A recursive product over the finite index type `Fin B`, using only Lean core. -/
def finProd : (B : Nat) → (Fin B → Nat) → Nat
  | 0, _ => 1
  | B + 1, f => f ⟨0, Nat.zero_lt_succ B⟩ * finProd B (fun i => f i.succ)

/-- Injectivity stated explicitly so this core-only file does not depend on Mathlib. -/
def InjectiveOnFin {B : Nat} (f : Fin B → Nat) : Prop :=
  ∀ ⦃i j : Fin B⦄, f i = f j → i = j

theorem finProd_pos
    (B : Nat) (p : Fin B → Nat) (hp : ∀ i, 0 < p i) :
    0 < finProd B p := by
  induction B with
  | zero => simp [finProd]
  | succ B ih =>
      change 0 < p ⟨0, Nat.zero_lt_succ B⟩ * finProd B (fun i => p i.succ)
      apply Nat.mul_pos
      · exact hp ⟨0, Nat.zero_lt_succ B⟩
      · exact ih (fun i => p i.succ) (fun i => hp i.succ)

private theorem finProd_le_pow
    (T A B : Nat) (p : Fin B → Nat)
    (hp : ∀ i, p i ≤ T ^ A) :
    finProd B p ≤ (T ^ A) ^ B := by
  induction B with
  | zero => simp [finProd]
  | succ B ih =>
      have hhead : p ⟨0, Nat.zero_lt_succ B⟩ ≤ T ^ A := hp ⟨0, Nat.zero_lt_succ B⟩
      have htail : finProd B (fun i => p i.succ) ≤ (T ^ A) ^ B := by
        apply ih
        intro i
        exact hp i.succ
      simp only [finProd]
      calc
        p ⟨0, Nat.zero_lt_succ B⟩ * finProd B (fun i => p i.succ)
            ≤ T ^ A * (T ^ A) ^ B := Nat.mul_le_mul hhead htail
        _ = (T ^ A) ^ (B + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- In an interval of width `< 2T`, a square divisor `p^2` with `p > 2T`
can occur at most once. -/
theorem large_square_divisor_unique_in_interval
    (p T L a b : Nat) (hp : 2 * T < p)
    (ha : L ≤ a) (hb : L ≤ b)
    (ha' : a < L + 2 * T) (hb' : b < L + 2 * T)
    (hpa : p * p ∣ a) (hpb : p * p ∣ b) :
    a = b := by
  by_cases hab : a ≤ b
  · have hwidth : b - a < 2 * T := by omega
    exact eq_of_common_square_dvd_of_short_interval p T a b hp hab hwidth hpa hpb
  · have hba : b ≤ a := by omega
    have hwidth : a - b < 2 * T := by omega
    have heq := eq_of_common_square_dvd_of_short_interval p T b a hp hba hwidth hpb hpa
    exact heq.symm

/-- Granville's local combinatorial input: if a gap interval contains at
least `T/2` eligible integers and `T ≥ 4B`, then the number of ordered
selections of `B` distinct eligible integers is at least `(T/4)^B`. -/
theorem granville_tuple_lower_bound
    (T B n : Nat) (hn : T / 2 ≤ n) (hT : 4 * B ≤ T) :
    (T / 4) ^ B ≤ fallingFactorial n B :=
  fallingFactorial_lower_bound_of_half T B n hn hT

/-- If distinct positions in a short interval are each assigned a square
of a prime larger than the interval width, then the assigned primes are
pairwise distinct. This is the key injectivity step in Granville's tuple count. -/
theorem large_prime_assignment_injective
    (T L B : Nat) (m p : Fin B → Nat)
    (hspan : ∀ i, L ≤ m i ∧ m i < L + 2 * T)
    (hm_inj : InjectiveOnFin m)
    (hp_large : ∀ i, 2 * T < p i)
    (hdiv : ∀ i, p i * p i ∣ m i) :
    InjectiveOnFin p := by
  intro i j hij
  have hdivj : p i * p i ∣ m j := by
    simpa [hij] using hdiv j
  by_cases horder : m i ≤ m j
  · have hwidth : m j - m i < 2 * T := by
      have hi := (hspan i).1
      have hj := (hspan j).2
      omega
    have heq := eq_of_common_square_dvd_of_short_interval
      (p i) T (m i) (m j) (hp_large i) horder hwidth (hdiv i) hdivj
    exact hm_inj heq
  · have horder' : m j ≤ m i := by omega
    have hwidth : m i - m j < 2 * T := by
      have hj := (hspan j).1
      have hi := (hspan i).2
      omega
    have heq := eq_of_common_square_dvd_of_short_interval
      (p i) T (m j) (m i) (hp_large i) horder' hwidth hdivj (hdiv i)
    exact hm_inj heq.symm

/-- CRT-fiber counting interface: if every candidate below `x` satisfying a
fixed tuple of congruences is in one residue class modulo `M`, then there are
at most `x/M + 1` candidates. This isolates the exact consequence of CRT used
in Granville's Section 6; pairwise-coprime moduli establish `hcrt`. -/
theorem crt_fiber_count_le_div_add_one
    (M x r : Nat) (candidate : Nat → Bool) (hM : 0 < M)
    (hcrt : ∀ n, n < x → candidate n = true → n % M = r % M) :
    (List.range x).countP candidate ≤ x / M + 1 := by
  exact count_subset_residue_class_lt M x r candidate hM hcrt

/-- If the CRT modulus is no larger than the ambient range, the `+1` in the
residue-class count is absorbed into a factor of two. -/
theorem crt_fiber_count_le_two_div
    (M x r : Nat) (candidate : Nat → Bool)
    (hM : 0 < M) (hMx : M ≤ x)
    (hcrt : ∀ n, n < x → candidate n = true → n % M = r % M) :
    (List.range x).countP candidate ≤ 2 * (x / M) := by
  have hcount := crt_fiber_count_le_div_add_one M x r candidate hM hcrt
  have hquot : 1 ≤ x / M := (Nat.le_div_iff_mul_le hM).2 (by omega)
  omega

/-- The square of the product of `B` moduli, each below `T^A`, is bounded by
`T^(2*A*B)`. -/
theorem product_square_bound
    (T A B : Nat) (p : Fin B → Nat)
    (hp : ∀ i, p i < T ^ A) :
    (finProd B p) ^ 2 ≤ (T ^ A) ^ (2 * B) := by
  have hprod : finProd B p ≤ (T ^ A) ^ B := by
    apply finProd_le_pow
    intro i
    exact Nat.le_of_lt (hp i)
  calc
    (finProd B p) ^ 2 ≤ ((T ^ A) ^ B) ^ 2 := Nat.pow_le_pow_left hprod 2
    _ = (T ^ A) ^ (2 * B) := by rw [← Nat.pow_mul]; congr 1 <;> omega

/-- If `B ≤ A+1`, the CRT modulus bound required by Granville follows from
`p_i < T^A` and the dyadic range condition. -/
theorem product_square_lt_x_of_dyadic_range
    (T A B x : Nat) (p : Fin B → Nat)
    (hT : 1 ≤ T) (hB : B ≤ A + 1)
    (hp : ∀ i, p i < T ^ A)
    (hTx : T ^ (2 * A * (A + 1)) < x) :
    (finProd B p) ^ 2 < x := by
  have hprod := product_square_bound T A B p hp
  have hexp : 2 * A * B ≤ 2 * A * (A + 1) :=
    Nat.mul_le_mul_left (2 * A) (by omega)
  have hexp' : A * (2 * B) ≤ 2 * A * (A + 1) := by
    calc
      A * (2 * B) = (2 * A) * B := by ac_rfl
      _ ≤ (2 * A) * (A + 1) := hexp
      _ = 2 * A * (A + 1) := by ac_rfl
  have hpow : (T ^ A) ^ (2 * B) ≤ T ^ (2 * A * (A + 1)) := by
    calc
      (T ^ A) ^ (2 * B) = T ^ (A * (2 * B)) := by rw [← Nat.pow_mul]
      _ ≤ T ^ (2 * A * (A + 1)) := Nat.pow_le_pow_right hT hexp' 
  omega

/-- The full CRT fiber estimate for an ordered tuple of large square divisors.
The only arithmetic input left external to this core theorem is `hcrt`, the
Chinese-remainder uniqueness statement for the distinct prime-square moduli. -/
theorem tuple_crt_fiber_count_le_two_div
    (T A B x r : Nat) (p : Fin B → Nat) (candidate : Nat → Bool)
    (hT : 1 ≤ T) (hB : B ≤ A + 1)
    (hp_pos : ∀ i, 0 < p i)
    (hp_bound : ∀ i, p i < T ^ A)
    (hTx : T ^ (2 * A * (A + 1)) < x)
    (hcrt : ∀ n, n < x → candidate n = true →
      n % ((finProd B p) ^ 2) = r % ((finProd B p) ^ 2)) :
    (List.range x).countP candidate ≤ 2 * (x / ((finProd B p) ^ 2)) := by
  have hprodpos : 0 < finProd B p := finProd_pos B p hp_pos
  have hMpos : 0 < (finProd B p) ^ 2 := Nat.pow_pos hprodpos
  have hMx' := product_square_lt_x_of_dyadic_range T A B x p hT hB hp_bound hTx
  have hMx : (finProd B p) ^ 2 ≤ x := Nat.le_of_lt hMx'
  exact crt_fiber_count_le_two_div ((finProd B p) ^ 2) x r candidate hMpos hMx hcrt

#print axioms granville_tuple_lower_bound
#print axioms large_square_divisor_unique_in_interval
#print axioms large_prime_assignment_injective
#print axioms crt_fiber_count_le_div_add_one
#print axioms crt_fiber_count_le_two_div
#print axioms product_square_bound
#print axioms product_square_lt_x_of_dyadic_range
#print axioms tuple_crt_fiber_count_le_two_div
#print axioms finProd_pos

end JSP146.AgentB.Analysis
