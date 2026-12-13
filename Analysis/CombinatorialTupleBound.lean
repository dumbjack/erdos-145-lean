module

public import Lean

@[expose] public section

namespace JSP146.AgentB.Core

/-- Number of ordered selections of `k` distinct elements from an `n`-element set. -/
def fallingFactorial (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallingFactorial n k * (n - k)

/-- The falling factorial is positive when at least `k` objects are available. -/
theorem fallingFactorial_pos (n k : Nat) (h : k ≤ n) :
    0 < fallingFactorial n k := by
  induction k with
  | zero =>
      simp [fallingFactorial]
  | succ k ih =>
      have hk : k ≤ n := by omega
      have ih' := ih hk
      have hfactor : 0 < n - k := by omega
      simp only [fallingFactorial]
      exact Nat.mul_pos ih' hfactor

/-- The number of ordered distinct `k`-tuples is at most the number of all `k`-tuples. -/
theorem fallingFactorial_le_pow (n k : Nat) :
    fallingFactorial n k ≤ n ^ k := by
  induction k with
  | zero =>
      simp [fallingFactorial]
  | succ k ih =>
      have hfactor : n - k ≤ n := by omega
      calc
        fallingFactorial n (k + 1) = fallingFactorial n k * (n - k) := by
          rfl
        _ ≤ n ^ k * n := Nat.mul_le_mul ih hfactor
        _ = n ^ (k + 1) := by
          rw [Nat.pow_succ]

/-- If `n ≥ 2k`, every factor in the falling factorial is at least `n/2`. -/
theorem fallingFactorial_lower_bound (n k : Nat) (h : 2 * k ≤ n) :
    (n / 2) ^ k ≤ fallingFactorial n k := by
  induction k with
  | zero =>
      simp [fallingFactorial]
  | succ k ih =>
      have h₂ : 2 * k ≤ n := by omega
      have hfactor : n / 2 ≤ n - k := by omega
      have ih' := ih h₂
      calc
        (n / 2) ^ (k + 1) = (n / 2) ^ k * (n / 2) := by
          rw [Nat.pow_succ]
        _ ≤ fallingFactorial n k * (n - k) :=
          Nat.mul_le_mul ih' hfactor
        _ = fallingFactorial n (k + 1) := by
          rfl

/-- A convenient form for a gap interval: at least `T/2` available positions
give at least `(T/4)^B` ordered selections when `T ≥ 4B`. -/
theorem fallingFactorial_lower_bound_of_half
    (T B n : Nat) (hn : T / 2 ≤ n) (hT : 4 * B ≤ T) :
    (T / 4) ^ B ≤ fallingFactorial n B := by
  have hfactor : 2 * B ≤ n := by omega
  have hbase : T / 4 ≤ n / 2 := by omega
  calc
    (T / 4) ^ B ≤ (n / 2) ^ B := by
      exact Nat.pow_le_pow_left hbase B
    _ ≤ fallingFactorial n B :=
      fallingFactorial_lower_bound n B hfactor


/-- A fixed square modulus larger than an interval can divide at most one
integer in that interval. This is the distinct-prime step in Granville's
large-gap tuple count. -/
theorem eq_of_common_square_dvd_of_short_interval
    (p T a b : Nat) (hp : 2 * T < p)
    (hab : a ≤ b) (hwidth : b - a < 2 * T)
    (ha : p * p ∣ a) (hb : p * p ∣ b) :
    a = b := by
  have hp2 : 2 * T < p * p := by
    have hp1 : 1 ≤ p := by omega
    have hmul := Nat.mul_le_mul_left p hp1
    have hple : p ≤ p * p := by simpa using hmul
    exact Nat.lt_of_lt_of_le hp hple
  have hd : p * p ∣ b - a := Nat.dvd_sub hb ha
  by_cases heq : a = b
  · exact heq
  · have hab' : a < b := by omega
    have hpos : 0 < b - a := Nat.sub_pos_of_lt hab'
    have hle : p * p ≤ b - a := Nat.le_of_dvd hpos hd
    omega


#print axioms fallingFactorial_pos
#print axioms fallingFactorial_le_pow
#print axioms fallingFactorial_lower_bound
#print axioms fallingFactorial_lower_bound_of_half
#print axioms eq_of_common_square_dvd_of_short_interval

end JSP146.AgentB.Core
