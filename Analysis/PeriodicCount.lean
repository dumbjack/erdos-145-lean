module

public import Lean

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- Count positions `n < N` satisfying a predicate of the residue `n % q`.
The period `q` is explicit; no arithmetic facts about the predicate are assumed. -/
def periodicCount (q N : Nat) (p : Nat → Bool) : Nat :=
  (List.range N).countP (fun n => p (n % q))

/-- Translating a complete residue block by a multiple of its period does not
change its periodic count. -/
private theorem countP_map_periodic (q k r : Nat) (p : Nat → Bool) :
    (List.map (fun n => q * k + n) (List.range r)).countP
        (fun n => p (n % q))
      = (List.range r).countP (fun n => p (n % q)) := by
  rw [List.countP_map]
  congr 1
  funext n
  simp [Nat.add_mod, Nat.mul_mod]

/-- Split a periodic count at a block boundary. -/
private theorem periodicCount_add (q k r : Nat) (p : Nat → Bool) :
    periodicCount q (q * k + r) p =
      periodicCount q (q * k) p + periodicCount q r p := by
  unfold periodicCount
  rw [List.range_add, List.countP_append, countP_map_periodic q k r p]

/-- Every complete block of length `q` contributes exactly the same number
of hits. -/
theorem periodicCount_mul (q k : Nat) (p : Nat → Bool) :
    periodicCount q (q * k) p = k * periodicCount q q p := by
  induction k with
  | zero => simp [periodicCount]
  | succ k ih =>
      rw [Nat.mul_succ, periodicCount_add q k q p, ih]
      calc
        k * periodicCount q q p + periodicCount q q p
            = (k + 1) * periodicCount q q p := by
          rw [Nat.add_mul]
          simp

/-- A partial final block contains no more hits than a complete period. -/
private theorem periodicCount_remainder_le (q r : Nat) (p : Nat → Bool)
    (hr : r < q) :
    periodicCount q r p ≤ periodicCount q q p := by
  unfold periodicCount
  have hdecomp : r + (q - r) = q := Nat.add_sub_of_le (Nat.le_of_lt hr)
  rw [← hdecomp, List.range_add, List.countP_append]
  exact Nat.le_add_right _ _

/-- Uniform discrepancy bound for a periodic set.
If `C` of the `q` residue classes are accepted, then for every `N` the
count in `[0,N)` differs from `C*N/q` by at most one block, expressed
without division as two exact integer inequalities. -/
theorem periodicCount_discrepancy (q N : Nat) (p : Nat → Bool) (hq : 0 < q) :
    periodicCount q N p * q ≤ periodicCount q q p * N + q * periodicCount q q p ∧
    periodicCount q q p * N ≤ periodicCount q N p * q + q * periodicCount q q p := by
  let k := N / q
  let r := N % q
  have hr : r < q := Nat.mod_lt N hq
  have hN : q * k + r = N := Nat.div_add_mod N q
  have hcount : periodicCount q N p = k * periodicCount q q p + periodicCount q r p := by
    rw [← hN, periodicCount_add q k r p, periodicCount_mul q k p]
  have hrem : periodicCount q r p ≤ periodicCount q q p :=
    periodicCount_remainder_le q r p hr
  constructor
  · rw [hcount, ← hN]
    have hremQ : periodicCount q r p * q ≤ q * periodicCount q q p := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left q hrem
    have hbase : q * k * periodicCount q q p ≤
        periodicCount q q p * (q * k + r) := by
      calc
        q * k * periodicCount q q p = periodicCount q q p * (q * k) := by ac_rfl
        _ ≤ periodicCount q q p * (q * k + r) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    calc
      (k * periodicCount q q p + periodicCount q r p) * q
          = (k * periodicCount q q p) * q + periodicCount q r p * q := by
            rw [Nat.add_mul]
      _ = q * k * periodicCount q q p + periodicCount q r p * q := by ac_rfl
      _ ≤ q * k * periodicCount q q p + q * periodicCount q q p :=
        Nat.add_le_add_left hremQ _
      _ ≤ periodicCount q q p * (q * k + r) + q * periodicCount q q p :=
        Nat.add_le_add_right hbase _
  · rw [hcount, ← hN]
    have hremQ : periodicCount q q p * r ≤ q * periodicCount q q p := by
      calc
        periodicCount q q p * r ≤ periodicCount q q p * q :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hr)
        _ = q * periodicCount q q p := Nat.mul_comm _ _
    have hbase : q * k * periodicCount q q p ≤
        (k * periodicCount q q p + periodicCount q r p) * q := by
      calc
        q * k * periodicCount q q p = k * periodicCount q q p * q := by ac_rfl
        _ ≤ (k * periodicCount q q p + periodicCount q r p) * q :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    calc
      periodicCount q q p * (q * k + r)
          = periodicCount q q p * (q * k) + periodicCount q q p * r := by
            rw [Nat.mul_add]
      _ = q * k * periodicCount q q p + periodicCount q q p * r := by ac_rfl
      _ ≤ q * k * periodicCount q q p + q * periodicCount q q p :=
        Nat.add_le_add_left hremQ _
      _ ≤ (k * periodicCount q q p + periodicCount q r p) * q +
          q * periodicCount q q p := Nat.add_le_add_right hbase _

/-- The number of accepted residue classes in one period is itself bounded
by the period. -/
theorem periodicCount_one_period_le (q : Nat) (p : Nat → Bool) :
    periodicCount q q p ≤ q := by
  have h := List.countP_le_length (p := fun n => p (n % q)) (l := List.range q)
  simpa [periodicCount] using h

#print axioms periodicCount_mul
#print axioms periodicCount_discrepancy
#print axioms periodicCount_one_period_le

end JSP146.AgentB.Analysis
