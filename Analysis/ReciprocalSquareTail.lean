module

public import Lean

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- One reciprocal-square term is dominated by the corresponding telescoping
reciprocal difference. This is the elementary inequality
`1/q^2 ≤ 1/(q-1) - 1/q`, written after clearing denominators with Nat.div. -/
theorem div_sq_le_telescoping (x q : Nat) (hq : 2 ≤ q) :
    x / (q * q) ≤ x / (q - 1) - x / q := by
  have hqpos : 0 < q := by omega
  have hqpred : 0 < q - 1 := by omega
  have hden : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have hdenpos : 0 < q * (q - 1) := Nat.mul_pos hqpos hqpred
  have hdivmono : x / (q * q) ≤ x / (q * (q - 1)) :=
    Nat.div_le_div_left hden hdenpos
  let a := x / (q * (q - 1))
  let b := x / q
  have hab : a * (q - 1) ≤ b := by
    apply (Nat.le_div_iff_mul_le hqpos).2
    have h := Nat.div_mul_le_self x (q * (q - 1))
    simpa [a, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hb : b * (q - 1) + b ≤ x := by
    calc
      b * (q - 1) + b = b * (q - 1) + b * 1 := by simp
      _ = b * ((q - 1) + 1) := by rw [Nat.mul_add]
      _ = b * q := by rw [Nat.sub_add_cancel (by omega)]
      _ ≤ x := by simpa [b] using Nat.div_mul_le_self x q
  have hsum : (a + b) * (q - 1) ≤ x := by
    calc
      (a + b) * (q - 1) = a * (q - 1) + b * (q - 1) := Nat.add_mul _ _ _
      _ ≤ b + b * (q - 1) := Nat.add_le_add_right hab _
      _ = b * (q - 1) + b := Nat.add_comm _ _
      _ ≤ x := hb
  have hquot : a + b ≤ x / (q - 1) := (Nat.le_div_iff_mul_le hqpred).2 hsum
  have hsub : a ≤ x / (q - 1) - b := by omega
  exact Nat.le_trans hdivmono (by simpa [a, b] using hsub)

/-- Sum of the floor terms `x/(y+1)^2 + ... + x/(y+n)^2`, each paired with
one unit for the progression-count `+1`. -/
def reciprocalSquareTailWithOne (x y : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => reciprocalSquareTailWithOne x y n +
      (x / ((y + n + 1) * (y + n + 1)) + 1)

/-- Finite reciprocal-square tail bound, proved by telescoping:
`sum_{q=y+1}^{y+n} (floor(x/q^2)+1) ≤ floor(x/y)+n`. -/
theorem reciprocalSquareTailWithOne_le
    (x y n : Nat) (hy : 1 ≤ y) :
    reciprocalSquareTailWithOne x y n ≤ x / y - x / (y + n) + n := by
  induction n with
  | zero => simp [reciprocalSquareTailWithOne]
  | succ n ih =>
      let q := y + n + 1
      have hq : 2 ≤ q := by dsimp [q]; omega
      have hterm := div_sq_le_telescoping x q hq
      have hqprev : 0 < y + n := by omega
      have hqminus : q - 1 = y + n := by dsimp [q]
      have hdivmono : x / (y + n + 1) ≤ x / (y + n) :=
        Nat.div_le_div_left (by omega) hqprev
      have hdivmono0 : x / (y + n) ≤ x / y :=
        Nat.div_le_div_left (by omega) (by omega)
      have hterm' : x / (q * q) + 1 ≤
          x / (y + n) - x / (y + n + 1) + 1 := by
        simpa [q, hqminus] using Nat.add_le_add_right hterm 1
      change reciprocalSquareTailWithOne x y n +
        (x / (q * q) + 1) ≤ x / y - x / (y + (n + 1)) + (n + 1)
      calc
        reciprocalSquareTailWithOne x y n + (x / (q * q) + 1)
            ≤ (x / y - x / (y + n) + n) +
              (x / (y + n) - x / (y + n + 1) + 1) := Nat.add_le_add ih hterm'
        _ = x / y - x / (y + n + 1) + (n + 1) := by omega

/-- Coarser form convenient for fixed-cutoff density estimates. -/
theorem reciprocalSquareTailWithOne_le_coarse
    (x y n : Nat) (hy : 1 ≤ y) :
    reciprocalSquareTailWithOne x y n ≤ x / y + n := by
  have h := reciprocalSquareTailWithOne_le x y n hy
  have hsub : x / y - x / (y + n) ≤ x / y := Nat.sub_le _ _
  exact Nat.le_trans h (Nat.add_le_add_right hsub n)

/-- If `N` is an integer square-root bracket for `x`, then the scaled
finite tail is bounded by `2x`. -/
theorem reciprocalSquareTail_scaled_le_two_x
    (x y N : Nat) (hy : 1 ≤ y) (hyN : y ≤ N) (hN : N * N ≤ x) :
    y * reciprocalSquareTailWithOne x y (N - y) ≤ 2 * x := by
  have htail := reciprocalSquareTailWithOne_le_coarse x y (N - y) hy
  have hmul := Nat.mul_le_mul_left y htail
  have hfirst : y * (x / y) ≤ x := Nat.mul_div_le x y
  have hsecond : y * (N - y) ≤ N * N :=
    Nat.mul_le_mul hyN (Nat.sub_le N y)
  calc
    y * reciprocalSquareTailWithOne x y (N - y)
        ≤ y * (x / y + (N - y)) := hmul
    _ = y * (x / y) + y * (N - y) := Nat.mul_add _ _ _
    _ ≤ x + N * N := Nat.add_le_add hfirst hsecond
    _ ≤ x + x := Nat.add_le_add_left hN x
    _ = 2 * x := by omega

/-- An integer strictly below the next square root bracket lies at most at N. -/
theorem le_of_square_lt_of_upper_square
    (y N x : Nat) (hyx : y * y < x) (hxN : x < (N + 1) * (N + 1)) :
    y ≤ N := by
  by_cases h : y ≤ N
  · exact h
  · have h' : N + 1 ≤ y := by omega
    have hmul := Nat.mul_le_mul h' h'
    omega

/-- Granville's dyadic range condition forces the square of `T^A` below x. -/
theorem pow_A_square_lt_of_dyadic
    (T A x : Nat) (hT : 1 ≤ T) (hA : 1 ≤ A)
    (hTx : T ^ (2 * A * (A + 1)) < x) :
    T ^ A * T ^ A < x := by
  have hAplus : 1 ≤ A + 1 := by omega
  have hexp : 2 * A ≤ 2 * A * (A + 1) := by
    calc
      2 * A = (2 * A) * 1 := by omega
      _ ≤ (2 * A) * (A + 1) := Nat.mul_le_mul_left (2 * A) hAplus
  have hTpos : 0 < T := by omega
  calc
    T ^ A * T ^ A = (T ^ A) ^ 2 := by rw [Nat.pow_two]
    _ = T ^ (A * 2) := by rw [Nat.pow_mul]
    _ = T ^ (2 * A) := by congr 1 <;> ac_rfl
    _ ≤ T ^ (2 * A * (A + 1)) := Nat.pow_le_pow_right hTpos hexp
    _ < x := hTx

/-- Under Granville's dyadic range condition, the finite tail of all
integer square-divisor moduli above `T^A` has scaled mass at most `2x`.
This is the arithmetic estimate needed for the bad-gap contribution; primes
are a subset of these integer moduli. -/
theorem dyadic_large_square_tail_scaled_le_two_x
    (T A x N : Nat) (hT : 1 ≤ T) (hA : 1 ≤ A)
    (hTx : T ^ (2 * A * (A + 1)) < x)
    (hN : N * N ≤ x) (hroot : x < (N + 1) * (N + 1)) :
    T ^ A * reciprocalSquareTailWithOne x (T ^ A) (N - T ^ A) ≤ 2 * x := by
  have hyx : T ^ A * T ^ A < x :=
    pow_A_square_lt_of_dyadic T A x hT hA hTx
  have hyN : T ^ A ≤ N := le_of_square_lt_of_upper_square (T ^ A) N x hyx hroot
  have hTpos : 0 < T := by omega
  have hpowpos : 0 < T ^ A := Nat.pow_pos hTpos
  have hypos : 1 ≤ T ^ A := by omega
  exact reciprocalSquareTail_scaled_le_two_x x (T ^ A) N hypos hyN hN

#print axioms div_sq_le_telescoping
#print axioms reciprocalSquareTailWithOne_le
#print axioms reciprocalSquareTailWithOne_le_coarse
#print axioms reciprocalSquareTail_scaled_le_two_x
#print axioms le_of_square_lt_of_upper_square
#print axioms pow_A_square_lt_of_dyadic
#print axioms dyadic_large_square_tail_scaled_le_two_x

end JSP146.AgentB.Analysis
