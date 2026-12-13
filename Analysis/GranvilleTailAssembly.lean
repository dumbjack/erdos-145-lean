module

public import Lean
public import Analysis.CombinatorialTupleBound
public import Analysis.GranvilleTailCore

@[expose] public section

namespace JSP146.AgentB.Analysis

open JSP146.AgentB.Core

/-- Arithmetic assembly of Granville's two exceptional-gap counts.

`good` is the number of gaps supplying many medium-square witnesses;
`bad` is the remaining number of gaps. `W` bounds the global large-square
incidences and `U` bounds the global CRT tuple incidences. The hypotheses
`T * bad ≤ 10 * W` and `T^A * W ≤ C*x` encode the large-prime-square estimate.
The hypotheses `(T/4)^B * good ≤ U` and `T*U ≤ C*x` encode the ordered-tuple
lower bound and the CRT/prime-sum upper bound. The conclusion is the desired
scaled `x/T^(A+1)` tail estimate, with an explicit constant depending on B.
-/
theorem granville_tail_assembly
    (T A B x C good bad W U : Nat)
    (hT : 4 ≤ T) (hAB : A ≤ B)
    (hbad_witness : T * bad ≤ 10 * W)
    (hbad_total : T ^ A * W ≤ C * x)
    (hgood_tuples : (T / 4) ^ B * good ≤ U)
    (hgood_total : T * U ≤ C * x) :
    T ^ (A + 1) * (good + bad) ≤ (10 * C + 7 ^ B * C) * x := by
  have hTpos : 0 < T := by omega
  have hTquarter : T ≤ 7 * (T / 4) := by omega
  have hquarterPow : T ^ B ≤ 7 ^ B * (T / 4) ^ B := by
    calc
      T ^ B ≤ (7 * (T / 4)) ^ B := Nat.pow_le_pow_left hTquarter B
      _ = 7 ^ B * (T / 4) ^ B := by rw [Nat.mul_pow]
  have hgoodScaled : T ^ (B + 1) * good ≤ 7 ^ B * C * x := by
    have hmul := Nat.mul_le_mul_right good hquarterPow
    have hgood1 : T ^ B * good ≤ 7 ^ B * U := by
      calc
        T ^ B * good ≤ (7 ^ B * (T / 4) ^ B) * good := hmul
        _ = 7 ^ B * ((T / 4) ^ B * good) := by ac_rfl
        _ ≤ 7 ^ B * U := Nat.mul_le_mul_left _ hgood_tuples
    calc
      T ^ (B + 1) * good = T * (T ^ B * good) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ T * (7 ^ B * U) := Nat.mul_le_mul_left T hgood1
      _ = 7 ^ B * (T * U) := by ac_rfl
      _ ≤ 7 ^ B * (C * x) := Nat.mul_le_mul_left _ hgood_total
      _ = 7 ^ B * C * x := by ac_rfl
  have hgoodScaledA : T ^ (A + 1) * good ≤ 7 ^ B * C * x := by
    have hexp : A + 1 ≤ B + 1 := Nat.add_le_add_right hAB 1
    have hpow : T ^ (A + 1) ≤ T ^ (B + 1) := Nat.pow_le_pow_right hTpos hexp
    exact Nat.le_trans (Nat.mul_le_mul_right good hpow) hgoodScaled
  have hbadScaled : T ^ (A + 1) * bad ≤ 10 * C * x := by
    have hmul := Nat.mul_le_mul_left (T ^ A) hbad_witness
    have hpow : T ^ (A + 1) * bad = T ^ A * (T * bad) := by
      rw [Nat.pow_succ]
      ac_rfl
    calc
      T ^ (A + 1) * bad = T ^ A * (T * bad) := hpow
      _ ≤ T ^ A * (10 * W) := hmul
      _ = 10 * (T ^ A * W) := by ac_rfl
      _ ≤ 10 * (C * x) := Nat.mul_le_mul_left 10 hbad_total
      _ = 10 * C * x := by ac_rfl
  calc
    T ^ (A + 1) * (good + bad)
        = T ^ (A + 1) * good + T ^ (A + 1) * bad := Nat.mul_add _ _ _
    _ ≤ 7 ^ B * C * x + 10 * C * x := Nat.add_le_add hgoodScaledA hbadScaled
    _ = (10 * C + 7 ^ B * C) * x := by
      rw [Nat.add_mul]
      ac_rfl

#print axioms granville_tail_assembly

end JSP146.AgentB.Analysis
