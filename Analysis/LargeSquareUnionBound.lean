module

public import Lean
public import Analysis.ResidueProgressionBound
public import Analysis.FiniteUnionBound

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- Finite union bound for shifted square divisibility.
For each shift `a` and modulus `p`, the integers `n < x` for which
`p^2 | n+a` are assumed to lie in one residue class modulo `p^2`.
The resulting count is bounded by the sum of the individual progression
bounds. The hypothesis `hres` is the elementary modular-residue bridge. -/
theorem shifted_large_square_union_count_le
    (shifts moduli : List Nat) (x : Nat)
    (residue : Nat → Nat → Nat)
    (hpos : ∀ p, p ∈ moduli → 0 < p)
    (hres : ∀ a p n, n < x → p * p ∣ n + a →
      n % (p * p) = residue a p % (p * p)) :
    (List.range x).countP (fun n =>
      shifts.any (fun a => moduli.any (fun p => decide (p * p ∣ n + a)))) ≤
    listSumNat (shifts.map (fun a =>
      listSumNat (moduli.map (fun p => x / (p * p) + 1)))) := by
  have hunion := countP_shift_prime_union_le shifts moduli (List.range x)
    (fun a p n => decide (p * p ∣ n + a))
  have houter : ∀ a, a ∈ shifts →
      listSumNat (moduli.map (fun p =>
        (List.range x).countP (fun n => decide (p * p ∣ n + a)))) ≤
      listSumNat (moduli.map (fun p => x / (p * p) + 1)) := by
    intro a ha
    apply listSumNat_map_mono
    intro p hp
    have hp0 : 0 < p := hpos p hp
    have hmod0 : 0 < p * p := Nat.mul_pos hp0 hp0
    exact count_subset_residue_class_lt (p * p) x (residue a p)
      (fun n => decide (p * p ∣ n + a)) hmod0 (by
        intro n hn hdiv
        exact hres a p n hn
          (of_decide_eq_true hdiv))
  exact Nat.le_trans hunion (listSumNat_map_mono shifts _ _ houter)

/-- Divisibility of a shifted integer by `q` is exactly one residue class
for the unshifted variable. -/
theorem residue_of_dvd_shift (q a n : Nat) (hq : 0 < q) :
    q ∣ n + a ↔ n % q = (q - a % q) % q := by
  have ha : a % q < q := Nat.mod_lt a hq
  have hn : n % q < q := Nat.mod_lt n hq
  constructor
  · intro hd
    have hmod : (n + a) % q = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod] at hmod
    have hcase := (Nat.mod_eq_iff (a := n % q + a % q) (b := q) (c := 0)).1 hmod
    rcases hcase with hbad | ⟨hqpos, k, hk⟩
    · omega
    · have hsum : n % q + a % q < 2 * q := by omega
      have hkbound : k ≤ 1 := by
        by_cases hk' : k ≤ 1
        · exact hk'
        · have hk2 : 2 ≤ k := by omega
          have hmul := Nat.mul_le_mul_left q hk2
          omega
      cases k with
      | zero =>
          simp at hk
          have hn0 : n % q = 0 := by omega
          have ha0 : a % q = 0 := by omega
          simp [hn0, ha0]
      | succ k =>
          have hk0 : k = 0 := by omega
          subst k
          simp at hk
          have haneq : 0 < a % q := by omega
          have hval : n % q = q - a % q := by omega
          have hrlt : q - a % q < q := by omega
          rw [Nat.mod_eq_of_lt hrlt, hval]
  · intro hres
    have hr : (q - a % q) % q = n % q := hres.symm
    by_cases ha0 : a % q = 0
    · have hn0 : n % q = 0 := by simpa [ha0] using hres
      have hmod : (n + a) % q = 0 := by
        rw [Nat.add_mod, ha0, hn0]
        simp
      exact Nat.dvd_of_mod_eq_zero hmod
    · have hsub : q - a % q < q := by omega
      have hsub' : (q - a % q) % q = q - a % q := Nat.mod_eq_of_lt hsub
      have hval : n % q = q - a % q := by simpa [hsub'] using hr.symm
      have hsum : n % q + a % q = q := by omega
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hsum]
      simp

/-- Concrete large-square union bound. No separate residue-class hypothesis is
needed: each condition `p^2 | n+a` is explicitly represented by the residue
`-a mod p^2`. -/
theorem shifted_square_divisor_union_count_le
    (shifts moduli : List Nat) (x : Nat)
    (hpos : ∀ p, 0 < p) :
    (List.range x).countP (fun n =>
      shifts.any (fun a => moduli.any (fun p => decide (p * p ∣ n + a)))) ≤
    listSumNat (shifts.map (fun a =>
      listSumNat (moduli.map (fun p => x / (p * p) + 1)))) := by
  apply shifted_large_square_union_count_le shifts moduli x
    (fun a p => p * p - a % (p * p)) (fun p _ => hpos p)
  intro a p n hn hdiv
  exact (residue_of_dvd_shift (p * p) a n
    (Nat.mul_pos (hpos p) (hpos p))).1 hdiv

#print axioms shifted_large_square_union_count_le
#print axioms residue_of_dvd_shift
#print axioms shifted_square_divisor_union_count_le

end JSP146.AgentB.Analysis
