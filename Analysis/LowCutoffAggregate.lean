module

public import Analysis.ActualGapClassification

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- At T>=40000, the smaller linear cutoff still guarantees square modulus
    greater than the entire dyadic gap width 2T. -/
theorem lowCutoff_square_gt_width (T p : Nat) (hT : 40000 ≤ T) (hp : T/100 < p) :
    2*T < p*p := by
  let y := T/100
  have hy : 400 ≤ y := by dsimp [y]; omega
  have hTy : T ≤ 200*y := by dsimp [y]; omega
  have hpy : y+1 ≤ p := by dsimp [y]; omega
  have hmul := Nat.mul_le_mul hpy hpy
  have hmul2 := Nat.mul_le_mul_left (y+1) (show 400 ≤ y+1 by omega)
  have he : 400*(y+1) ≤ (y+1)*(y+1) := by simpa [Nat.mul_comm] using hmul2
  omega

theorem lowCutoff_distinct_primes (T L B : Nat) (m p : Fin B → Nat)
    (hT : 40000 ≤ T) (hspan : ∀ i, L ≤ m i ∧ m i < L+2*T)
    (hm : InjectiveOnFin m) (hp : ∀ i, T/100 < p i)
    (hd : ∀ i, p i^2 ∣ m i) : InjectiveOnFin p := by
  intro i j hij
  have hj : p i^2 ∣ m j := by simpa [hij] using hd j
  have hlarge : 2*T < p i^2 := by simpa [Nat.pow_two] using lowCutoff_square_gt_width T (p i) hT (hp i)
  by_cases h : m i ≤ m j
  · have hdif := Nat.dvd_sub hj (hd i)
    by_cases he : m i = m j
    · exact hm he
    · have hh := Nat.le_of_dvd (show 0 < m j-m i by omega) hdif
      have hi := hspan i
      have hj' := hspan j
      omega
  · have hdif := Nat.dvd_sub (hd i) hj
    have hh := Nat.le_of_dvd (show 0 < m i-m j by omega) hdif
    have hi := hspan i
    have hj' := hspan j
    omega

/-- Changing the prime cutoff from 2T to floor(T/100) costs only a constant
    depending on k; the power of T in the global estimate is unchanged. -/
theorem lowCutoff_aggregate_count_le (T k x n : Nat)
    (count : (Fin (k+1) → Nat) → (Fin k → Nat) → Nat)
    (hT : 200 ≤ T)
    (hcount : ∀ p ∈ words (moduli (T/100) n) (k+1), ∀ o ∈ words (List.range (4*T)) k,
      count p o ≤ 2 * (x/(finProd (k+1) p)^2)) :
    T * sumN (words (moduli (T/100) n) (k+1))
      (fun p => sumN (words (List.range (4*T)) k) (count p)) ≤ 400*800^k*x := by
  let y := T/100
  let U := sumN (words (moduli y n) (k+1))
      (fun p => sumN (words (List.range (4*T)) k) (count p))
  have hy : 1 ≤ y := by dsimp [y]; omega
  have hTy : T ≤ 200*y := by dsimp [y]; omega
  have h4 : 4*T ≤ 800*y := by omega
  have hu : U ≤ (4*T)^k * 2 * (x/y^(k+1)) := by
    calc
      U ≤ sumN (words (moduli y n) (k+1)) (fun p =>
          sumN (words (List.range (4*T)) k) (fun _ => 2 * (x/(finProd (k+1) p)^2))) :=
        sumN_mono _ _ _ (fun p hp => sumN_mono _ _ _ (hcount p hp))
      _ = ((4*T)^k*2) * sumN (words (moduli y n) (k+1))
            (fun p => x/(finProd (k+1) p)^2) := by
        simp only [sumN_const, offset_words_length, Nat.mul_assoc, ← sumN_mul]
      _ ≤ ((4*T)^k*2) * (x/y^(k+1)) := Nat.mul_le_mul_left _ (tuple_mass_le x y n (k+1) hy)
  have hpow : (4*T)^k ≤ (800*y)^k := Nat.pow_le_pow_left h4 k
  have hfactor : (200*y)*((800*y)^k*2) = (400*800^k)*y^(k+1) := by
    rw [Nat.mul_pow, Nat.pow_succ y]
    calc
      200*y*(800^k*y^k*2) = (200*2)*800^k*(y^k*y) := by ac_rfl
      _ = _ := by rfl
  calc
    T*U ≤ T*((4*T)^k*2*(x/y^(k+1))) := Nat.mul_le_mul_left _ hu
    _ ≤ (200*y)*((800*y)^k*2*(x/y^(k+1))) :=
      Nat.mul_le_mul hTy (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hpow))
    _ = (400*800^k)*(y^(k+1)*(x/y^(k+1))) := by rw [← Nat.mul_assoc,hfactor,Nat.mul_assoc]
    _ ≤ (400*800^k)*x := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

noncomputable def lowCodeTotal (T A k x n : Nat) : Nat :=
  sumN (words (moduli (T/100) n) (k+1)) (fun p =>
    sumN (words (List.range (4*T)) k) (fun o =>
      (List.range x).countP (codeCandidate T A k p o)))

theorem lowCodeTotal_scaled_le (T A k x n : Nat)
    (hT : 200 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x) :
    T * lowCodeTotal T A k x n ≤ 400*800^k*x := by
  unfold lowCodeTotal
  apply lowCutoff_aggregate_count_le T k x n _ hT
  intro p hp o ho
  exact codeCandidate_bound T A k x p o (by omega) hB hTx

#print axioms lowCutoff_square_gt_width
#print axioms lowCutoff_distinct_primes
#print axioms lowCutoff_aggregate_count_le
#print axioms lowCodeTotal_scaled_le
end JSP146.AgentB.Analysis
