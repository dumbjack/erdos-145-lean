module

public import Analysis.FixedBlockGapBridge

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Product of L consecutive positive integers starting at a. -/
def consecutiveProduct (a L : Nat) : Nat := finProd L (fun i => a+i.val)

/-- The special case of the polynomial radical estimate that suffices here.
A squarefree divisor R need not be identified as the radical itself. The
standard polynomial radical lower bound with loss 2 implies this property.
No ABC implication is asserted in this module. -/
def ConsecutiveSquarefreeDivisorBound : Prop :=
  ∀ L : Nat, 2 ≤ L → ∃ C : Nat, ∀ a : Nat, 0 < a →
    ∃ R : Nat, R ∣ consecutiveProduct a L ∧
      (∀ p, CorePrime p → ¬ p^2 ∣ R) ∧ a^(L-2) ≤ C*R

theorem consecutiveProduct_pos (a L : Nat) (ha : 0 < a) : 0 < consecutiveProduct a L := by
  exact finProd_pos L _ (fun i => by omega)

theorem dvd_consecutiveProduct (a L m : Nat) (hm : a ≤ m ∧ m < a+L) : m ∣ consecutiveProduct a L := by
  let i : Fin L := ⟨m-a,by omega⟩
  have hi : a+i.val=m := by dsimp [i]; omega
  have hd := dvd_finProd_each L (fun i => a+i.val) i
  change a+i.val ∣ consecutiveProduct a L at hd
  rwa [hi] at hd

private theorem finProd_upper (L q : Nat) (p : Fin L → Nat) (h : ∀ i, p i ≤ q) :
    finProd L p ≤ q^L := by
  induction L with
  | zero => simp [finProd]
  | succ L ih =>
    rw [Nat.pow_succ,Nat.mul_comm (q^L),finProd]
    exact Nat.mul_le_mul (h _) (ih _ (fun i => h i.succ))

theorem consecutiveProduct_upper (a L : Nat) (ha : 0 < a) :
    consecutiveProduct a L ≤ (L+1)^L*a^L := by
  calc
    consecutiveProduct a L ≤ ((L+1)*a)^L := by
      apply finProd_upper
      intro i
      have hi := i.isLt
      have hmul := Nat.mul_le_mul_left L (show 1 ≤ a by omega)
      simp only [Nat.mul_one] at hmul
      rw [Nat.add_mul,Nat.one_mul]
      omega
    _ = (L+1)^L*a^L := Nat.mul_pow ..

/-- A squared prime dividing R*q, with R squarefree at p, must divide q. -/
theorem prime_dvd_quotient_of_square_dvd {p R q : Nat} (hp : CorePrime p)
    (hR : ¬ p^2 ∣ R) (hd : p^2 ∣ R*q) : p ∣ q := by
  by_cases h : p ∣ q
  · exact h
  · have hg : Nat.gcd p q = 1 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro d hdp hdq
      rcases hp.2 d hdp with he | he
      · exact he
      · exact False.elim (h (he ▸ hdq))
    have hg2 : Nat.gcd (p^2) q = 1 := Nat.gcd_pow_left_of_gcd_eq_one hg
    have hh := Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd
    rw [hg2,Nat.mul_one] at hh
    exact False.elim (hR hh)

theorem chosenPrimeProduct_mul_squarefree_dvd (B N R : Nat) (p : Fin B → Nat)
    (hp : ∀ i, CorePrime (p i)) (hi : InjectiveOnFin p)
    (hd : ∀ i, p i^2 ∣ N) (hR : R ∣ N) (hs : ∀ p, CorePrime p → ¬ p^2 ∣ R) :
    R*finProd B p ∣ N := by
  obtain ⟨q,hq⟩ := hR
  have hprod : finProd B p ∣ q := by
    apply finProd_dvd_of_pairwise B p q
    · intro i j hij
      exact corePrime_gcd_eq_one (hp i) (hp j) (fun he => hij (hi he))
    · intro i
      apply prime_dvd_quotient_of_square_dvd (hp i) (hs _ (hp i))
      rw [← hq]
      exact hd i
  rw [hq]
  exact Nat.mul_dvd_mul_left R hprod

/-- The polynomial-radical input supplies exactly the fixed-block estimate
used by the pointwise gap theorem, including short blocks of length 0 or 1. -/
theorem fixedBlock_of_consecutiveSquarefreeDivisorBound (h : ConsecutiveSquarefreeDivisorBound) :
    FixedBlockPrimeProductBound := by
  intro L B
  by_cases hL : 2 ≤ L
  · obtain ⟨C,hC⟩ := h L hL
    refine ⟨C*(L+1)^L,?_⟩
    intro a m p ha hm hmi hpi hp hd
    obtain ⟨R,hR,hs,hlo⟩ := hC a ha
    let N := consecutiveProduct a L
    have hN : 0 < N := consecutiveProduct_pos a L ha
    have hp2 : ∀ i, p i^2 ∣ N := fun i => Nat.dvd_trans (hd i) (dvd_consecutiveProduct a L (m i) (hm i))
    have hdiv := chosenPrimeProduct_mul_squarefree_dvd B N R p hp hpi hp2 hR hs
    have hle := Nat.le_of_dvd hN hdiv
    have hupper := consecutiveProduct_upper a L ha
    have he : a^L = a^(L-2)*a^2 := by rw [← Nat.pow_add]; congr 1; omega
    rw [he] at hupper
    have hmul := Nat.mul_le_mul_right (finProd B p) hlo
    have hmul2 := Nat.mul_le_mul_left C hle
    have hmul3 := Nat.mul_le_mul_left C hupper
    have hcalc : a^(L-2)*finProd B p ≤ a^(L-2)*(C*(L+1)^L*a^2) := by
      calc
        a^(L-2)*finProd B p ≤ (C*R)*finProd B p := hmul
        _ = C*(R*finProd B p) := by ac_rfl
        _ ≤ C*N := hmul2
        _ ≤ C*((L+1)^L*(a^(L-2)*a^2)) := hmul3
        _ = a^(L-2)*(C*(L+1)^L*a^2) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcalc (Nat.pow_pos ha)
  · refine ⟨(L+1)^L,?_⟩
    intro a m p ha hm hmi hpi hp hd
    let N := consecutiveProduct a L
    have hN : 0 < N := consecutiveProduct_pos a L ha
    have hp2 : ∀ i, p i^2 ∣ N := fun i => Nat.dvd_trans (hd i) (dvd_consecutiveProduct a L (m i) (hm i))
    have hdiv : finProd B p ∣ N := by
      apply finProd_dvd_of_pairwise B p N
      · intro i j hij
        exact corePrime_gcd_eq_one (hp i) (hp j) (fun he => hij (hpi he))
      · intro i
        exact Nat.dvd_trans (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) (hp2 i)
    exact Nat.le_trans (Nat.le_of_dvd hN hdiv) (Nat.le_trans (consecutiveProduct_upper a L ha)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by omega))))

theorem pointwiseGapPowerBound_of_consecutiveSquarefreeDivisorBound (h : ConsecutiveSquarefreeDivisorBound) : PointwiseGapPowerBound :=
  pointwiseGapPowerBound_of_fixedBlock (fixedBlock_of_consecutiveSquarefreeDivisorBound h)

/-- Original sequence-index integer moment criterion under just the
consecutive-product radical input. -/
theorem sequencePowerMoment_cauchy_of_consecutiveSquarefreeDivisorBound
    (k : Nat) (h : ConsecutiveSquarefreeDivisorBound) :
    FrequencyCauchy (sequenceMomentSum (fun t => t^k)) :=
  sequencePowerMoment_cauchy k (pointwiseGapPowerBound_of_consecutiveSquarefreeDivisorBound h)

/-- Same reduction for general polynomially dominated uniform rational approximants. -/
theorem sequenceApproxMoment_joint_cauchy_of_consecutiveSquarefreeDivisorBound
    (W : Nat → Nat → Nat) (happrox : UniformRationalApprox W)
    (k : Nat) (hbound : ∀ q, 0 < q → ∃ C : Nat, ∀ t, W q t ≤ C*t^k)
    (h : ConsecutiveSquarefreeDivisorBound) :
    ∀ d : Nat, 0 < d → ∃ Q X : Nat, 0 < Q ∧ 0 < X ∧ ∀ r s i j,
      Q ≤ r → Q ≤ s → X ≤ i → X ≤ j →
      FractionClose d (sequenceMomentSum (W r) i) (r*i) (sequenceMomentSum (W s) j) (s*j) :=
  sequenceApproxMoment_joint_cauchy W happrox k hbound (pointwiseGapPowerBound_of_consecutiveSquarefreeDivisorBound h)

#print axioms consecutiveProduct_pos
#print axioms dvd_consecutiveProduct
#print axioms consecutiveProduct_upper
#print axioms prime_dvd_quotient_of_square_dvd
#print axioms chosenPrimeProduct_mul_squarefree_dvd
#print axioms fixedBlock_of_consecutiveSquarefreeDivisorBound
#print axioms pointwiseGapPowerBound_of_consecutiveSquarefreeDivisorBound
#print axioms sequencePowerMoment_cauchy_of_consecutiveSquarefreeDivisorBound
#print axioms sequenceApproxMoment_joint_cauchy_of_consecutiveSquarefreeDivisorBound
end JSP146.AgentB.Analysis
