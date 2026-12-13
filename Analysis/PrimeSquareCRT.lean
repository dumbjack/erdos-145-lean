module

public import Lean
public import Analysis.GranvilleTailCore
public import Analysis.OffsetEncoding

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- Core-only ordinary primality, expressed by the divisor characterization. -/
def CorePrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem corePrime_gcd_eq_one {p q : Nat} (hp : CorePrime p) (hq : CorePrime q)
    (hne : p ≠ q) : Nat.gcd p q = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd he
  rcases hp.2 d hd with h | h
  · exact h
  · rcases hq.2 d he with k | k
    · exact k
    · exact False.elim (hne (h.symm.trans k))

theorem gcd_finProd_eq_one (B : Nat) (a : Nat) (q : Fin B → Nat)
    (h : ∀ i, Nat.gcd a (q i) = 1) : Nat.gcd a (finProd B q) = 1 := by
  induction B with
  | zero => simp [finProd]
  | succ B ih =>
    change Nat.gcd a (q 0 * finProd B (fun i => q i.succ)) = 1
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one (h 0)]
    exact ih (fun i => q i.succ) (fun i => h i.succ)

theorem finProd_dvd_of_pairwise (B : Nat) (q : Fin B → Nat) (d : Nat)
    (hc : ∀ i j, i ≠ j → Nat.gcd (q i) (q j) = 1)
    (hd : ∀ i, q i ∣ d) : finProd B q ∣ d := by
  induction B with
  | zero => simp [finProd]
  | succ B ih =>
    have ht : finProd B (fun i => q i.succ) ∣ d :=
      ih (fun i => q i.succ) (fun i j hij => hc i.succ j.succ (by
        intro e; exact hij (Fin.succ_inj.mp e))) (fun i => hd i.succ)
    have hg : Nat.gcd (q 0) (finProd B (fun i => q i.succ)) = 1 :=
      gcd_finProd_eq_one B (q 0) (fun i => q i.succ) (fun i =>
        hc 0 i.succ (by intro e; have v := congrArg Fin.val e; simp at v))
    have hl := Nat.gcd_mul_lcm (q 0) (finProd B (fun i => q i.succ))
    rw [hg, Nat.one_mul] at hl
    change q 0 * finProd B (fun i => q i.succ) ∣ d
    rw [← hl]
    exact Nat.lcm_dvd (hd 0) ht

theorem finProd_square (B : Nat) (p : Fin B → Nat) :
    finProd B (fun i => p i ^ 2) = (finProd B p) ^ 2 := by
  induction B with
  | zero => simp [finProd]
  | succ B ih => simp only [finProd, ih, Nat.mul_pow]

theorem primeSquareProduct_dvd (B : Nat) (p : Fin B → Nat) (d : Nat)
    (hp : ∀ i, CorePrime (p i)) (hi : InjectiveOnFin p)
    (hd : ∀ i, p i ^ 2 ∣ d) : (finProd B p) ^ 2 ∣ d := by
  rw [← finProd_square]
  apply finProd_dvd_of_pairwise B (fun i => p i ^ 2) d _ hd
  intro i j hij
  exact Nat.pow_gcd_pow_of_gcd_eq_one (corePrime_gcd_eq_one (hp i) (hp j)
    (fun e => hij (hi e)))

theorem mod_eq_of_dvd_sub {q n r : Nat} (hnr : n ≤ r) (hd : q ∣ r - n) :
    n % q = r % q := by
  have he : n + (r - n) = r := by omega
  rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

theorem tuple_crt_fiber_of_pairwise (T A B x : Nat) (p : Fin B → Nat)
    (candidate : Nat → Bool) (hT : 1 ≤ T) (hB : B ≤ A + 1)
    (hp : ∀ i, CorePrime (p i)) (hi : InjectiveOnFin p)
    (hbound : ∀ i, p i < T ^ A) (hTx : T ^ (2 * A * (A + 1)) < x)
    (hpair : ∀ n r, n < x → r < x → candidate n = true → candidate r = true →
      n ≤ r → ∀ i, p i ^ 2 ∣ r - n) :
    (List.range x).countP candidate ≤ 2 * (x / ((finProd B p) ^ 2)) := by
  by_cases hex : ∃ r, r < x ∧ candidate r = true
  · obtain ⟨r, hr, hc⟩ := hex
    apply tuple_crt_fiber_count_le_two_div T A B x r p candidate hT hB
      (fun i => by have h := (hp i).1; omega) hbound hTx
    intro n hn hcn
    by_cases hnr : n ≤ r
    · exact mod_eq_of_dvd_sub hnr (primeSquareProduct_dvd B p (r-n) hp hi
        (hpair n r hn hr hcn hc hnr))
    · have hrn : r ≤ n := by omega
      exact (mod_eq_of_dvd_sub hrn (primeSquareProduct_dvd B p (n-r) hp hi
        (hpair r n hr hn hc hcn hrn))).symm
  · have hz : (List.range x).countP candidate = 0 := by
      apply List.countP_eq_zero.mpr
      intro r hr hcr
      exact hex ⟨r, List.mem_range.mp hr, hcr⟩
    simp [hz]

/-- Fixed signed offsets and divisibility determine a CRT fiber. The lower-side
   safety condition excludes truncated subtraction. -/
theorem tuple_crt_fiber_of_offsets (T A B x : Nat) (p : Fin B → Nat)
    (side : Fin B → Bool) (dist : Fin B → Nat) (candidate : Nat → Bool)
    (hT : 1 ≤ T) (hB : B ≤ A + 1)
    (hp : ∀ i, CorePrime (p i)) (hi : InjectiveOnFin p)
    (hbound : ∀ i, p i < T ^ A) (hTx : T ^ (2 * A * (A + 1)) < x)
    (hsafe : ∀ n, n < x → candidate n = true → ∀ i, side i = true → dist i ≤ n)
    (hdiv : ∀ n, n < x → candidate n = true → ∀ i,
      p i ^ 2 ∣ decodeOffset n (side i) (dist i)) :
    (List.range x).countP candidate ≤ 2 * (x / ((finProd B p) ^ 2)) := by
  apply tuple_crt_fiber_of_pairwise T A B x p candidate hT hB hp hi hbound hTx
  intro n r hn hr hcn hcr hnr i
  have he : decodeOffset r (side i) (dist i) - decodeOffset n (side i) (dist i) = r - n := by
    cases hs : side i with
    | false => simp [decodeOffset, hs]; omega
    | true =>
      have hdn := hsafe n hn hcn i hs
      have hdr := hsafe r hr hcr i hs
      simp [decodeOffset, hs]
      omega
  rw [← he]
  exact Nat.dvd_sub (hdiv r hr hcr i) (hdiv n hn hcn i)

#print axioms corePrime_gcd_eq_one
#print axioms gcd_finProd_eq_one
#print axioms finProd_dvd_of_pairwise
#print axioms finProd_square
#print axioms primeSquareProduct_dvd
#print axioms mod_eq_of_dvd_sub
#print axioms tuple_crt_fiber_of_pairwise
#print axioms tuple_crt_fiber_of_offsets
end JSP146.AgentB.Analysis
