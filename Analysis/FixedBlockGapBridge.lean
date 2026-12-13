module

public import Analysis.RationalApproximation
public import Analysis.LowCutoffAggregate

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- A finite-block square-product estimate: the missing polynomial-radical
input, NOT assumed to follow from ABC in this file. The exponent 2 is
independent of block length; C may depend on length and tuple size. -/
def FixedBlockPrimeProductBound : Prop :=
  ∀ L B : Nat, ∃ C : Nat, ∀ a : Nat, ∀ m p : Fin B → Nat,
    0 < a → (∀ i, a ≤ m i ∧ m i < a+L) → InjectiveOnFin m →
    InjectiveOnFin p → (∀ i, CorePrime (p i)) →
    (∀ i, p i ^ 2 ∣ m i) → finProd B p ≤ C*a^2

private theorem complement_count (l : List Nat) (p : Nat → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [List.countP_cons,h] at * <;> omega

/-- Count a union of complete consecutive blocks by their individual bounds. -/
theorem complete_blocks_count_le (p : Nat → Bool) (L Q B : Nat)
    (h : ∀ b, b < Q → (List.range L).countP (fun j => p (L*b+j)) ≤ B) :
    (List.range (L*Q)).countP p ≤ Q*B := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ,List.range_add,List.countP_append,List.countP_map]
    have h1 := ih (fun b hb => h b (by omega))
    have h2 := h Q (by omega)
    rw [Nat.succ_mul]
    exact Nat.add_le_add h1 h2

/-- A long true gap contains B distinct survivors of the small-prime sieve
in ONE block of fixed width 8B, even though the sieve cutoff grows with t. -/
theorem gap_fixed_block_survivors (n t B : Nat) (hB : 0 < B)
    (ht : 40000 ≤ t) (htB : 32*B ≤ t)
    (hg : exactGapIndicator trueSquarefree n t = true) :
    ∃ a : Nat, n < a ∧ a ≤ n+t ∧ ∃ m p : Fin B → Nat,
      (∀ i, a ≤ m i ∧ m i < a+8*B) ∧ InjectiveOnFin m ∧ InjectiveOnFin p ∧
      (∀ i, CorePrime (p i)) ∧ (∀ i, t/100 < p i) ∧ (∀ i, p i^2 ∣ m i) := by
  classical
  let L := 8*B
  let Q := (t-1)/L
  let y := t/100
  let P : Nat → Bool := fun j => cutoffSquarefree y (n+j+1)
  have hL : 0 < L := by dsimp [L]; omega
  have hdiv := Nat.div_add_mod (t-1) L
  have hrem := Nat.mod_lt (t-1) hL
  have hlength : L*Q ≤ t-1 := by dsimp [Q]; omega
  have hlen2 : t ≤ 2*(L*Q) := by dsimp [Q,L] at *; omega
  have hsmall := small_prime_coverage n (L*Q) y (by dsimp [y]; omega)
  have hcomp := complement_count (List.range (L*Q)) P
  simp only [List.length_range] at hcomp
  change 4*(List.range (L*Q)).countP (fun j => !P j) ≤ 3*(L*Q)+4*y at hsmall
  have hlarge : B*Q < (List.range (L*Q)).countP P := by
    have hy : 8*y < L*Q := by dsimp [y]; omega
    have he : L*Q=8*(B*Q) := by dsimp [L]; rw [Nat.mul_assoc]
    omega
  have hex : ∃ b, b < Q ∧ B+1 ≤ (List.range L).countP (fun j => P (L*b+j)) := by
    by_cases h : ∃ b, b < Q ∧ B+1 ≤ (List.range L).countP (fun j => P (L*b+j))
    · exact h
    · exfalso
      have hb : ∀ b, b < Q → (List.range L).countP (fun j => P (L*b+j)) ≤ B := by
        intro b hb
        by_cases hh : B+1 ≤ (List.range L).countP (fun j => P (L*b+j))
        · exact False.elim (h ⟨b,hb,hh⟩)
        · omega
      have hc := complete_blocks_count_le P L Q B hb
      rw [Nat.mul_comm Q B] at hc
      omega
  obtain ⟨b,hb,hcount⟩ := hex
  let l := (List.range L).filter (fun j => P (L*b+j))
  have hl : B+1 ≤ l.length := by simpa [l,List.countP_eq_length_filter] using hcount
  have hnodup : l.Nodup := (List.nodup_range).filter _
  have hw := distinctWords_lower l 1 B (by omega)
  have hne : distinctWords l B ≠ [] := by intro he; rw [he] at hw; simp at hw
  obtain ⟨j,hjword⟩ := List.exists_mem_of_ne_nil _ hne
  have hvalid := distinctWords_valid l B j hnodup hjword
  have hj := hvalid.1
  have hji := hvalid.2
  let a := n+L*b+1
  let m : Fin B → Nat := fun i => a+j i
  have hmem : ∀ i, j i < L ∧ P (L*b+j i) = true := by
    intro i
    have hi := List.mem_filter.mp (hj i)
    exact ⟨List.mem_range.mp hi.1,hi.2⟩
  have hblock : L*(b+1) ≤ L*Q := Nat.mul_le_mul_left L (by omega)
  have hindex : ∀ i, L*b+j i < t-1 := by
    intro i
    have hi := (hmem i).1
    rw [Nat.mul_succ] at hblock
    omega
  have hprime : ∀ i, ∃ p, CorePrime p ∧ y < p ∧ p^2 ∣ m i := by
    intro i
    have hn := actual_gap_interior_not_squarefree n t (L*b+j i) hg (hindex i)
    have hs := (hmem i).2
    have he : n+(L*b+j i)+1=m i := by dsimp [m,a]; omega
    change cutoffSquarefree y (n+(L*b+j i)+1)=true at hs
    rw [he] at hn hs
    have hh := medium_or_large_of_survivor y (y+1) (m i) hs hn
    rcases hh with h | h
    · obtain ⟨p,hp,hpy,_,hd⟩ := of_decide_eq_true h
      exact ⟨p,hp,hpy,by simpa [Nat.pow_two] using hd⟩
    · obtain ⟨p,hp,hpy,hd⟩ := of_decide_eq_true h
      exact ⟨p,hp,by omega,by simpa [Nat.pow_two] using hd⟩
  let p : Fin B → Nat := fun i => Classical.choose (hprime i)
  have hp : ∀ i, CorePrime (p i) ∧ y < p i ∧ p i^2 ∣ m i := fun i => Classical.choose_spec (hprime i)
  have hm : InjectiveOnFin m := by intro i j h; apply hji; dsimp [m] at h; omega
  have hspan : ∀ i, n ≤ m i ∧ m i < n+2*t := by
    intro i
    have hi := hindex i
    dsimp [m,a]; omega
  have hpi := lowCutoff_distinct_primes t n B m p ht hspan hm (fun i => (hp i).2.1) (fun i => (hp i).2.2)
  refine ⟨a,by dsimp [a]; omega,?_,m,p,?_,hm,hpi,fun i => (hp i).1,fun i => (hp i).2.1,fun i => (hp i).2.2⟩
  · dsimp [a]; rw [Nat.mul_succ] at hblock; omega
  · intro i; have hi := (hmem i).1; dsimp [m]; exact ⟨by omega,by omega⟩

/-- Product lower bound for any tuple whose coordinates exceed a common floor. -/
theorem pow_le_finProd (B q : Nat) (p : Fin B → Nat) (h : ∀ i, q ≤ p i) :
    q^B ≤ finProd B p := by
  induction B with
  | zero => simp [finProd]
  | succ B ih =>
    rw [Nat.pow_succ, Nat.mul_comm (q^B), finProd]
    exact Nat.mul_le_mul (h _) (ih _ (fun i => h i.succ))

theorem gap_prime_product_lower (t B : Nat) (p : Fin B → Nat)
    (h : ∀ i, t/100 < p i) : t^B ≤ 100^B * finProd B p := by
  have ht : t ≤ 100*(t/100+1) := by omega
  calc
    t^B ≤ (100*(t/100+1))^B := Nat.pow_le_pow_left ht B
    _ = 100^B*(t/100+1)^B := Nat.mul_pow ..
    _ ≤ 100^B*finProd B p := Nat.mul_le_mul_left _ (pow_le_finProd B _ p (fun i => by have hi := h i; omega))

/-- A square inequality gives a coarse linear estimate without taking roots. -/
theorem le_mul_of_square_le_mul_square (u v K : Nat) (hK : 1 ≤ K)
    (h : u^2 ≤ K*v^2) : u ≤ K*v := by
  by_cases hgood : u ≤ K*v
  · exact hgood
  · have huv : v ≤ u := by
      have hv := Nat.mul_le_mul_right v hK
      simp only [Nat.one_mul] at hv
      omega
    have hu : 0 < u := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right (show K*v < u by omega) hu
    have hle := Nat.mul_le_mul_left (K*v) huv
    have he : K*v^2 = (K*v)*v := by rw [Nat.pow_two,Nat.mul_assoc]
    rw [he,Nat.pow_two] at h
    omega

/-- Exact bridge from a fixed-block prime-square product estimate to the
pointwise all-powers gap control required by the verified moment theorem.
The finite-block input remains a mathematical hypothesis. -/
theorem pointwiseGapPowerBound_of_fixedBlock (h : FixedBlockPrimeProductBound) :
    PointwiseGapPowerBound := by
  intro D
  let B := 4*D+4
  obtain ⟨C,hC⟩ := h (8*B) B
  let K := 100^B*C+1
  let S := 40000+32*B+2*K+1
  refine ⟨S^(2*D)+2*K,?_⟩
  intro n t hn ht hg
  by_cases hsmall : t ≤ S
  · have hp := Nat.pow_le_pow_left hsmall (2*D)
    have h1 : S^(2*D) ≤ S^(2*D)+2*K := Nat.le_add_right _ _
    have h2 := Nat.mul_le_mul_left (S^(2*D)+2*K) (show 1 ≤ n by omega)
    simp only [Nat.mul_one] at h2
    exact Nat.le_trans hp (Nat.le_trans h1 h2)
  · have ht0 : 40000 ≤ t := by dsimp [S] at hsmall; omega
    have htB : 32*B ≤ t := by dsimp [S] at hsmall; omega
    obtain ⟨a,ha,hat,m,p,hm,hmi,hpi,hp,hlarge,hdiv⟩ :=
      gap_fixed_block_survivors n t B (by dsimp [B]; omega) ht0 htB hg
    have hprod := hC a m p (by omega) hm hmi hpi hp hdiv
    have hlow := gap_prime_product_lower t B p hlarge
    have hsq : t^B ≤ K*(n+t)^2 := by
      calc
        t^B ≤ 100^B*finProd B p := hlow
        _ ≤ 100^B*(C*a^2) := Nat.mul_le_mul_left _ hprod
        _ = (100^B*C)*a^2 := by rw [Nat.mul_assoc]
        _ ≤ K*(n+t)^2 := Nat.mul_le_mul (by dsimp [K]; omega) (Nat.pow_le_pow_left hat 2)
    have he : B = (2*D+2)*2 := by dsimp [B]; omega
    rw [he,Nat.pow_mul] at hsq
    have hu := le_mul_of_square_le_mul_square (t^(2*D+2)) (n+t) K (by dsimp [K]; omega) hsq
    have htle : t ≤ n := by
      by_cases hh : t ≤ n
      · exact hh
      · have hpow : t^2 ≤ t^(2*D+2) := Nat.pow_le_pow_right ht (by omega)
        have hnt : n+t ≤ 2*t := by omega
        have hmul := Nat.mul_le_mul_left K hnt
        have hbound : t*t ≤ (2*K)*t := by
          rw [Nat.pow_two] at hpow
          exact Nat.le_trans hpow (Nat.le_trans hu (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul))
        have hb := Nat.le_of_mul_le_mul_right hbound ht
        dsimp [S] at hsmall
        omega
    have hpow : t^(2*D) ≤ t^(2*D+2) := Nat.pow_le_pow_right ht (by omega)
    have hmul := Nat.mul_le_mul_left K (show n+t ≤ 2*n by omega)
    calc
      t^(2*D) ≤ t^(2*D+2) := hpow
      _ ≤ K*(n+t) := hu
      _ ≤ (2*K)*n := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul
      _ ≤ (S^(2*D)+2*K)*n := Nat.mul_le_mul_right n (by omega)

#print axioms complete_blocks_count_le
#print axioms gap_fixed_block_survivors
#print axioms pow_le_finProd
#print axioms gap_prime_product_lower
#print axioms le_mul_of_square_le_mul_square
#print axioms pointwiseGapPowerBound_of_fixedBlock
end JSP146.AgentB.Analysis
