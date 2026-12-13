module

public import Analysis.LowCutoffWitness

@[expose] public section
namespace JSP146.AgentB.Analysis
open JSP146.AgentB.Core

theorem low_good_gap_tuple_count (g : List Nat) (T B : Nat)
    (hT : 20*B ≤ T) (hg : T ≤ 10*g.length) :
    (T/20)^B ≤ (distinctWords g B).length := by
  apply distinctWords_lower
  omega

theorem lowGoodWitnesses_lower (T k : Nat) (gs : List (List Nat)) (p : Nat → Nat)
    (hT : 20*(k+1) ≤ T) (hsize : ∀ g ∈ gs, T ≤ 10*g.length) :
    (T/20)^(k+1) * gs.length ≤ (goodWitnesses k gs p).length := by
  simp only [goodWitnesses, List.length_flatMap, List.length_map]
  change (T/20)^(k+1)*gs.length ≤ sumN gs (fun g => (distinctWords g (k+1)).length)
  rw [Nat.mul_comm ((T/20)^(k+1)), ← sumN_const]
  exact sumN_mono _ _ _ (fun g hg => low_good_gap_tuple_count g T (k+1) hT (hsize g hg))
theorem low_tail_assembly
    (T A B x C good bad W U : Nat)
    (hT : 20 ≤ T) (hAB : A ≤ B)
    (hbad_witness : T * bad ≤ 10 * W)
    (hbad_total : T ^ A * W ≤ C * x)
    (hgood_tuples : (T / 20) ^ B * good ≤ U)
    (hgood_total : T * U ≤ C * x) :
    T ^ (A + 1) * (good + bad) ≤ (10 * C + 39 ^ B * C) * x := by
  have hTpos : 0 < T := by omega
  have hTquarter : T ≤ 39 * (T / 20) := by omega
  have hquarterPow : T ^ B ≤ 39 ^ B * (T / 20) ^ B := by
    calc
      T ^ B ≤ (39 * (T / 20)) ^ B := Nat.pow_le_pow_left hTquarter B
      _ = 39 ^ B * (T / 20) ^ B := by rw [Nat.mul_pow]
  have hgoodScaled : T ^ (B + 1) * good ≤ 39 ^ B * C * x := by
    have hmul := Nat.mul_le_mul_right good hquarterPow
    have hgood1 : T ^ B * good ≤ 39 ^ B * U := by
      calc
        T ^ B * good ≤ (39 ^ B * (T / 20) ^ B) * good := hmul
        _ = 39 ^ B * ((T / 20) ^ B * good) := by ac_rfl
        _ ≤ 39 ^ B * U := Nat.mul_le_mul_left _ hgood_tuples
    calc
      T ^ (B + 1) * good = T * (T ^ B * good) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ T * (39 ^ B * U) := Nat.mul_le_mul_left T hgood1
      _ = 39 ^ B * (T * U) := by ac_rfl
      _ ≤ 39 ^ B * (C * x) := Nat.mul_le_mul_left _ hgood_total
      _ = 39 ^ B * C * x := by ac_rfl
  have hgoodScaledA : T ^ (A + 1) * good ≤ 39 ^ B * C * x := by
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
    _ ≤ 39 ^ B * C * x + 10 * C * x := Nat.add_le_add hgoodScaledA hbadScaled
    _ = (10 * C + 39 ^ B * C) * x := by
      rw [Nat.add_mul]
      ac_rfl

theorem lowGapWitness_tail (T A k x N : Nat) (gs bs : List (List Nat)) (p : Nat → Nat)
    (hT : 20*(k+1) ≤ T) (hTlarge : 40000 ≤ T) (hA : 1 ≤ A) (hAB : A ≤ k+1) (hB : k+1 ≤ A+1)
    (hTx : T^(2*A*(A+1)) < x) (hN : N*N ≤ x) (hroot : x < (N+1)*(N+1))
    (hgn : gs.Nodup) (hgg : ∀ g ∈ gs, g.Nodup) (hgd : DisjointLists gs)
    (hgsize : ∀ g ∈ gs, T ≤ 10*g.length)
    (hspan : ∀ g ∈ gs, ∃ L, ∀ a ∈ g, L ≤ a ∧ a < L+2*T)
    (hx : ∀ g ∈ gs, ∀ a ∈ g, a < x)
    (hp : ∀ g ∈ gs, ∀ a ∈ g, CorePrime (p a) ∧ T/100 < p a ∧ p a < T^A ∧ p a^2 ∣ a)
    (hbn : bs.Nodup) (hbg : ∀ g ∈ bs, g.Nodup) (hbd : DisjointLists bs)
    (hbsize : ∀ g ∈ bs, T ≤ 10*g.length)
    (hbw : ∀ g ∈ bs, ∀ m ∈ g, m < x ∧ ∃ q, T^A < q ∧ q*q ∣ m+1) :
    T^(A+1)*(gs.length+bs.length) ≤ (10*(2+400*800^k)+39^(k+1)*(2+400*800^k))*x := by
  obtain ⟨W,hbw',hW⟩ := badWitnesses_bounds T A x N bs (by omega) hA hTx hN hroot hbn hbg hbd hbsize hbw
  have hU := lowGoodWitnesses_scaled_le T A k x gs p hTlarge hB hTx hgn hgg hgd hspan hx hp
  apply low_tail_assembly T A (k+1) x (2+400*800^k) gs.length bs.length W (goodWitnesses k gs p).length
    (by omega) hAB hbw' _ (lowGoodWitnesses_lower T k gs p hT hgsize) _
  · exact Nat.le_trans hW (Nat.mul_le_mul_right x (Nat.le_add_right 2 (400*800^k)))
  · exact Nat.le_trans hU (Nat.mul_le_mul_right x (Nat.le_add_left (400*800^k) 2))


#print axioms low_good_gap_tuple_count
#print axioms lowGoodWitnesses_lower
#print axioms low_tail_assembly
#print axioms lowGapWitness_tail
end JSP146.AgentB.Analysis
