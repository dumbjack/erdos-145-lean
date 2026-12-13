module

public import Analysis.TupleMass

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Full code has zero at its anchor; only k non-anchor codes are enumerated. -/
def fullCode {k : Nat} (o : Fin k → Nat) : Fin (k+1) → Nat := Fin.cases 0 o

def codeSide (c : Nat) : Bool := decide (c % 2 = 1)

def codeDist (c : Nat) : Nat := c / 2

/-- This is the actual CRT fiber predicate, not an assumed upper bound. -/
noncomputable def codeCandidate (T A k : Nat) (p : Fin (k+1) → Nat)
    (o : Fin k → Nat) (r : Nat) : Bool := by
  classical
  exact decide ((∀ i, CorePrime (p i) ∧ p i < T^A) ∧ InjectiveOnFin p ∧
    (∀ i, codeSide (fullCode o i) = true → codeDist (fullCode o i) ≤ r) ∧
    (∀ i, p i^2 ∣ decodeOffset r (codeSide (fullCode o i)) (codeDist (fullCode o i))))

theorem codeCandidate_bound (T A k x : Nat) (p : Fin (k+1) → Nat) (o : Fin k → Nat)
    (hT : 1 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x) :
    (List.range x).countP (codeCandidate T A k p o) ≤ 2 * (x/(finProd (k+1) p)^2) := by
  classical
  by_cases h : (∀ i, CorePrime (p i) ∧ p i < T^A) ∧ InjectiveOnFin p
  · apply tuple_crt_fiber_of_offsets T A (k+1) x p
      (fun i => codeSide (fullCode o i)) (fun i => codeDist (fullCode o i)) _
      hT hB (fun i => (h.1 i).1) h.2 (fun i => (h.1 i).2) hTx
    · intro r hr hc i hi
      have hh := of_decide_eq_true hc
      exact hh.2.2.1 i hi
    · intro r hr hc i
      have hh := of_decide_eq_true hc
      exact hh.2.2.2 i
  · have hz : (List.range x).countP (codeCandidate T A k p o) = 0 := by
      apply List.countP_eq_zero.mpr
      intro r hr hc
      have hh := of_decide_eq_true hc
      exact h ⟨hh.1, hh.2.1⟩
    simp [hz]

noncomputable def codeTotal (T A k x n : Nat) : Nat :=
  sumN (words (moduli (2*T) n) (k+1)) (fun p =>
    sumN (words (List.range (4*T)) k) (fun o =>
      (List.range x).countP (codeCandidate T A k p o)))

theorem codeTotal_scaled_le (T A k x n : Nat)
    (hT : 1 ≤ T) (hB : k+1 ≤ A+1) (hTx : T^(2*A*(A+1)) < x) :
    T * codeTotal T A k x n ≤ 2^k*x := by
  unfold codeTotal
  apply aggregate_code_count_le T k x n _ hT
  intro p hp o ho
  exact codeCandidate_bound T A k x p o hT hB hTx

/-- Actual tuples give an admitted code and anchor, including the no-truncation condition. -/
theorem actual_tuple_candidate (T A k L : Nat) (m p : Fin (k+1) → Nat)
    (hspan : ∀ i, L ≤ m i ∧ m i < L+2*T)
    (hm : InjectiveOnFin m) (hp : ∀ i, CorePrime (p i))
    (hlarge : ∀ i, 2*T < p i) (hbound : ∀ i, p i < T^A)
    (hdiv : ∀ i, p i^2 ∣ m i) :
    codeCandidate T A k p (fun i => packOffset (m 0) (m i.succ)) (m 0) = true := by
  classical
  have hi := large_prime_assignment_injective T L (k+1) m p hspan hm hlarge
    (fun i => by simpa [Nat.pow_two] using hdiv i)
  unfold codeCandidate
  apply decide_eq_true
  refine ⟨fun i => ⟨hp i, hbound i⟩, hi, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fullCode, codeSide, codeDist]
    · simp only [fullCode, Fin.cases_succ]
      intro hs
      have h : packOffset (m 0) (m j.succ) / 2 = offsetMagnitude (m 0) (m j.succ) := by
        unfold packOffset
        split <;> omega
      rw [codeDist, h]
      unfold offsetMagnitude
      by_cases hh : m j.succ < m 0
      · simp [hh]
      · have hfalse : belowAnchor (m 0) (m j.succ) = false := by simp [belowAnchor, hh]
        simp [codeSide, packOffset, hfalse] at hs
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [fullCode, codeSide, codeDist, decodeOffset] using hdiv 0
    · change p j.succ ^ 2 ∣ decodeOffset (m 0) (decide (packOffset (m 0) (m j.succ) % 2 = 1)) (packOffset (m 0) (m j.succ) / 2)
      rw [unpackOffset]
      exact hdiv j.succ

#print axioms codeCandidate_bound
#print axioms codeTotal_scaled_le
#print axioms actual_tuple_candidate
end JSP146.AgentB.Analysis
