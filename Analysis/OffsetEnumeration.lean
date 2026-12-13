module

public import Lean
public import Analysis.OffsetEncoding

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Finite enumeration of ordered words, without identifying permutations. -/
def words (alphabet : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => alphabet.flatMap fun a => (words alphabet k).map fun w => Fin.cases a w

private theorem sum_const_nat (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem words_length (alphabet : List α) (k : Nat) :
    (words alphabet k).length = alphabet.length ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words, List.length_flatMap, List.length_map, ih, sum_const_nat]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem mem_words (alphabet : List α) (k : Nat) (w : Fin k → α)
    (h : ∀ i, w i ∈ alphabet) : w ∈ words alphabet k := by
  induction k with
  | zero =>
    simp only [words, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨w 0, h 0, List.mem_map.mpr ⟨fun i => w i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i

/-- Each non-anchor coordinate is encoded by an integer below 4T. -/
def packOffset (anchor n : Nat) : Nat :=
  2 * offsetMagnitude anchor n + if belowAnchor anchor n then 1 else 0

theorem packOffset_lt (L T anchor n : Nat)
    (ha : L ≤ anchor) (ha' : anchor < L + 2*T)
    (hn : L ≤ n) (hn' : n < L + 2*T) : packOffset anchor n < 4*T := by
  have h := offsetMagnitude_lt_of_common_interval L T anchor n ha ha' hn hn'
  unfold packOffset
  split <;> omega

theorem unpackOffset (anchor n : Nat) :
    decodeOffset anchor (decide (packOffset anchor n % 2 = 1)) (packOffset anchor n / 2) = n := by
  have h := decodeOffset_encode anchor n
  cases hs : belowAnchor anchor n <;> simp [packOffset, hs] at h ⊢ <;>
    simpa [packOffset, hs, show (2 * offsetMagnitude anchor n + 1) / 2 = offsetMagnitude anchor n by omega,
      show (2 * offsetMagnitude anchor n + 1) % 2 = 1 by omega] using h

theorem offset_words_length (T k : Nat) :
    (words (List.range (4*T)) k).length = (4*T)^k := by simp [words_length]

theorem actual_offsets_mem (L T k : Nat) (m : Fin (k+1) → Nat)
    (h : ∀ i, L ≤ m i ∧ m i < L + 2*T) :
    (fun i : Fin k => packOffset (m 0) (m i.succ)) ∈ words (List.range (4*T)) k := by
  apply mem_words
  intro i
  exact List.mem_range.mpr (packOffset_lt L T (m 0) (m i.succ) (h 0).1 (h 0).2 (h i.succ).1 (h i.succ).2)

#print axioms words_length
#print axioms mem_words
#print axioms packOffset_lt
#print axioms unpackOffset
#print axioms offset_words_length
#print axioms actual_offsets_mem
end JSP146.AgentB.Analysis
