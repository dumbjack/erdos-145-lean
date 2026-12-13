module

public import Analysis.FiniteCRTProduct

@[expose] public section
namespace JSP146.AgentB.Analysis

noncomputable def cutoffPrimes (y : Nat) : List Nat := by
  classical
  exact (List.range (y+1)).filter (fun p => decide (CorePrime p))

theorem mem_cutoffPrimes (y p : Nat) : p ∈ cutoffPrimes y ↔ CorePrime p ∧ p ≤ y := by
  classical
  simp only [cutoffPrimes,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₂,by omega⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨by omega,h₁⟩

theorem cutoffPrimes_nodup (y : Nat) : (cutoffPrimes y).Nodup := by
  classical
  exact List.Pairwise.sublist List.filter_sublist List.nodup_range

noncomputable def primeAt (y : Nat) : Fin (cutoffPrimes y).length → Nat := (cutoffPrimes y).get

theorem primeAt_prime (y : Nat) (i : Fin (cutoffPrimes y).length) : CorePrime (primeAt y i) :=
  ((mem_cutoffPrimes y _).1 (List.get_mem _ i)).1

theorem primeAt_injective (y : Nat) : InjectiveOnFin (primeAt y) := by
  intro i j h
  apply Fin.ext
  have hp := List.pairwise_iff_getElem.mp (cutoffPrimes_nodup y)
  by_cases he : i.val = j.val
  · exact he
  · exfalso
    by_cases hij : i.val < j.val
    · exact hp i.val j.val i.isLt j.isLt hij (by simpa [primeAt,List.get_eq_getElem] using h)
    · exact hp j.val i.val j.isLt i.isLt (by omega) (by simpa [primeAt,List.get_eq_getElem] using h.symm)

theorem localTests_true_iff (B : Nat) (q : Fin B → Nat) (f : Fin B → Nat → Bool) (n : Nat) :
    localTests B q f n = true ↔ ∀ i, f i (n%q i) = true := by
  induction B with
  | zero => simp [localTests]
  | succ B ih =>
    simp only [localTests,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,ht⟩ i
      exact Fin.cases h (fun j => ht j) i
    · intro h
      exact ⟨h 0,fun i => h i.succ⟩

/-- Local acceptance of a finite pattern of shifts, excluding square multiples. -/
def shiftLocal (q : Nat) (shifts : List Nat) (r : Nat) : Bool :=
  shifts.all (fun a => !(decide (q ∣ r+a)))

theorem shiftLocal_mod_true_iff (q n : Nat) (shifts : List Nat) :
    shiftLocal q shifts (n%q) = true ↔ ∀ a ∈ shifts, ¬ q ∣ n+a := by
  unfold shiftLocal
  rw [List.all_eq_true]
  have hm (a : Nat) : q ∣ n%q+a ↔ q ∣ n+a := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod (n%q) a,Nat.mod_mod,Nat.add_mod n a]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,hm]

noncomputable def patternGood (y : Nat) (shifts : List Nat) (n : Nat) : Bool :=
  shifts.all (fun a => cutoffSquarefree y (n+a))

theorem patternGood_eq_localTests (y n : Nat) (shifts : List Nat) :
    patternGood y shifts n = localTests (cutoffPrimes y).length
      (fun i => (primeAt y i)^2) (fun i => shiftLocal ((primeAt y i)^2) shifts) n := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [localTests_true_iff]
  unfold patternGood
  rw [List.all_eq_true]
  simp only [shiftLocal_mod_true_iff,cutoffSquarefree,decide_eq_true_eq,Nat.pow_two]
  constructor
  · intro h i a ha
    exact h a ha (primeAt y i) (primeAt_prime y i) ((mem_cutoffPrimes y _).1 (List.get_mem _ i)).2
  · intro h a ha p hp hpy
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_cutoffPrimes y p).2 ⟨hp,hpy⟩)
    have hh := h i a ha
    have he : primeAt y i = p := hi
    rw [he] at hh
    exact hh

noncomputable def primeSievePeriod (y : Nat) : Nat := (finProd (cutoffPrimes y).length (primeAt y))^2

/-- Exact finite Euler-product numerator for simultaneous squarefree shifts.
No assumption of CRT existence or cardinality. -/
theorem concrete_pattern_count_product (y : Nat) (shifts : List Nat) :
    (List.range (primeSievePeriod y)).countP (patternGood y shifts) =
      finProd (cutoffPrimes y).length (fun i => (List.range ((primeAt y i)^2)).countP
        (shiftLocal ((primeAt y i)^2) shifts)) := by
  have he : patternGood y shifts = localTests (cutoffPrimes y).length
      (fun i => (primeAt y i)^2) (fun i => shiftLocal ((primeAt y i)^2) shifts) := by
    funext n; exact patternGood_eq_localTests y n shifts
  rw [he]
  exact primeSquare_local_count_product _ _ _ (primeAt_prime y) (primeAt_injective y)

#print axioms mem_cutoffPrimes
#print axioms primeAt_injective
#print axioms localTests_true_iff
#print axioms shiftLocal_mod_true_iff
#print axioms patternGood_eq_localTests
#print axioms concrete_pattern_count_product
end JSP146.AgentB.Analysis
