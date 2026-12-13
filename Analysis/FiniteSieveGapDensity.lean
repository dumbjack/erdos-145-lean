module

public import Lean
public import Analysis.PeriodicCount
public import Analysis.InclusionExclusionCore

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- The exact-gap event induced by a finite periodic local sieve modulo `q`.
`localGood r` says that residue `r` survives the chosen finite set of local
square-divisibility obstructions. -/
def finiteSieveGapPredicate (q t : Nat) (localGood : Nat → Bool) : Nat → Bool :=
  fun r => exactGapIndicator (fun n => localGood (n % q)) r t

/-- Number of starts below `N` whose finite-sieve gap is exactly `t`. -/
def finiteSieveGapCount (q N t : Nat) (localGood : Nat → Bool) : Nat :=
  periodicCount q N (finiteSieveGapPredicate q t localGood)

/-- For a fixed finite sieve, the exact-gap count has a uniform one-period
discrepancy bound. This is the finite-cutoff version of H1. -/
theorem finiteSieveGap_discrepancy
    (q N t : Nat) (localGood : Nat → Bool) (hq : 0 < q) :
    finiteSieveGapCount q N t localGood * q ≤
        finiteSieveGapCount q q t localGood * N +
          q * finiteSieveGapCount q q t localGood ∧
    finiteSieveGapCount q q t localGood * N ≤
        finiteSieveGapCount q N t localGood * q +
          q * finiteSieveGapCount q q t localGood := by
  exact periodicCount_discrepancy q N (finiteSieveGapPredicate q t localGood) hq

/-- The one-period local gap density is the inclusion-exclusion expansion over
all interior shifts. This is the finite version of Granville's `delta_t`
formula; the finite sieve is encoded in `localGood`. -/
theorem finiteSieveGap_inclusion_exclusion
    (q t : Nat) (localGood : Nat → Bool) :
    Int.ofNat (finiteSieveGapCount q q t localGood) =
      listSumInt ((List.range q).map (fun r =>
        inclusionExclusionAt
          (localGood (r % q) && localGood ((r + t) % q))
          ((List.range (t - 1)).map (fun j => localGood ((r + j + 1) % q))))) := by
  have hcount : finiteSieveGapCount q q t localGood =
      (List.range q).countP (fun n =>
        exactGapIndicator (fun n => localGood (n % q)) n t) := by
    unfold finiteSieveGapCount periodicCount finiteSieveGapPredicate
    apply List.countP_congr
    intro n hn
    simp [Nat.mod_eq_of_lt (List.mem_range.mp hn)]
  rw [hcount]
  exact exactGap_count_inclusion_exclusion
    (fun n => localGood (n % q)) t (List.range q)

#print axioms finiteSieveGap_discrepancy
#print axioms finiteSieveGap_inclusion_exclusion

end JSP146.AgentB.Analysis
