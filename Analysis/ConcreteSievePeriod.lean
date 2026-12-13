module

public import Analysis.SieveApproximation

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- A common period for all square divisors up to y. Composite factors are
allowed: this is only a period, not the Euler product modulus. -/
def sievePeriod : Nat → Nat
  | 0 => 1
  | y+1 => sievePeriod y * ((y+1)*(y+1))

theorem sievePeriod_pos (y : Nat) : 0 < sievePeriod y := by
  induction y with
  | zero => decide
  | succ y ih => exact Nat.mul_pos ih (Nat.mul_pos (by omega) (by omega))

theorem square_dvd_sievePeriod (p y : Nat) (hp : 1 ≤ p) (hpy : p ≤ y) : p*p ∣ sievePeriod y := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases h : p = y+1
    · subst p; exact Nat.dvd_mul_left _ _
    · have hd := ih (by omega)
      exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)

theorem cutoffSquarefree_modEq (y a b : Nat)
    (h : a % sievePeriod y = b % sievePeriod y) : cutoffSquarefree y a = cutoffSquarefree y b := by
  classical
  unfold cutoffSquarefree
  apply congrArg (fun P : Prop => @decide P (Classical.propDecidable P))
  apply propext
  have hm (p : Nat) (hp : CorePrime p) (hpy : p ≤ y) : a % (p*p) = b % (p*p) := by
    have hd := square_dvd_sievePeriod p y (by have hh := hp.1; omega) hpy
    rw [← Nat.mod_mod_of_dvd a hd, ← Nat.mod_mod_of_dvd b hd, h]
  constructor
  · intro ha p hp hpy hd
    apply ha p hp hpy
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rwa [hm p hp hpy]
  · intro hb p hp hpy hd
    apply hb p hp hpy
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rwa [← hm p hp hpy]

theorem cutoffGap_periodic (y n t : Nat) :
    exactGapIndicator (cutoffSquarefree y) (n+1) t =
    exactGapIndicator (cutoffSquarefree y) (n % sievePeriod y+1) t := by
  have hloc (a : Nat) : cutoffSquarefree y (n+1+a) = cutoffSquarefree y (n % sievePeriod y+1+a) := by
    apply cutoffSquarefree_modEq
    have h : n+1+a = n+(1+a) := by omega
    have h' : n % sievePeriod y+1+a = n % sievePeriod y+(1+a) := by omega
    rw [h,h',Nat.add_mod n (1+a),Nat.add_mod (n % sievePeriod y) (1+a),Nat.mod_mod]
  unfold exactGapIndicator
  have h0 := hloc 0
  simp only [Nat.add_zero] at h0
  rw [h0, hloc t]
  have he : (List.range (t-1)).any (fun j => cutoffSquarefree y (n+1+j+1)) =
      (List.range (t-1)).any (fun j => cutoffSquarefree y (n % sievePeriod y+1+j+1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨j,hj,hv⟩
    · refine ⟨j,hj,?_⟩
      have hh := hloc (j+1)
      simp only [← Nat.add_assoc] at hh
      rwa [← hh]
    · refine ⟨j,hj,?_⟩
      have hh := hloc (j+1)
      simp only [← Nat.add_assoc] at hh
      rwa [hh]
  rw [he]

theorem cutoffGapCount_eq_periodic (x t y : Nat) :
    cutoffGapCount x t y = periodicCount (sievePeriod y) x
      (fun r => exactGapIndicator (cutoffSquarefree y) (r+1) t) := by
  unfold cutoffGapCount periodicCount
  apply List.countP_congr
  intro n hn
  rw [cutoffGap_periodic y n t]

theorem cutoffGapCount_discrepancy (x t y : Nat) :
    cutoffGapCount x t y * sievePeriod y ≤ cutoffGapCount (sievePeriod y) t y*x + sievePeriod y*cutoffGapCount (sievePeriod y) t y ∧
    cutoffGapCount (sievePeriod y) t y*x ≤ cutoffGapCount x t y*sievePeriod y + sievePeriod y*cutoffGapCount (sievePeriod y) t y := by
  rw [cutoffGapCount_eq_periodic, cutoffGapCount_eq_periodic (sievePeriod y)]
  exact periodicCount_discrepancy _ _ _ (sievePeriod_pos y)

/-- Explicit approximation of the true density by an actual periodic
finite-prime sieve. Both sides are scaled integer inequalities. -/
theorem trueGap_periodic_approximation (x t y N : Nat) (hy : 1 ≤ y)
    (hroot : x+t < (N+1)*(N+1)) :
    let q := sievePeriod y
    let c := cutoffGapCount q t y
    let E := (t+1)*(x/y+(N-y))
    trueGapCount x t*q ≤ c*x+q*c+E*q ∧
    c*x ≤ trueGapCount x t*q+q*c+E*q := by
  dsimp
  have he := gap_cutoff_error x t y N hy hroot
  have hp := cutoffGapCount_discrepancy x t y
  have h1 := Nat.mul_le_mul_right (sievePeriod y) he.1
  have h2 := Nat.mul_le_mul_right (sievePeriod y) he.2
  rw [Nat.add_mul] at h1 h2
  omega

#print axioms sievePeriod_pos
#print axioms square_dvd_sievePeriod
#print axioms cutoffSquarefree_modEq
#print axioms cutoffGap_periodic
#print axioms cutoffGapCount_eq_periodic
#print axioms cutoffGapCount_discrepancy
#print axioms trueGap_periodic_approximation
end JSP146.AgentB.Analysis
