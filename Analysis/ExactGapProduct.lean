module

public import Analysis.ConcreteLocalProduct

@[expose] public section
namespace JSP146.AgentB.Analysis

noncomputable def patternProduct (y : Nat) (s : List Nat) : Nat :=
  finProd (cutoffPrimes y).length (fun i => (List.range ((primeAt y i)^2)).countP
    (shiftLocal ((primeAt y i)^2) s))

/-- Inclusion-exclusion, with `base` mandatory and every member of `rest`
    forbidden to be squarefree. -/
def patternExpansion (f : List Nat → Int) (base : List Nat) : List Nat → Int
  | [] => f base
  | a::as => patternExpansion f base as - patternExpansion f (a::base) as

noncomputable def patternEvent (y : Nat) (base rest : List Nat) (n : Nat) : Bool :=
  patternGood y base n && !(rest.any (fun a => cutoffSquarefree y (n+a)))

theorem countP_split_bool (xs : List Nat) (f g : Nat → Bool) :
    xs.countP f = xs.countP (fun n => f n && g n) + xs.countP (fun n => f n && !g n) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons]
    cases hf : f a <;> cases hg : g a <;> simp [hf,hg] <;> omega

theorem pattern_count_expansion (y : Nat) (xs : List Nat) (base rest : List Nat) :
    (Int.ofNat (xs.countP (patternEvent y base rest))) =
      patternExpansion (fun s => Int.ofNat (xs.countP (patternGood y s))) base rest := by
  induction rest generalizing base with
  | nil =>
    have he : patternEvent y base [] = patternGood y base := by
      funext n; simp [patternEvent]
    simp [patternExpansion,he]
  | cons a as ih =>
    have hp : (fun n => patternEvent y base as n && cutoffSquarefree y (n+a)) =
        patternEvent y (a::base) as := by
      funext n
      simp only [patternEvent,patternGood,List.all_cons]
      cases cutoffSquarefree y (n+a) <;> cases base.all (fun b => cutoffSquarefree y (n+b)) <;>
        cases as.any (fun b => cutoffSquarefree y (n+b)) <;> rfl
    have hn : (fun n => patternEvent y base as n && !cutoffSquarefree y (n+a)) =
        patternEvent y base (a::as) := by
      funext n
      simp only [patternEvent,List.any_cons]
      cases cutoffSquarefree y (n+a) <;> cases patternGood y base n <;>
        cases as.any (fun b => cutoffSquarefree y (n+b)) <;> rfl
    have h := countP_split_bool xs (patternEvent y base as) (fun n => cutoffSquarefree y (n+a))
    rw [hp,hn] at h
    simp only [patternExpansion]
    rw [← ih base, ← ih (a::base)]
    change (↑(xs.countP (patternEvent y base (a::as))) : Int) =
      ↑(xs.countP (patternEvent y base as)) - ↑(xs.countP (patternEvent y (a::base) as))
    omega

theorem primePeriod_pos (y : Nat) : 0 < primeSievePeriod y := by
  unfold primeSievePeriod
  apply Nat.pow_pos
  exact finProd_pos _ _ (fun i => by have h := (primeAt_prime y i).1; omega)

theorem primePeriod_dvd_sievePeriod (y : Nat) : primeSievePeriod y ∣ sievePeriod y := by
  unfold primeSievePeriod
  apply primeSquareProduct_dvd _ _ _ (primeAt_prime y) (primeAt_injective y)
  intro i
  have h := primeAt_prime y i
  have hy := ((mem_cutoffPrimes y _).1 (List.get_mem _ i)).2
  simpa [Nat.pow_two] using square_dvd_sievePeriod (primeAt y i) y (by have hh := h.1; omega) hy

theorem cutoff_mod_primePeriod (y a b : Nat) (h : a % primeSievePeriod y = b % primeSievePeriod y) :
    cutoffSquarefree y a = cutoffSquarefree y b := by
  classical
  unfold cutoffSquarefree
  apply congrArg (fun P : Prop => @decide P (Classical.propDecidable P))
  apply propext
  have hm (p : Nat) (hp : CorePrime p) (hpy : p ≤ y) : a % (p*p) = b % (p*p) := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_cutoffPrimes y p).2 ⟨hp,hpy⟩)
    have he : primeAt y i = p := hi
    have hd := dvd_finProd_each (cutoffPrimes y).length (fun i => (primeAt y i)^2) i
    rw [finProd_square,he] at hd
    have hdiv : p*p ∣ primeSievePeriod y := by simpa [Nat.pow_two,primeSievePeriod] using hd
    rw [← Nat.mod_mod_of_dvd a hdiv, ← Nat.mod_mod_of_dvd b hdiv,h]
  constructor
  · intro ha p hp hpy hd
    apply ha p hp hpy
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rwa [hm p hp hpy]
  · intro hb p hp hpy hd
    apply hb p hp hpy
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rwa [← hm p hp hpy]

theorem cutoffGap_prime_periodic (y n t : Nat) :
    exactGapIndicator (cutoffSquarefree y) (n+1) t =
    exactGapIndicator (cutoffSquarefree y) (n % primeSievePeriod y+1) t := by
  have hloc (a : Nat) : cutoffSquarefree y (n+1+a) = cutoffSquarefree y (n % primeSievePeriod y+1+a) := by
    apply cutoff_mod_primePeriod
    have h : n+1+a = n+(1+a) := by omega
    have h' : n % primeSievePeriod y+1+a = n % primeSievePeriod y+(1+a) := by omega
    rw [h,h',Nat.add_mod n (1+a),Nat.add_mod (n % primeSievePeriod y) (1+a),Nat.mod_mod]
  unfold exactGapIndicator
  have h0 := hloc 0
  simp only [Nat.add_zero] at h0
  rw [h0, hloc t]
  have he : (List.range (t-1)).any (fun j => cutoffSquarefree y (n+1+j+1)) =
      (List.range (t-1)).any (fun j => cutoffSquarefree y (n % primeSievePeriod y+1+j+1)) := by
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

theorem cutoffGapCount_prime_periodic (x t y : Nat) :
    cutoffGapCount x t y = periodicCount (primeSievePeriod y) x
      (fun r => exactGapIndicator (cutoffSquarefree y) (r+1) t) := by
  unfold cutoffGapCount periodicCount
  apply List.countP_congr
  intro n hn
  rw [cutoffGap_prime_periodic y n t]

theorem exactGap_pattern_event (y n t : Nat) :
    exactGapIndicator (cutoffSquarefree y) (n+1) t =
    patternEvent y [1,t+1] ((List.range (t-1)).map (fun j => j+2)) n := by
  simp only [exactGapIndicator,patternEvent,patternGood,List.all_cons,List.all_nil,
    Bool.and_true,List.any_map,Function.comp_def]
  have h : n+1+t = n+(t+1) := by omega
  rw [h]
  have he : (fun j => cutoffSquarefree y (n+1+j+1)) = (fun j => cutoffSquarefree y (n+(j+2))) := by
    funext j; congr 1; omega
  rw [he]

/-- Numerator of the exact-gap density as a finite alternating sum of
 products of local accepted residues. Positive starts are represented by n+1. -/
theorem exact_gap_finite_product (y t : Nat) :
    Int.ofNat (cutoffGapCount (primeSievePeriod y) t y) =
    patternExpansion (fun s => Int.ofNat (patternProduct y s)) [1,t+1]
      ((List.range (t-1)).map (fun j => j+2)) := by
  unfold cutoffGapCount
  simp only [exactGap_pattern_event]
  rw [pattern_count_expansion]
  have he : (fun s => Int.ofNat ((List.range (primeSievePeriod y)).countP (patternGood y s))) =
      (fun s => Int.ofNat (patternProduct y s)) := by
    funext s
    rw [concrete_pattern_count_product]
    rfl
  rw [he]

/-- Direct error estimate with the true prime-square product period, rather
 than the much larger factorial period. -/
theorem trueGap_prime_product_approximation (x t y N : Nat) (hy : 1 ≤ y)
    (hroot : x+t < (N+1)*(N+1)) :
    let q := primeSievePeriod y
    let c := cutoffGapCount q t y
    let E := (t+1)*(x/y+(N-y))
    trueGapCount x t*q ≤ c*x+q*c+E*q ∧
    c*x ≤ trueGapCount x t*q+q*c+E*q := by
  dsimp
  have he := gap_cutoff_error x t y N hy hroot
  have hp := periodicCount_discrepancy (primeSievePeriod y) x
    (fun r => exactGapIndicator (cutoffSquarefree y) (r+1) t) (primePeriod_pos y)
  rw [← cutoffGapCount_prime_periodic x t y, ← cutoffGapCount_prime_periodic (primeSievePeriod y) t y] at hp
  have h1 := Nat.mul_le_mul_right (primeSievePeriod y) he.1
  have h2 := Nat.mul_le_mul_right (primeSievePeriod y) he.2
  rw [Nat.add_mul] at h1 h2
  omega

#print axioms pattern_count_expansion
#print axioms primePeriod_dvd_sievePeriod
#print axioms cutoff_mod_primePeriod
#print axioms exact_gap_finite_product
#print axioms trueGap_prime_product_approximation
end JSP146.AgentB.Analysis
