module

public import Analysis.CanonicalABC
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Preimage

@[expose] public section

open scoped BigOperators
open Filter
namespace JSP146.AgentB.Analysis

theorem squarefreeSet_infinite : {n : ℕ | Squarefree n}.Infinite := by
  rw [← squarefreeSequence_range]
  exact Set.infinite_range_of_injective squarefreeSequence_strictMono.injective

theorem nth_squarefree_eq_sequence : Nat.nth Squarefree = squarefreeSequence :=
  squarefreeEnumeration_unique _ (Nat.nth_strictMono squarefreeSet_infinite)
    (Nat.range_nth_of_infinite squarefreeSet_infinite)

theorem squarefree_count_eq_natCount (x : ℕ) : trueGapCount x 0 = Nat.count Squarefree (x+1) := by
  classical
  induction x with
  | zero => simp [trueGapCount, Nat.count_succ]
  | succ x ih =>
    rw [Nat.count_succ, ← ih]
    unfold trueGapCount
    rw [List.range_succ, List.countP_append]
    have hb : exactGapIndicator trueSquarefree (x+1) 0 = trueSquarefree (x+1) := by simp [exactGapIndicator]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    rw [hb]
    by_cases h : Squarefree (x+1)
    · have h' := (trueSquarefree_iff_squarefree _).mpr h
      simp [h,h']
    · have h' : trueSquarefree (x+1) = false := by
        cases he : trueSquarefree (x+1)
        · rfl
        · exact False.elim (h ((trueSquarefree_iff_squarefree _).mp he))
      simp [h,h']

/-- Density exists unconditionally (the positive-integer squarefree density). -/
theorem squarefree_density_tendsto : ∃ δ : ℝ,
    Tendsto (fun x : ℕ => (trueGapCount x 0 : ℝ)/(x:ℝ)) atTop (nhds δ) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε : ℝ)
  have hd0 : 0 < d := by
    have hp : (0:ℝ) < 1/ε := one_div_pos.mpr hε
    exact_mod_cast (lt_trans hp hd)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hsmall : 1/(d:ℝ) < ε := by
    apply (div_lt_iff₀ hd').mpr
    have hh := (div_lt_iff₀ hε).mp hd
    linarith only [hh]
  obtain ⟨X,hX,hc⟩ := trueGap_density_cauchy d 0 hd0
  refine ⟨X, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (fractionClose_real hd0 (lt_of_lt_of_le hX hi) (lt_of_lt_of_le hX hj) (hc i j hi hj)) hsmall

theorem squarefreeCount_tendsto_atTop : Tendsto (fun x : ℕ => trueGapCount x 0) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 64 (8*b))] with x hx
  have h := squarefree_count_lower x (le_trans (le_max_left _ _) hx)
  have hb := le_trans (le_max_right 64 (8*b)) hx
  omega

/-- Natural-cutoff expression indexed by the exact number of squarefree starts. -/
noncomputable def nthCutoff (x : ℕ) : Finset ℕ :=
  (Finset.Icc 0 x).preimage (Nat.nth Squarefree) (Nat.nth_injective squarefreeSet_infinite).injOn

theorem nthCutoff_eq_range (x : ℕ) : nthCutoff x = Finset.range (trueGapCount x 0) := by
  ext i
  rw [nthCutoff, Finset.mem_preimage, Finset.mem_Icc, Finset.mem_range, squarefree_count_eq_natCount]
  simp only [zero_le, true_and]
  rw [Nat.lt_nth_iff_count_lt squarefreeSet_infinite]
  change Nat.nth Squarefree i ≤ x ↔ Nat.nth Squarefree i < x+1
  omega

theorem nthGap_cast (i : ℕ) :
    ((squarefreeSequence (i+1) - squarefreeSequence i : ℕ):ℝ) =
      (Nat.nth Squarefree (i+1):ℝ) - (Nat.nth Squarefree i:ℝ) := by
  rw [nth_squarefree_eq_sequence, Nat.cast_sub (squarefreeSequence_step i).le]

noncomputable def cutoffMomentNat (α : ℝ) (x : ℕ) : ℝ :=
  1/(x:ℝ) * ∑ i ∈ nthCutoff x, ((Nat.nth Squarefree (i+1):ℝ) - (Nat.nth Squarefree i:ℝ))^α

/-- Reweight the converging sequence average by the converging density. -/
theorem cutoffMomentNat_tendsto (hABC : ABCConjecture) (α : ℝ) (hα : 0 ≤ α) :
    ∃ l : ℝ, Tendsto (cutoffMomentNat α) atTop (nhds l) := by
  obtain ⟨a,ha⟩ := squarefree_real_moment_of_ABC (standardABC_of_ABCConjecture hABC) α hα
  obtain ⟨δ,hδ⟩ := squarefree_density_tendsto
  let f := fun n : ℕ => (∑ j ∈ Finset.range n, ((squarefreeSequence (j+1)-squarefreeSequence j : ℕ):ℝ)^α)/(n:ℝ)
  have hf : Tendsto f atTop (nhds a) := ha
  have hc := hf.comp squarefreeCount_tendsto_atTop
  have hh := hc.mul hδ
  refine ⟨a*δ, ?_⟩
  apply hh.congr' ?_
  filter_upwards [eventually_ge_atTop (64:ℕ)] with x hx
  have hcount := squarefree_count_lower x hx
  have hn : trueGapCount x 0 ≠ 0 := by omega
  have hn' : (trueGapCount x 0:ℝ) ≠ 0 := by exact_mod_cast hn
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  change f (trueGapCount x 0) * ((trueGapCount x 0:ℝ)/(x:ℝ)) = cutoffMomentNat α x
  unfold cutoffMomentNat f
  rw [nthCutoff_eq_range]
  simp only [nthGap_cast]
  field_simp <;> ring

noncomputable def erdos145Indices (x : ℝ) : Finset ℕ := nthCutoff ⌊x⌋₊

/-- Exact real-cutoff proposition from the public Formal Conjectures statement,
with the standard ABC conjecture as the only mathematical hypothesis. -/
theorem erdos145_of_ABC (hABC : ABCConjecture) : ∀ α : ℝ, 0 ≤ α → ∃ β : ℝ,
    Tendsto (fun x : ℝ => 1/x * ∑ i ∈ erdos145Indices x,
      ((Nat.nth Squarefree (i+1):ℝ) - (Nat.nth Squarefree i:ℝ))^α) atTop (nhds β) := by
  intro α hα
  obtain ⟨l,hl⟩ := cutoffMomentNat_tendsto hABC α hα
  have hf := hl.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hg : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)/x) atTop (nhds 1) := tendsto_nat_floor_div_atTop
  have hh := hf.mul hg
  rw [mul_one] at hh
  refine ⟨l, hh.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx' : x ≠ 0 := by linarith
  have hfloor : (⌊x⌋₊:ℝ) ≠ 0 := by
    have hh : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    exact_mod_cast (show ⌊x⌋₊ ≠ 0 by omega)
  change cutoffMomentNat α ⌊x⌋₊ * ((⌊x⌋₊:ℝ)/x) = 1/x * ∑ i ∈ erdos145Indices x, _
  unfold cutoffMomentNat erdos145Indices
  field_simp <;> ring

#print axioms erdos145_of_ABC
end JSP146.AgentB.Analysis
