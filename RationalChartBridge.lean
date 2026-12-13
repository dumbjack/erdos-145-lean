module
public import RationalRadical
public import RadicalInvariance
public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
public import OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField
public import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace JSP000270.Round19
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded
open scoped BigOperators

/-- The nondegenerate locus, using the actual upstream coordinates and U. -/
def Nondegenerate (x : Fin 2 → K) : Prop :=
  U x ∧ ∀ i j : Fin 4, i ≠ j → coords x i + coords x j ≠ 0

/-- The same uniform four-term height interface as the historical Round13,
 with no additional assumption hidden in the definition. -/
def UniformFourHeight : Prop := ∃ slope C : ℝ, 0 ≤ slope ∧
  ∀ z : Fin 4 → ℤ, Finset.univ.gcd z = 1 → (∀ i, z i ≠ 0) →
    ∑ i, z i = 0 → (∀ i j, i ≠ j → z i + z j ≠ 0) →
    Height.logHeight (fun i => (z i : ℚ)) ≤
      slope * Real.log ((UniqueFactorizationMonoid.radical (∏ i, (z i).natAbs) : ℕ) : ℝ) + C

/-- A normalized zero-sum tuple equals its coordinatewise quotient by
 the first coordinate. This uses the real OAI chart `coords`. -/
theorem coords_normalized_eq {F : Type} [Field F] (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (hs : ∑ i, a i = 0) :
    coords (![a 1 / a 0, a 2 / a 0] : Fin 2 → F) = fun i => a i / a 0 := by
  simp only [Fin.sum_univ_four] at hs
  funext i
  fin_cases i
  · change 1 = a 0 / a 0
    exact (div_self h0).symm
  · rfl
  · rfl
  · change -1 - a 1 / a 0 - a 2 / a 0 = a 3 / a 0
    rw [show (-1 : F) = -a 0 / a 0 by rw [neg_div, div_self h0], ← sub_div, ← sub_div]
    congr 1
    calc
      -a 0 - a 1 - a 2 = -(a 0 + a 1 + a 2) := by ring
      _ = a 3 := (eq_neg_of_add_eq_zero_right hs).symm

/-- An actual OAI uniform `Estimate` on the nondegenerate locus implies
 the rational integer-height premise. The geometric Estimate is the sole
 nontrivial mathematical hypothesis; all arithmetic, scaling and field
 embedding steps are proved against the genuine upstream definitions. -/
theorem uniformFourHeight_of_estimate
    (h : ∃ c : ℝ, 1 < c ∧ Estimate c {x | Nondegenerate x}) : UniformFourHeight := by
  classical
  obtain ⟨c,hc,hest⟩ := h
  let E : Num := ⊥
  letI : Module.Finite ℚ E := by dsimp [E]; infer_instance
  letI : NumberField E := NumberField.of_module_finite ℚ E
  obtain ⟨C,hC⟩ := hest 1 (by norm_num)
  refine ⟨c,C * cost 1 E,by linarith,?_⟩
  intro z _ hg hs hp
  let q : Fin 4 → ℚ := fun i => z i
  let j : ℚ →+* E := algebraMap ℚ E
  let a : Fin 4 → E := fun i => j (q i)
  have haq (i : Fin 4) : q i ≠ 0 := by dsimp [q]; exact_mod_cast hg i
  have ha (i : Fin 4) : a i ≠ 0 := (map_ne_zero j).mpr (haq i)
  have has : ∑ i, a i = 0 := by
    have hqs : ∑ i, q i = 0 := by dsimp [q]; exact_mod_cast hs
    change ∑ i, j (q i) = 0
    rw [← map_sum, hqs,map_zero]
  have hap (i k : Fin 4) (hik : i ≠ k) : a i + a k ≠ 0 := by
    change j (q i) + j (q k) ≠ 0
    rw [← map_add]
    apply (map_ne_zero j).mpr
    dsimp [q]
    exact_mod_cast hp i k hik
  let w : Fin 4 → E := coords (![a 1 / a 0, a 2 / a 0] : Fin 2 → E)
  have hwEq : w = fun i => a i / a 0 := coords_normalized_eq a (ha 0) has
  have hw : (∀ i, w i ≠ 0) ∧ (∀ i k, i ≠ k → w i + w k ≠ 0) := by
    rw [hwEq]
    refine ⟨fun i => div_ne_zero (ha i) (ha 0), ?_⟩
    intro i k hik
    rw [← add_div]
    exact div_ne_zero (hap i k hik) (ha 0)
  have hwsmul : w = (a 0)⁻¹ • a := by
    rw [hwEq]
    funext i
    simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  let x : Fin 2 → K := ![E.val (w 1),E.val (w 2)]
  have hchart : coords x = fun i => E.val (w i) := by
    funext i
    fin_cases i <;> simp [x,w,coords] <;> ring
  have hx : Nondegenerate x := by
    refine ⟨?_,?_⟩
    · intro i
      rw [hchart]
      exact (map_ne_zero E.val).mpr (hw.1 i)
    · intro i k hik
      rw [hchart, ← map_add]
      exact (map_ne_zero E.val).mpr (hw.2 i k hik)
  have hmem (i : Fin 4) : coords x i ∈ E := by
    rw [hchart]
    exact (w i).property
  have hsub : (fun i => (⟨coords x i,hmem i⟩ : E)) = w := by
    funext i
    apply Subtype.ext
    exact congrFun hchart i
  have hheight : hgt (coords x) = Height.logHeight q := by
    rw [hgt_eq hmem, hsub, hwsmul, tupleHeight_smul _ (inv_ne_zero (ha 0))]
    change tupleHeight (fun i => j (q i)) = _
    rw [tupleHeight_map j]
    simp [tupleHeight, Module.finrank_self]
  have hrad : rad E (coords x) ≤ Real.log ((UniqueFactorizationMonoid.radical (∏ i, (z i).natAbs) : ℕ) : ℝ) := by
    rw [rad_eq hmem, hsub, hwsmul, radical_smul _ (inv_ne_zero (ha 0))]
    apply (radical_map_le j haq).trans
    exact rational_radical_le_product z hg
  have H := hC E x hx.1 hx hmem
  rw [hheight] at H
  have hc0 : 0 ≤ c := by linarith
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left hrad hc0) _)

#print axioms coords_normalized_eq
#print axioms uniformFourHeight_of_estimate
end JSP000270.Round19
