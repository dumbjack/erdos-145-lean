module
public import SurfaceGlue
public import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded.Four
open JSP000270.Round19
open MvPolynomial

/-- A nondegenerate point on a curve rules out identically vanishing
complementary coordinate sums in its actual function field. -/
theorem curve_pair_ne_zero (s : Curve)
    (h : (locus s.poly ∩ {x | Nondegenerate x}).Nonempty) :
    ∀ i j : Fin 4, i ≠ j → s.f i + s.f j ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := h
  intro i j hij hsum
  let p : Poly := coords X i + coords X j
  have he : aeval s.χ p = 0 := by
    dsimp [p]
    rw [map_add, map_coords, map_coords, show aeval s.χ ∘ X = s.χ from funext (aeval_X _)]
    exact hsum
  have hd := (s.aeval_ker p).mp he
  have hz := (locus_subset_of_dvd hd hx).2
  apply hn.2 i j hij
  dsimp [p] at hz
  rw [map_add, map_coords, map_coords, show eval x ∘ X = x from funext (fun _ => eval_X ..)] at hz
  exact hz

/-- The normalized four coordinates generate the field, hence on an actual curve
at least one of them is nonconstant. -/
theorem curve_coordinate_nonconstant (s : Curve) [IsCurve s.Fn] :
    ∃ i : Fin 4, Nonconstant (s.f i) := by
  classical
  by_contra hn
  have hconst (i : Fin 4) : ∃ a : K, algebraMap K s.Fn a = s.f i := by
    by_contra hi
    exact hn ⟨i, hi⟩
  have hle : IntermediateField.adjoin K (Set.range s.f) ≤ ⊥ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha⟩ := hconst i
    rw [← ha]
    exact IntermediateField.algebraMap_mem _ _
  rw [s.f_generate] at hle
  obtain ⟨t,ht,_⟩ := IsCurve.exists_nonconstant_finite (F := s.Fn)
  apply ht
  exact IntermediateField.mem_bot.mp (hle (IntermediateField.mem_top (F := K) (E := s.Fn) (x := t)))

/-- The actual normalized chart always satisfies the sum and normalization identities. -/
theorem curve_coordinate_sum (s : Curve) :
    s.f 0 = 1 ∧ s.f 0 + s.f 1 + s.f 2 + s.f 3 = 0 := by
  constructor
  · rfl
  · change (1 : s.Fn) + s.χ 0 + s.χ 1 + (-1 - s.χ 0 - s.χ 1) = 0
    ring

#print axioms curve_pair_ne_zero
#print axioms curve_coordinate_nonconstant
#print axioms curve_coordinate_sum
end JSP000270.Round20
