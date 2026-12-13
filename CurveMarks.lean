module
public import CurveNondegenerate
public import TwoPlaceDivisorExport
@[expose] public section
noncomputable section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded.Four
open JSP000270.Round19

/-- Nondegenerate plane curves have at least three boundary marks, using the
actual function-field coordinate functions and the R16 two-place theorem. -/
theorem curve_three_marks (s : Curve) [IsCurve s.Fn] [DivisorTheory]
    (h : (locus s.poly ∩ {x | Nondegenerate x}).Nonempty) : 3 ≤ s.r := by
  exact JSP000270.Round16.three_marks_of_nonconstant s.f
    (curve_coordinate_sum s).1 s.f_ne_zero (curve_coordinate_sum s).2
    (curve_pair_ne_zero s h) (curve_coordinate_nonconstant s)

#print axioms curve_three_marks
end JSP000270.Round20
