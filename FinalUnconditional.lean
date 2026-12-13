module
public import TargetAudit
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
@[expose] public section
noncomputable section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded
open Polynomial

/-- Candidate final theorem. This file is NOT a proof result until its full
source compilation and axiom audit succeed. -/
theorem erdos324 :
    ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)) :=
  erdos324_of_forms LinearForms.uniformFormsBound

theorem erdos324_target : Target := erdos324

#print axioms LinearForms.uniformFormsBound
#print axioms erdos324
#print axioms erdos324_target
end JSP000270.Round20
