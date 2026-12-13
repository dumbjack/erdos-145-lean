module
public import InitialSuffClosure
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightMachine
public import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimate
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.DegreeEstimate
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ThreeTerms
@[expose] public section
noncomputable section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

/-- After the genuine function-field and height-machine theorems, the only
remaining input is the actual upstream uniform linear-forms bound. -/
theorem erdos324_of_forms {d : ℕ → ℕ → ℕ → ℕ}
    (forms : LinearForms.UniformFormsBound d) :
    ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ)) := by
  letI : FunctionFieldTheory := functionFieldTheory
  letI : HeightMachine := heightMachine
  have hinit := initial (computableExceptionalDegree_of_forms forms (n := 3) (by decide))
  have htr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms forms (n := 2) (by decide)))
  exact erdos324_of_initial_suff hinit (suff htr)

#print axioms functionFieldTheory
#print axioms heightMachine
#print axioms suff
#print axioms initial
#print axioms computableExceptionalDegree_of_forms
#print axioms absoluteTriple_of_computableExceptionalDegree
#print axioms erdos324_of_forms
end JSP000270.Round20
