module
public import FormsClosure
@[expose] public section
namespace JSP000270.Round20
open OAI.NumberTheory.Vojta.Unbounded
open Polynomial

/-- Exact statement of the project Targets.lean definition (same domain,
coefficient ring, order constraint and evaluation), without importing the
entire Mathlib umbrella. -/
def Target : Prop :=
  ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
    (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ))

theorem target_of_forms {d : ℕ → ℕ → ℕ → ℕ}
    (forms : LinearForms.UniformFormsBound d) : Target :=
  erdos324_of_forms forms

#print axioms target_of_forms
end JSP000270.Round20
