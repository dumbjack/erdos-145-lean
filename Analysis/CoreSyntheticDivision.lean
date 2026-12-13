module

public import Lean

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Ascending integer coefficients, evaluated by Horner's rule. -/
def ascEval (x : Int) : List Int → Int
  | [] => 0
  | c::cs => c+x*ascEval x cs

/-- Quotient upon division by X-r; works whether or not r is a root. -/
def syntheticDivide (r : Int) : List Int → List Int
  | [] => []
  | [_] => []
  | _::b::cs => ascEval r (b::cs)::syntheticDivide r (b::cs)

theorem syntheticDivide_length (r : Int) (cs : List Int) : (syntheticDivide r cs).length = cs.length-1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons b cs =>
      simp only [syntheticDivide,List.length_cons] at ih ⊢
      omega

/-- Exact division identity, with the constant remainder P(r). -/
theorem syntheticDivide_identity (r x : Int) (cs : List Int) :
    ascEval x cs = ascEval r cs+(x-r)*ascEval x (syntheticDivide r cs) := by
  induction cs with
  | nil => simp [ascEval,syntheticDivide]
  | cons c cs ih =>
    cases cs with
    | nil => simp [ascEval,syntheticDivide]
    | cons b cs =>
      let t := b::cs
      change c+x*ascEval x t = c+r*ascEval r t+(x-r)*(ascEval r t+x*ascEval x (syntheticDivide r t))
      change ascEval x t = ascEval r t+(x-r)*ascEval x (syntheticDivide r t) at ih
      rw [ih]
      simp only [Int.mul_add,Int.sub_mul]
      have h : x*(r*ascEval x (syntheticDivide r t)) = r*(x*ascEval x (syntheticDivide r t)) := by ac_rfl
      rw [Int.mul_sub,h]
      omega

theorem syntheticDivide_root_identity (r x : Int) (cs : List Int) (h : ascEval r cs = 0) :
    ascEval x cs = (x-r)*ascEval x (syntheticDivide r cs) := by
  rw [syntheticDivide_identity r x cs,h,Int.zero_add]

theorem syntheticDivide_other_root (r s : Int) (cs : List Int) (hr : ascEval r cs = 0)
    (hs : ascEval s cs = 0) (hne : r ≠ s) : ascEval s (syntheticDivide r cs) = 0 := by
  have he := syntheticDivide_root_identity r s cs hr
  rw [hs] at he
  have hmul : (s-r)*ascEval s (syntheticDivide r cs) = 0 := he.symm
  rcases Int.mul_eq_zero.mp hmul with h | h
  · omega
  · exact h

/-- Remove all prescribed linear factors, keeping the length bound exact. -/
def removeLinearFactors : List Int → List Int → List Int
  | [],cs => cs
  | r::rs,cs => removeLinearFactors rs (syntheticDivide r cs)

def rootProduct (x : Int) : List Int → Int
  | [] => 1
  | r::rs => (x-r)*rootProduct x rs

theorem removeLinearFactors_length (rs cs : List Int) :
    (removeLinearFactors rs cs).length = cs.length-rs.length := by
  induction rs generalizing cs with
  | nil => simp [removeLinearFactors]
  | cons r rs ih =>
    rw [removeLinearFactors,ih,syntheticDivide_length,List.length_cons]
    omega

/-- Exact factorization of a polynomial with pairwise distinct prescribed
integer roots. No splitting field or complex roots are required. -/
theorem removeLinearFactors_identity (rs cs : List Int) (hnd : rs.Nodup)
    (hroots : ∀ r ∈ rs, ascEval r cs = 0) (x : Int) :
    ascEval x cs = rootProduct x rs * ascEval x (removeLinearFactors rs cs) := by
  induction rs generalizing cs with
  | nil => simp [rootProduct,removeLinearFactors]
  | cons r rs ih =>
    have hr := hroots r (by simp)
    have hn := List.nodup_cons.mp hnd
    have htail : ∀ s ∈ rs, ascEval s (syntheticDivide r cs) = 0 := by
      intro s hs
      exact syntheticDivide_other_root r s cs hr (hroots s (by simp [hs])) (fun e => hn.1 (e ▸ hs))
    rw [syntheticDivide_root_identity r x cs hr,ih (syntheticDivide r cs) hn.2 htail,rootProduct,removeLinearFactors]
    ac_rfl

end JSP146.AgentB.Analysis
