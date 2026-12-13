module

public import Analysis.CorePolynomialOps

@[expose] public section
namespace JSP146.AgentB.Analysis

def ascCompose : List Int → List Int → List Int
  | [],_ => []
  | [a],_ => [a]
  | a::b::cs, ys => ascAdd [a] (ascMul ys (ascCompose (b::cs) ys))

theorem ascCompose_eval (x : Int) (cs ys : List Int) : ascEval x (ascCompose cs ys) = ascEval (ascEval x ys) cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    cases cs with
    | nil => simp [ascCompose,ascEval]
    | cons b cs =>
      rw [ascCompose,ascAdd_eval,ascMul_eval,ih]
      simp only [ascEval,Int.mul_zero,Int.add_zero]

theorem ascCompose_length_le (cs ys : List Int) (d : Nat) (hy : ys.length ≤ d+1) :
    (ascCompose cs ys).length ≤ d*(cs.length-1)+1 := by
  induction cs with
  | nil => simp [ascCompose]
  | cons a cs ih =>
    cases cs with
    | nil => simp [ascCompose]
    | cons b cs =>
      have hm := ascMul_length_le ys (ascCompose (b::cs) ys)
      simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel] at ih ⊢
      rw [ascCompose,ascAdd_length]
      simp only [List.length_cons,List.length_nil,Nat.zero_add]
      rw [Nat.mul_succ]
      omega

theorem ascEval_zero (cs : List Int) : ascEval 0 cs = ascC0 cs := by cases cs <;> simp [ascEval,ascC0]

theorem int_natAbs_pow (z : Int) (n : Nat) : (z^n).natAbs = z.natAbs^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ,Int.natAbs_mul,ih,Nat.pow_succ]

theorem int_abs_sub_const_ge (z : Int) (c : Nat) : z.natAbs ≤ (z-(c:Int)).natAbs+c := by
  have h := Int.natAbs_add_le (z-(c:Int)) (c:Int)
  simpa using h

theorem int_abs_const_sub_ge (z : Int) (c : Nat) : z.natAbs ≤ ((c:Int)-z).natAbs+c := by
  have h : z-(c:Int) = -((c:Int)-z) := by omega
  simpa [h] using int_abs_sub_const_ge z c

end JSP146.AgentB.Analysis
