module

public import Analysis.CorePolynomialOps
public import Analysis.BetaFiniteCollapse

@[expose] public section
namespace JSP146.AgentB.Analysis

theorem ascEval_firstTwo (cs : List Int) (z : Int) :
    ascEval z cs = ascC0 cs+z*ascC1 cs+z^2*ascEval z (cs.drop 2) := by
  cases cs with
  | nil => simp [ascEval,ascC0,ascC1]
  | cons a cs =>
    cases cs with
    | nil => simp [ascEval,ascC0,ascC1]
    | cons b cs =>
      simp only [ascEval,ascC0,ascC1,List.drop_succ_cons,List.drop_zero,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_add,Int.mul_assoc]
      omega

theorem betaPeak_coeff_cancel (m n : Nat) (d : Int) :
    ((m+1:Int)*d)^m*((n+1:Int)*d)^n*((m+1:Int)*((n+1:Int)*d)-(n+1:Int)*((m+1:Int)*d))=0 := by
  have h : (m+1:Int)*((n+1:Int)*d)=(n+1:Int)*((m+1:Int)*d) := by ac_rfl
  rw [h,Int.sub_self,Int.mul_zero]

/-- The outer beta polynomial is stationary at its prescribed rational peak.
After the integer substitution z=(m+n)y-md, its constant term is the peak
and its linear coefficient is exactly zero. The quotient has degree at most
m+n-2. This directly controls the radical support under composition, without
counting complex roots or invoking derivative theory. -/
theorem betaPeak_quadratic_factor (m n : Nat) (hm : 0 < m) (hn : 0 < n) (d : Int) :
    ∃ R : List Int, R.length ≤ m+n-1 ∧ ∀ y : Int,
      (((m+n:Nat):Int)*y)^m*(((m+n:Nat):Int)*(d-y))^n - ((m:Int)*d)^m*((n:Int)*d)^n =
        (((m+n:Nat):Int)*y-(m:Int)*d)^2*ascEval (((m+n:Nat):Int)*y-(m:Int)*d) R := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      let K := (m+1:Int)*d
      let J := (n+1:Int)*d
      let F := ascMul (ascPow [K,1] (m+1)) (ascPow [J,-1] (n+1))
      have hc0 : ascC0 F = K^(m+1)*J^(n+1) := by
        dsimp [F]
        rw [ascMul_c0,ascPow_c0,ascPow_c0]
        rfl
      have hc1 : ascC1 F = 0 := by
        dsimp [F]
        rw [ascMul_c1,ascPow_c0,ascPow_c1,ascPow_c1,ascPow_c0]
        simp only [ascC0,ascC1,Int.mul_one]
        rw [Int.pow_succ K m,Int.pow_succ J n]
        have hKJ : (m+1:Int)*J = (n+1:Int)*K := by dsimp [J,K]; ac_rfl
        have hl : K^m*K*((n+1:Int)*J^n*(-1)) = -(K^m*J^n*((n+1:Int)*K)) := by
          rw [Int.mul_neg,Int.mul_one,Int.mul_neg]
          congr 1
          ac_rfl
        have hr : (m+1:Int)*K^m*(J^n*J)=K^m*J^n*((m+1:Int)*J) := by ac_rfl
        rw [hl,hr,hKJ]
        omega
      have hf_len : F.length ≤ (m+1)+(n+1)+1 := by
        have h1 := ascPow_length_le [K,1] 1 (by simp : ([K,1]:List Int).length ≤ 1+1) (m+1)
        have h2 := ascPow_length_le [J,-1] 1 (by simp : ([J,-1]:List Int).length ≤ 1+1) (n+1)
        have h3 := ascMul_length_le (ascPow [K,1] (m+1)) (ascPow [J,-1] (n+1))
        simp only [Nat.one_mul] at h1 h2
        dsimp [F]
        omega
      refine ⟨F.drop 2,?_,?_⟩
      · rw [List.length_drop]; omega
      · intro y
        let z := (((m+1)+(n+1):Nat):Int)*y-K
        have h1 : K+z=(((m+1)+(n+1):Nat):Int)*y := by dsimp [z]; omega
        have h2 : J-z=(((m+1)+(n+1):Nat):Int)*(d-y) := by
          dsimp [z,K,J]
          push_cast
          simp only [Int.mul_sub,Int.add_mul]
          omega
        have hf : ascEval z F = (K+z)^(m+1)*(J-z)^(n+1) := by
          dsimp [F]
          rw [ascMul_eval,ascPow_eval,ascPow_eval]
          simp [ascEval,Int.sub_eq_add_neg]
        have h := ascEval_firstTwo F z
        rw [hc0,hc1,hf,h1,h2] at h
        simp only [Int.mul_zero,Int.add_zero] at h
        change ((((m+1)+(n+1):Nat):Int)*y)^(m+1)*((((m+1)+(n+1):Nat):Int)*(d-y))^(n+1)-K^(m+1)*J^(n+1) = z^2*ascEval z (F.drop 2)
        omega

end JSP146.AgentB.Analysis
