module

public import Analysis.CoreSyntheticDivision

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Addition with zero padding, on ascending coefficient lists. -/
def ascAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | a::as, b::bs => (a+b)::ascAdd as bs

def ascScale (c : Int) (xs : List Int) : List Int := xs.map (fun a => c*a)

def ascMul : List Int → List Int → List Int
  | [], _ => []
  | _::_, [] => []
  | a::as, b::bs => ascAdd (ascScale a (b::bs)) (0::ascMul as (b::bs))

def ascPow (cs : List Int) : Nat → List Int
  | 0 => [1]
  | k+1 => ascMul (ascPow cs k) cs

theorem ascAdd_length (xs ys : List Int) : (ascAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [ascAdd]
  | cons a xs ih =>
    cases ys with
    | nil => simp [ascAdd]
    | cons b ys =>
      simp only [ascAdd,List.length_cons,ih]
      omega

theorem ascScale_length (c : Int) (xs : List Int) : (ascScale c xs).length = xs.length := by simp [ascScale]

theorem ascMul_length_le (xs ys : List Int) : (ascMul xs ys).length ≤ xs.length+ys.length-1 := by
  induction xs generalizing ys with
  | nil => simp [ascMul]
  | cons a xs ih =>
    cases ys with
    | nil => simp [ascMul]
    | cons b ys =>
      have h := ih (b::ys)
      simp only [ascMul,ascAdd_length,ascScale_length,List.length_cons] at h ⊢
      omega

theorem ascPow_length_le (cs : List Int) (d : Nat) (h : cs.length ≤ d+1) (n : Nat) : (ascPow cs n).length ≤ d*n+1 := by
  induction n with
  | zero => simp [ascPow]
  | succ n ih =>
    have hh := ascMul_length_le (ascPow cs n) cs
    rw [Nat.mul_succ]
    change (ascMul (ascPow cs n) cs).length ≤ d*n+d+1
    omega

theorem ascAdd_eval (x : Int) (xs ys : List Int) : ascEval x (ascAdd xs ys) = ascEval x xs+ascEval x ys := by
  induction xs generalizing ys with
  | nil => simp [ascAdd,ascEval]
  | cons a xs ih =>
    cases ys with
    | nil => simp [ascAdd,ascEval]
    | cons b ys => simp only [ascAdd,ascEval,ih,Int.mul_add]; ac_rfl

theorem ascScale_eval (x c : Int) (xs : List Int) : ascEval x (ascScale c xs) = c*ascEval x xs := by
  induction xs with
  | nil => simp [ascScale,ascEval]
  | cons a xs ih =>
    change c*a+x*ascEval x (ascScale c xs) = c*(a+x*ascEval x xs)
    rw [ih,Int.mul_add]
    ac_rfl

theorem ascMul_eval (x : Int) (xs ys : List Int) : ascEval x (ascMul xs ys) = ascEval x xs*ascEval x ys := by
  induction xs generalizing ys with
  | nil => simp [ascMul,ascEval]
  | cons a xs ih =>
    cases ys with
    | nil => simp [ascMul,ascEval]
    | cons b ys =>
      rw [ascMul,ascAdd_eval,ascScale_eval]
      change a*ascEval x (b::ys)+(0+x*ascEval x (ascMul xs (b::ys))) = (a+x*ascEval x xs)*ascEval x (b::ys)
      rw [ih,Int.zero_add,Int.add_mul,Int.mul_assoc]

theorem ascPow_eval (x : Int) (cs : List Int) (n : Nat) : ascEval x (ascPow cs n) = (ascEval x cs)^n := by
  induction n with
  | zero => simp [ascPow,ascEval]
  | succ n ih => rw [ascPow,ascMul_eval,ih,Int.pow_succ]

/-- Constant and linear coefficient, including short polynomials. -/
def ascC0 : List Int → Int
  | [] => 0
  | a::_ => a

def ascC1 : List Int → Int
  | _::b::_ => b
  | _ => 0

theorem ascAdd_c0 (xs ys : List Int) : ascC0 (ascAdd xs ys) = ascC0 xs+ascC0 ys := by
  cases xs <;> cases ys <;> simp [ascAdd,ascC0]

theorem ascAdd_c1 (xs ys : List Int) : ascC1 (ascAdd xs ys) = ascC1 xs+ascC1 ys := by
  cases xs with
  | nil => simp [ascAdd,ascC1]
  | cons a xs =>
    cases ys with
    | nil => simp [ascAdd,ascC1]
    | cons b ys => cases xs <;> cases ys <;> simp [ascAdd,ascC1]

theorem ascScale_c0 (c : Int) (xs : List Int) : ascC0 (ascScale c xs) = c*ascC0 xs := by
  cases xs <;> simp [ascScale,ascC0]

theorem ascScale_c1 (c : Int) (xs : List Int) : ascC1 (ascScale c xs) = c*ascC1 xs := by
  cases xs with
  | nil => simp [ascScale,ascC1]
  | cons a xs => cases xs <;> simp [ascScale,ascC1]

theorem ascMul_c0 (xs ys : List Int) : ascC0 (ascMul xs ys) = ascC0 xs*ascC0 ys := by
  cases xs with
  | nil => simp [ascMul,ascC0]
  | cons a xs =>
    cases ys with
    | nil => simp [ascMul,ascC0]
    | cons b ys =>
      rw [ascMul,ascAdd_c0,ascScale_c0]
      simp [ascC0]

theorem ascMul_c1 (xs ys : List Int) : ascC1 (ascMul xs ys) = ascC0 xs*ascC1 ys+ascC1 xs*ascC0 ys := by
  cases xs with
  | nil => simp [ascMul,ascC0,ascC1]
  | cons a xs =>
    cases ys with
    | nil => simp [ascMul,ascC0,ascC1]
    | cons b ys =>
      have hshift (cs : List Int) : ascC1 (0::cs) = ascC0 cs := by cases cs <;> rfl
      have htail (cs : List Int) : ascC0 cs = ascC1 (a::cs) := by cases cs <;> rfl
      rw [ascMul,ascAdd_c1,ascScale_c1,hshift,ascMul_c0,htail]
      rfl

theorem ascPow_c0 (xs : List Int) (n : Nat) : ascC0 (ascPow xs n) = (ascC0 xs)^n := by
  induction n with
  | zero => simp [ascPow, ascC0]
  | succ n ih => rw [ascPow,ascMul_c0,ih,Int.pow_succ]

theorem ascPow_c1 (xs : List Int) (n : Nat) : ascC1 (ascPow xs (n+1)) = (n+1:Int)*(ascC0 xs)^n*ascC1 xs := by
  induction n with
  | zero =>
    rw [ascPow,ascMul_c1,ascPow]
    simp [ascC0,ascC1]
  | succ n ih =>
    rw [ascPow,ascMul_c1,ascPow_c0,ih,Int.pow_succ]
    push_cast
    simp only [Int.add_mul,Int.one_mul,Int.mul_assoc]
    have h : ascC0 xs ^ n * (ascC1 xs * ascC0 xs) = ascC0 xs * (ascC1 xs * ascC0 xs ^ n) := by
      rw [← Int.mul_assoc,Int.mul_comm _ (ascC0 xs),Int.mul_comm (ascC0 xs ^ n) (ascC1 xs)]
    rw [h]
    have h2 : ascC0 xs * (ascC1 xs * ascC0 xs ^ n) = ascC0 xs ^ n * (ascC0 xs * ascC1 xs) := by rw [← Int.mul_assoc,Int.mul_comm _ (ascC0 xs ^ n)]
    rw [h2]
    omega

end JSP146.AgentB.Analysis
