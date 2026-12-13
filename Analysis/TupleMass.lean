module

public import Lean
public import Analysis.OffsetEnumeration
public import Analysis.GranvilleTailCore
public import Analysis.ReciprocalSquareTail
public import Analysis.PrimeSquareCRT

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Sum with explicit Nat recursion, independent of Mathlib. -/
def sumN (l : List α) (f : α → Nat) : Nat := (l.map f).sum

theorem sumN_append (a b : List α) (f : α → Nat) :
    sumN (a++b) f = sumN a f + sumN b f := by
  induction a with
  | nil => simp [sumN]
  | cons a l ih =>
    change f a + sumN (l++b) f = (f a + sumN l f) + sumN b f
    rw [ih, Nat.add_assoc]

theorem sumN_mono (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    sumN l f ≤ sumN l g := by
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem sumN_mul (l : List α) (c : Nat) (f : α → Nat) :
    sumN l (fun a => c * f a) = c * sumN l f := by
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    change c * f a + sumN l (fun a => c * f a) = c * (f a + sumN l f)
    rw [ih, Nat.mul_add]

theorem sumN_const (l : List α) (c : Nat) : sumN l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    change c + sumN l (fun _ => c) = (l.length+1)*c
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumN_map (l : List α) (f : α → β) (g : β → Nat) :
    sumN (l.map f) g = sumN l (fun a => g (f a)) := by simp [sumN, List.map_map, Function.comp_def]

theorem sumN_flatMap (l : List α) (f : α → List β) (g : β → Nat) :
    sumN (l.flatMap f) g = sumN l (fun a => sumN (f a) g) := by
  induction l with
  | nil => simp [sumN]
  | cons a l ih =>
    change sumN (f a ++ l.flatMap f) g = sumN (f a) g + sumN l (fun a => sumN (f a) g)
    rw [sumN_append, ih]

/-- Consecutive integers strictly above y, including all eligible primes. -/
def moduli (y n : Nat) : List Nat := (List.range n).map (fun j => y+j+1)

theorem mem_moduli (y n q : Nat) (hlo : y < q) (hhi : q ≤ y+n) : q ∈ moduli y n := by
  apply List.mem_map.mpr
  refine ⟨q-y-1, List.mem_range.mpr (by omega), by omega⟩

theorem reciprocal_mass_le (x y n : Nat) (hy : 1 ≤ y) :
    sumN (moduli y n) (fun q => x / q^2) ≤ x/y - x/(y+n) := by
  induction n with
  | zero => simp [moduli, sumN]
  | succ n ih =>
    have h := div_sq_le_telescoping x (y+n+1) (by omega)
    have h₁ : x/(y+n+1) ≤ x/(y+n) := Nat.div_le_div_left (by omega) (by omega)
    have h₂ : x/(y+n) ≤ x/y := Nat.div_le_div_left (by omega) (by omega)
    have he : moduli y (n+1) = moduli y n ++ [y+n+1] := by simp [moduli, List.range_succ]
    rw [he, sumN_append]
    simp only [sumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at ⊢
    simp only [sumN] at ih
    have hsub : y+n+1-1 = y+n := by omega
    rw [hsub] at h
    have hh : x / (y+n+1)^2 ≤ x/(y+n) - x/(y+n+1) := by simpa [Nat.pow_two] using h
    have hidx : y+(n+1) = y+n+1 := by omega
    rw [hidx]
    omega

/-- Ordered tuple sum of floor reciprocal square products. Repetitions are
allowed for the upper bound; the CRT estimate is only applied to distinct primes. -/
theorem tuple_mass_le (x y n k : Nat) (hy : 1 ≤ y) :
    sumN (words (moduli y n) k) (fun p => x / (finProd k p)^2) ≤ x/y^k := by
  induction k generalizing x with
  | zero => simp [words, sumN, finProd]
  | succ k ih =>
    simp only [words, sumN_flatMap, sumN_map]
    have he (a : Nat) (w : Fin k → Nat) :
        x / (finProd (k+1) (Fin.cases a w))^2 = (x/a^2) / (finProd k w)^2 := by
      change x / (a * finProd k (fun i => (Fin.cases a w : Fin (k+1) → Nat) i.succ))^2 = _
      simp only [Fin.cases_succ, Nat.mul_pow, Nat.div_div_eq_div_mul]
    simp only [he]
    calc
      sumN (moduli y n) (fun a => sumN (words (moduli y n) k) (fun w => x / a^2 / (finProd k w)^2))
        ≤ sumN (moduli y n) (fun a => x/a^2/y^k) := sumN_mono _ _ _ (fun a _ => ih (x/a^2))
      _ = sumN (moduli y n) (fun a => (x/y^k)/a^2) := by
        congr 1
        funext a
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (a^2)]
      _ ≤ (x/y^k)/y := Nat.le_trans (reciprocal_mass_le (x/y^k) y n hy) (Nat.sub_le _ _)
      _ = x/y^(k+1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- Sum over every ordered prime/offset code; each individual count is bounded
by CRT, and the complete code family has the exact required power of T. -/
theorem aggregate_code_count_le (T k x n : Nat)
    (count : (Fin (k+1) → Nat) → (Fin k → Nat) → Nat)
    (hT : 1 ≤ T)
    (hcount : ∀ p ∈ words (moduli (2*T) n) (k+1), ∀ o ∈ words (List.range (4*T)) k,
      count p o ≤ 2 * (x/(finProd (k+1) p)^2)) :
    T * sumN (words (moduli (2*T) n) (k+1))
      (fun p => sumN (words (List.range (4*T)) k) (count p)) ≤ 2^k*x := by
  let U := sumN (words (moduli (2*T) n) (k+1))
      (fun p => sumN (words (List.range (4*T)) k) (count p))
  have hu : U ≤ (4*T)^k * 2 * (x/(2*T)^(k+1)) := by
    calc
      U ≤ sumN (words (moduli (2*T) n) (k+1)) (fun p =>
          sumN (words (List.range (4*T)) k) (fun _ => 2 * (x/(finProd (k+1) p)^2))) :=
        sumN_mono _ _ _ (fun p hp => sumN_mono _ _ _ (hcount p hp))
      _ = ((4*T)^k*2) * sumN (words (moduli (2*T) n) (k+1))
            (fun p => x/(finProd (k+1) p)^2) := by
        simp only [sumN_const, offset_words_length, Nat.mul_assoc, ← sumN_mul]
      _ ≤ ((4*T)^k*2) * (x/(2*T)^(k+1)) := Nat.mul_le_mul_left _ (tuple_mass_le x (2*T) n (k+1) (by omega))
  have hfactor : T * ((4*T)^k * 2) = 2^k * (2*T)^(k+1) := by
    rw [Nat.pow_succ (2*T)]
    have hfour : 4*T = 2*(2*T) := by omega
    rw [hfour, Nat.mul_pow]
    ac_rfl
  calc
    T*U ≤ T*((4*T)^k*2*(x/(2*T)^(k+1))) := Nat.mul_le_mul_left _ hu
    _ = 2^k * ((2*T)^(k+1) * (x/(2*T)^(k+1))) := by rw [← Nat.mul_assoc, hfactor, Nat.mul_assoc]
    _ ≤ 2^k*x := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

#print axioms reciprocal_mass_le
#print axioms tuple_mass_le
#print axioms aggregate_code_count_le
end JSP146.AgentB.Analysis
