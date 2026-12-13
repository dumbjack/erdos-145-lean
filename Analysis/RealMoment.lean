module

public import Analysis.ABCMaxGapTheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Filter
namespace JSP146.AgentB.Analysis

noncomputable def floorWeight (w : ℕ → ℝ) (q t : ℕ) : ℕ := ⌊(q : ℝ) * w t⌋₊

theorem floorWeight_bounds (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (q t : ℕ) :
    (floorWeight w q t : ℝ) ≤ (q : ℝ) * w t ∧
    (q : ℝ) * w t < (floorWeight w q t : ℝ) + 1 := by
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (hw t)), Nat.lt_floor_add_one _⟩

theorem floorWeight_uniform (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    UniformRationalApprox (floorWeight w) := by
  intro q r t hq hr
  have h1 := (floorWeight_bounds w hw q t).1
  have h2 := (floorWeight_bounds w hw r t).2
  have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have h4 := mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have h : (floorWeight w q t : ℝ) * r ≤ (floorWeight w r t : ℝ) * q + (q+r : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ q by positivity, show (0 : ℝ) ≤ r by positivity]
  exact_mod_cast h

theorem floorWeight_polynomial (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (k C : ℕ) (h : ∀ t, w t ≤ (C : ℝ) * (t : ℝ)^k) :
    ∀ q : ℕ, 0 < q → ∃ D : ℕ, ∀ t, floorWeight w q t ≤ D*t^k := by
  intro q hq
  refine ⟨q*C, fun t => ?_⟩
  have h1 := (floorWeight_bounds w hw q t).1
  have h2 := mul_le_mul_of_nonneg_left (h t) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hh : (floorWeight w q t : ℝ) ≤ (q : ℝ)*C*(t : ℝ)^k := by
    calc
      _ ≤ (q : ℝ)*w t := h1
      _ ≤ (q : ℝ)*((C : ℝ)*(t : ℝ)^k) := h2
      _ = _ := by ring
  exact_mod_cast hh

noncomputable def realSequenceMoment (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, w (squarefreeSequence (j+1) - squarefreeSequence j)) / (i : ℝ)

theorem cast_sequenceMomentSum (w : ℕ → ℕ) (i : ℕ) :
    (sequenceMomentSum w i : ℝ) =
      ∑ j ∈ Finset.range i, (w (squarefreeSequence (j+1) - squarefreeSequence j) : ℝ) := by
  induction i with
  | zero => simp [sequenceMomentSum, sumN]
  | succ i ih =>
    have he : sequenceMomentSum w (i+1) = sequenceMomentSum w i + w (squarefreeSequence (i+1)-squarefreeSequence i) := by
      unfold sequenceMomentSum
      rw [List.range_succ,sumN_append]
      simp [sumN]
    rw [he, Nat.cast_add, ih, Finset.sum_range_succ]

/-- Clearing denominators converts the checked natural-number criterion to a real distance bound. -/
theorem fractionClose_real {d a b c e : ℕ} (hd : 0 < d) (hb : 0 < b) (he : 0 < e)
    (h : FractionClose d a b c e) :
    |(a : ℝ)/b - (c : ℝ)/e| ≤ 1/(d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (d : ℝ)*((a : ℝ)*e) ≤ (d : ℝ)*((c : ℝ)*b)+(b : ℝ)*e := by exact_mod_cast h.1
  have h2 : (d : ℝ)*((c : ℝ)*b) ≤ (d : ℝ)*((a : ℝ)*e)+(b : ℝ)*e := by exact_mod_cast h.2
  have hnum : |(a : ℝ)*e - (c : ℝ)*b| ≤ ((b : ℝ)*e)/(d : ℝ) := by
    rw [abs_le, neg_le]
    constructor <;> apply (le_div_iff₀ hd').mpr <;> nlinarith only [h1,h2]
  have hdiff : (a : ℝ)/b - (c : ℝ)/e = ((a : ℝ)*e - (c : ℝ)*b)/((b : ℝ)*e) := by
    field_simp <;> ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hb' he')]
  apply (div_le_iff₀ (mul_pos hb' he')).mpr
  calc
    _ ≤ ((b : ℝ)*e)/(d : ℝ) := hnum
    _ = (1/(d : ℝ))*((b : ℝ)*e) := by ring

noncomputable def approxMoment (w : ℕ → ℝ) (q i : ℕ) : ℝ :=
  (sequenceMomentSum (floorWeight w q) i : ℝ) / ((q*i : ℕ) : ℝ)

theorem approxMoment_error (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) {q i : ℕ}
    (hq : 0 < q) (hi : 0 < i) :
    |realSequenceMoment w i - approxMoment w q i| ≤ 1/(q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  let g := fun j : ℕ => squarefreeSequence (j+1) - squarefreeSequence j
  have hlow : ∑ j ∈ Finset.range i, (floorWeight w q (g j) : ℝ) ≤
      (q : ℝ) * (∑ j ∈ Finset.range i, w (g j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => (floorWeight_bounds w hw q (g j)).1)
  have hupp : (q : ℝ) * (∑ j ∈ Finset.range i, w (g j)) ≤
      (∑ j ∈ Finset.range i, (floorWeight w q (g j) : ℝ)) + (i : ℝ) := by
    rw [Finset.mul_sum, ← show ∑ j ∈ Finset.range i, (1:ℝ) = (i:ℝ) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => (floorWeight_bounds w hw q (g j)).2.le)
  unfold realSequenceMoment approxMoment
  rw [cast_sequenceMomentSum, Nat.cast_mul]
  change |(∑ j ∈ Finset.range i, w (g j))/(i:ℝ) -
    (∑ j ∈ Finset.range i, (floorWeight w q (g j):ℝ))/((q:ℝ)*(i:ℝ))| ≤ 1/(q:ℝ)
  have heq : (∑ j ∈ Finset.range i, w (g j))/(i:ℝ) -
    (∑ j ∈ Finset.range i, (floorWeight w q (g j):ℝ))/((q:ℝ)*(i:ℝ)) =
    ((q:ℝ)*(∑ j ∈ Finset.range i, w (g j)) -
      (∑ j ∈ Finset.range i, (floorWeight w q (g j):ℝ)))/((q:ℝ)*(i:ℝ)) := by
    field_simp <;> ring
  rw [heq, abs_div, abs_of_nonneg (sub_nonneg.mpr hlow), abs_of_pos (mul_pos hq' hi')]
  apply (div_le_iff₀ (mul_pos hq' hi')).mpr
  calc
    _ ≤ (i:ℝ) := by linarith only [hupp]
    _ = (1/(q:ℝ))*((q:ℝ)*(i:ℝ)) := by field_simp

/-- A real Cauchy criterion obtained from the verified rational joint criterion. -/
theorem realSequenceMoment_cauchy_of_ABC (hABC : StandardABC) (w : ℕ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (k C : ℕ) (hbound : ∀ t, w t ≤ (C : ℝ) * (t : ℝ)^k) :
    CauchySeq (realSequenceMoment w) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (3/ε : ℝ)
  have hd0 : 0 < d := by
    have h3 : (0:ℝ) < 3/ε := div_pos (by norm_num) hε
    exact_mod_cast (lt_trans h3 hd)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hsmall : 3/(d:ℝ) < ε := by
    apply (div_lt_iff₀ hd').mpr
    have hh := (div_lt_iff₀ hε).mp hd
    nlinarith only [hh]
  obtain ⟨Q,X,hQ,hX,hc⟩ := sequenceApproxMoment_joint_cauchy_of_ABC hABC
    (floorWeight w) (floorWeight_uniform w hw) k (floorWeight_polynomial w hw k C hbound) d hd0
  let q := max Q d
  have hq : 0 < q := lt_of_lt_of_le hQ (le_max_left _ _)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hdq : (d:ℝ) ≤ q := by exact_mod_cast (le_max_right Q d)
  refine ⟨X, fun i hi j hj => ?_⟩
  have hi0 : 0 < i := lt_of_lt_of_le hX hi
  have hj0 : 0 < j := lt_of_lt_of_le hX hj
  have h1 := approxMoment_error w hw hq hi0
  have h2 := approxMoment_error w hw hq hj0
  have h3 : |approxMoment w q i - approxMoment w q j| ≤ 1/(d:ℝ) :=
    fractionClose_real hd0 (Nat.mul_pos hq hi0) (Nat.mul_pos hq hj0)
      (hc q q i j (le_max_left _ _) (le_max_left _ _) hi hj)
  have hqrec : 1/(q:ℝ) ≤ 1/(d:ℝ) := one_div_le_one_div_of_le hd' hdq
  rw [Real.dist_eq]
  have hh1 := abs_sub_le (realSequenceMoment w i) (approxMoment w q i) (realSequenceMoment w j)
  have hh2 := abs_sub_le (approxMoment w q i) (approxMoment w q j) (realSequenceMoment w j)
  rw [abs_sub_comm (approxMoment w q j) (realSequenceMoment w j)] at hh2
  have hfinal : |realSequenceMoment w i - realSequenceMoment w j| ≤ 3/(d:ℝ) := by
    calc
      _ ≤ |realSequenceMoment w i - approxMoment w q i| + |approxMoment w q i - realSequenceMoment w j| := hh1
      _ ≤ 1/(q:ℝ) + (|approxMoment w q i - approxMoment w q j| + |realSequenceMoment w j - approxMoment w q j|) := add_le_add h1 hh2
      _ ≤ 1/(d:ℝ) + (1/(d:ℝ) + 1/(d:ℝ)) := add_le_add hqrec (add_le_add h3 (h2.trans hqrec))
      _ = 3/(d:ℝ) := by ring
  exact lt_of_le_of_lt hfinal hsmall

/-- Every real nonnegative power is dominated on positive integer gaps by an integer power. -/
noncomputable def powerWeight (α : ℝ) (t : ℕ) : ℝ := if t=0 then 0 else (t:ℝ)^α

theorem powerWeight_nonneg (α : ℝ) (t : ℕ) : 0 ≤ powerWeight α t := by
  unfold powerWeight
  split <;> positivity

theorem powerWeight_le (α : ℝ) (k : ℕ) (hk : α ≤ (k:ℝ)) (t : ℕ) :
    powerWeight α t ≤ (1:ℝ)*(t:ℝ)^k := by
  unfold powerWeight
  split
  · positivity
  · rename_i ht
    rw [one_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht)) hk

/-- Original all-real-order sequence moment theorem, with ABC as sole hypothesis. -/
theorem squarefree_real_moment_of_ABC (hABC : StandardABC) (α : ℝ) (_hα : 0 ≤ α) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      ((squarefreeSequence (j+1) - squarefreeSequence j : ℕ) : ℝ)^α) / (n:ℝ)) atTop (nhds l) := by
  obtain ⟨k, hk⟩ := exists_nat_gt α
  have hc := realSequenceMoment_cauchy_of_ABC hABC (powerWeight α)
    (powerWeight_nonneg α) k 1 (by simpa using powerWeight_le α k hk.le)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, ?_⟩
  have he : realSequenceMoment (powerWeight α) = (fun n : ℕ => (∑ j ∈ Finset.range n,
      ((squarefreeSequence (j+1) - squarefreeSequence j : ℕ) : ℝ)^α) / (n:ℝ)) := by
    funext n
    unfold realSequenceMoment
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have ht : squarefreeSequence (j+1) - squarefreeSequence j ≠ 0 := by
      have h := squarefreeSequence_step j
      omega
    simp [powerWeight, ht]
  exact he ▸ hl

#print axioms squarefree_real_moment_of_ABC
end JSP146.AgentB.Analysis
