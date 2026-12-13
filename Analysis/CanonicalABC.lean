module

public import Analysis.RealMoment
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

open scoped BigOperators
open Filter
namespace JSP146.AgentB.Analysis

theorem corePrime_iff_natPrime (p : ℕ) : CorePrime p ↔ Nat.Prime p := Nat.prime_def.symm

theorem coreSquarefree_iff_squarefree (n : ℕ) : CoreSquarefree n ↔ Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  unfold CoreSquarefree
  simp only [corePrime_iff_natPrime, pow_two]

theorem trueSquarefree_iff_squarefree (n : ℕ) : trueSquarefree n = true ↔ Squarefree n := by
  classical
  unfold trueSquarefree
  simp only [decide_eq_true_eq, corePrime_iff_natPrime, Nat.squarefree_iff_prime_squarefree]

/-- Usual number-theoretic radical: product of distinct natural prime factors. -/
noncomputable def natRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem coreRadical_eq_natRadical (n : ℕ) (hn : 0 < n) : coreRadical n = natRadical n := by
  have hr := coreRadical_spec n hn
  have hrpos := coreRadical_pos n hn
  have hs : Squarefree (coreRadical n) := (coreSquarefree_iff_squarefree _).mp hr.2.1
  have heq : (coreRadical n).primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hrpos.ne', Nat.mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · rintro ⟨hp, hd⟩
      exact ⟨hp, dvd_trans hd hr.1⟩
    · rintro ⟨hp, hd⟩
      exact ⟨hp, hr.2.2 p ((corePrime_iff_natPrime p).mpr hp) hd⟩
  unfold natRadical
  rw [← heq, Nat.prod_primeFactors_of_squarefree hs]

/-- Standard positive-coprime epsilon form of the ordinary ABC conjecture. -/
def ABCConjecture : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
    (c : ℝ) ≤ C * (natRadical (a*b*c) : ℝ) ^ (1+ε)

theorem standardABC_of_ABCConjecture (h : ABCConjecture) : StandardABC := by
  intro k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨C,hC,habc⟩ := h (1/(k:ℝ)) (one_div_pos.mpr hk')
  obtain ⟨K,hK⟩ := exists_nat_gt (C^k)
  refine ⟨K, ?_⟩
  intro a b c ha hb he hg
  have hc : 0 < c := by omega
  have hn : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  let r := (coreRadical (a*b*c) : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h1 := habc a b c ha hb he hg
  rw [← coreRadical_eq_natRadical _ hn] at h1
  change (c:ℝ) ≤ C * r ^ (1+1/(k:ℝ)) at h1
  have hp : (c:ℝ)^k ≤ (C * r ^ (1+1/(k:ℝ)))^k := pow_le_pow_left₀ (by positivity) h1 k
  have hexp : (1+1/(k:ℝ))*(k:ℝ) = ((k+1:ℕ):ℝ) := by
    push_cast
    field_simp <;> ring
  rw [mul_pow, ← Real.rpow_mul_natCast hr, hexp, Real.rpow_natCast] at hp
  have h2 : (c:ℝ)^k ≤ (K:ℝ)*r^(k+1) := hp.trans (mul_le_mul_of_nonneg_right hK.le (pow_nonneg hr _))
  dsimp [r] at h2
  exact_mod_cast h2

/-- The canonical sequence is strictly increasing and lists exactly all squarefree naturals. -/
theorem squarefreeSequence_strictMono : StrictMono squarefreeSequence :=
  strictMono_nat_of_lt_succ squarefreeSequence_step

theorem squarefreeSequence_range : Set.range squarefreeSequence = {n : ℕ | Squarefree n} := by
  ext n
  constructor
  · rintro ⟨i,rfl⟩
    exact (trueSquarefree_iff_squarefree _).mp (squarefreeSequence_squarefree i)
  · intro h
    have hs : Squarefree n := h
    exact squarefreeSequence_surjective n hs.ne_zero.bot_lt ((trueSquarefree_iff_squarefree n).mpr hs)

/-- Any increasing enumeration of exactly the squarefree naturals is the canonical one. -/
theorem squarefreeEnumeration_unique (s : ℕ → ℕ) (hs : StrictMono s)
    (hr : Set.range s = {n : ℕ | Squarefree n}) : s = squarefreeSequence := by
  have hsRange : Set.range s = Set.range squarefreeSequence := hr.trans squarefreeSequence_range.symm
  funext n
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ : s 0 ∈ Set.range squarefreeSequence := hsRange ▸ Set.mem_range_self 0
    obtain ⟨j,hj⟩ : squarefreeSequence 0 ∈ Set.range s := hsRange.symm ▸ Set.mem_range_self 0
    exact le_antisymm (by rw [← hj]; exact hs.monotone (Nat.zero_le j))
      (by rw [← hi]; exact squarefreeSequence_strictMono.monotone (Nat.zero_le i))
  | succ n ih =>
    obtain ⟨i,hi⟩ : s (n+1) ∈ Set.range squarefreeSequence := hsRange ▸ Set.mem_range_self (n+1)
    obtain ⟨j,hj⟩ : squarefreeSequence (n+1) ∈ Set.range s := hsRange.symm ▸ Set.mem_range_self (n+1)
    have hni : n < i := by
      by_contra! h
      have hh := squarefreeSequence_strictMono.monotone h
      rw [hi, ← ih] at hh
      exact (not_le_of_gt (hs (Nat.lt_succ_self n))) hh
    have hnj : n < j := by
      by_contra! h
      have hh := hs.monotone h
      rw [hj, ih] at hh
      exact (not_le_of_gt (squarefreeSequence_step n)) hh
    exact le_antisymm (by rw [← hj]; exact hs.monotone (by omega))
      (by rw [← hi]; exact squarefreeSequence_strictMono.monotone (by omega))

/-- JSP-000146: all nonnegative real moments of gaps of consecutive squarefree integers
converge, conditional on the ordinary epsilon-form ABC conjecture. -/
theorem JSP000146_of_ABC (hABC : ABCConjecture) (s : ℕ → ℕ) (hs : StrictMono s)
    (hr : Set.range s = {n : ℕ | Squarefree n}) (α : ℝ) (hα : 0 ≤ α) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      ((s (j+1) - s j : ℕ) : ℝ)^α) / (n:ℝ)) atTop (nhds l) := by
  rw [squarefreeEnumeration_unique s hs hr]
  exact squarefree_real_moment_of_ABC (standardABC_of_ABCConjecture hABC) α hα

#print axioms JSP000146_of_ABC
end JSP146.AgentB.Analysis
