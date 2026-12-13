module

public import Analysis.BetaMapRange

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- An unreduced nonnegative rational in [0,1]. This representation never
needs rational normalization or a field library. -/
structure UnitFraction where
  num : Nat
  den : Nat
  den_pos : 0 < den
  num_le : num ≤ den

def UnitFraction.endpoint (q : UnitFraction) : Prop := q.num = 0 ∨ q.num = q.den

structure BetaStep where
  m : Nat
  n : Nat
  m_pos : 0 < m
  n_pos : 0 < n

def BetaStep.apply (b : BetaStep) (q : UnitFraction) : UnitFraction where
  num := (b.m+b.n)^(b.m+b.n)*q.num^b.m*(q.den-q.num)^b.n
  den := b.m^b.m*b.n^b.n*q.den^(b.m+b.n)
  den_pos := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos b.m_pos) (Nat.pow_pos b.n_pos)) (Nat.pow_pos q.den_pos)
  num_le := betaMap_range_inequality b.m b.n q.num q.den b.m_pos b.n_pos q.num_le

theorem beta_preserves_endpoints (b : BetaStep) (q : UnitFraction) (h : q.endpoint) : (b.apply q).endpoint := by
  left
  rcases h with h | h
  · simp [BetaStep.apply,h,Nat.zero_pow b.m_pos]
  · simp [BetaStep.apply,h,Nat.zero_pow b.n_pos]

/-- One step sends any chosen interior rational to 1, and both endpoints
of the unit interval to 0. The exponents are its unreduced numerator and
complement. -/
theorem beta_maps_chosen_to_one (q : UnitFraction) (h : ¬q.endpoint) : ∃ b : BetaStep, (b.apply q).num = (b.apply q).den := by
  have h0 : 0 < q.num := by
    have hh : q.num ≠ 0 := fun e => h (Or.inl e)
    omega
  have h1 : 0 < q.den-q.num := by
    have hh : q.num ≠ q.den := fun e => h (Or.inr e)
    have := q.num_le
    omega
  let b : BetaStep := ⟨q.num,q.den-q.num,h0,h1⟩
  refine ⟨b,?_⟩
  simp only [BetaStep.apply,b]
  rw [Nat.add_sub_of_le q.num_le]
  ac_rfl

def betaWordApply : List BetaStep → UnitFraction → UnitFraction
  | [], q => q
  | b::bs, q => betaWordApply bs (b.apply q)

theorem betaWord_preserves_endpoints (bs : List BetaStep) (q : UnitFraction) (h : q.endpoint) : (betaWordApply bs q).endpoint := by
  induction bs generalizing q with
  | nil => exact h
  | cons b bs ih => exact ih (b.apply q) (beta_preserves_endpoints b q h)

/-- Finite rational point collapse, with at most one beta map per point.
This is the point-set induction in the rational Belyi construction. It is
an existence theorem about the actual maps, not a polynomial certificate. -/
theorem finite_rational_beta_collapse (qs : List UnitFraction) :
    ∃ bs : List BetaStep, bs.length ≤ qs.length ∧ ∀ q ∈ qs, (betaWordApply bs q).endpoint := by
  induction hn : qs.length using Nat.strongRecOn generalizing qs with
  | ind n ih =>
    cases qs with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons q qs =>
      have hl : qs.length < n := by simp at hn; omega
      by_cases h : q.endpoint
      · obtain ⟨bs,hb,hp⟩ := ih qs.length hl qs rfl
        refine ⟨bs,by omega,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e | e
        · subst x; exact betaWord_preserves_endpoints bs q h
        · exact hp x e
      · obtain ⟨b,hb⟩ := beta_maps_chosen_to_one q h
        have hm : (qs.map b.apply).length = qs.length := List.length_map _
        obtain ⟨bs,hbs,hp⟩ := ih qs.length hl (qs.map b.apply) hm
        refine ⟨b::bs,by simp only [List.length_cons] at hbs ⊢; omega,?_⟩
        intro x hx
        change (betaWordApply bs (b.apply x)).endpoint
        rcases List.mem_cons.mp hx with e | e
        · subst x
          exact betaWord_preserves_endpoints bs (b.apply q) (Or.inr hb)
        · exact hp (b.apply x) (List.mem_map.mpr ⟨x,e,rfl⟩)

end JSP146.AgentB.Analysis
