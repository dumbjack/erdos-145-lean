module

public import Analysis.BelyiSupportState

@[expose] public section
namespace JSP146.AgentB.Analysis

def BelyiSupportState.endpoint (s : BelyiSupportState) (x : Int) : Prop := ascEval x s.P=0 ∨ ascEval x s.P=(s.c:Int)
def BelyiSupportState.inRange (s : BelyiSupportState) (x : Int) : Prop := 0 ≤ ascEval x s.P ∧ ascEval x s.P≤(s.c:Int)

def BelyiSupportState.fraction (s : BelyiSupportState) (x : Int) (h : s.inRange x) : UnitFraction :=
  ⟨(ascEval x s.P).toNat,s.c,s.c_pos,Int.toNat_le.mpr h.2⟩

theorem belyi_fraction_endpoint (s : BelyiSupportState) (x : Int) (h : s.inRange x) :
    (s.fraction x h).endpoint ↔ s.endpoint x := by
  have hh := Int.toNat_of_nonneg h.1
  change (ascEval x s.P).toNat=0 ∨ (ascEval x s.P).toNat=s.c ↔ ascEval x s.P=0 ∨ ascEval x s.P=(s.c:Int)
  constructor <;> intro he <;> rcases he with he | he
  · left; omega
  · right; omega
  · left; simp [he]
  · right; simp [he]

theorem int_mul_pow (x y : Int) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ,ih,Int.pow_succ x n,Int.pow_succ y n]; ac_rfl

theorem int_pow_add (x : Int) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ x n,Int.mul_assoc]

/-- The state-level beta composition agrees exactly with the natural fraction
formula on every point in the unit interval. -/
theorem belyi_step_matches (s s' : BelyiSupportState) (b : BetaStep)
    (hc : s'.c=b.m^b.m*b.n^b.n*s.c^(b.m+b.n))
    (hp : ∀ x : Int, ascEval x s'.P=(((b.m+b.n:Nat):Int)*ascEval x s.P)^b.m*(((b.m+b.n:Nat):Int)*((s.c:Int)-ascEval x s.P))^b.n)
    (x : Int) (h : s.inRange x) :
    ascEval x s'.P = ((b.apply (s.fraction x h)).num:Int) ∧ s'.c=(b.apply (s.fraction x h)).den := by
  let q := s.fraction x h
  have hq : (q.num:Int)=ascEval x s.P := Int.toNat_of_nonneg h.1
  have hqden : q.den=s.c := rfl
  have hsub := Int.ofNat_sub q.num_le
  refine ⟨?_,hc⟩
  change ascEval x s'.P = ((b.apply q).num:Int)
  rw [hp]
  simp only [BetaStep.apply,Int.natCast_mul,Int.natCast_pow,hsub,hq,hqden]
  have hs : ((s.c-q.num:Nat):Int) = (s.c:Int)-ascEval x s.P := by rw [←hqden,Int.ofNat_sub q.num_le,hq]
  rw [hs,int_mul_pow,int_mul_pow,int_pow_add]
  ac_rfl

theorem belyi_step_inRange (s s' : BelyiSupportState) (b : BetaStep)
    (hc : s'.c=b.m^b.m*b.n^b.n*s.c^(b.m+b.n))
    (hp : ∀ x : Int, ascEval x s'.P=(((b.m+b.n:Nat):Int)*ascEval x s.P)^b.m*(((b.m+b.n:Nat):Int)*((s.c:Int)-ascEval x s.P))^b.n)
    (x : Int) (h : s.inRange x) : s'.inRange x := by
  obtain ⟨h1,h2⟩ := belyi_step_matches s s' b hc hp x h
  have h3 := (b.apply (s.fraction x h)).num_le
  change 0 ≤ ascEval x s'.P ∧ ascEval x s'.P ≤ (s'.c:Int)
  omega

/-- Collapse every point in a finite list while retaining all previously
established endpoints, even those outside the list. -/
theorem belyi_state_collapse (rs : List Int) (s : BelyiSupportState)
    (hr : ∀ r ∈ rs, s.inRange r) :
    ∃ s' : BelyiSupportState, (∀ r ∈ rs, s'.endpoint r) ∧
      (∀ x : Int, s.endpoint x → s'.endpoint x) := by
  induction rs generalizing s with
  | nil => exact ⟨s,by simp,fun _ h => h⟩
  | cons r rs ih =>
    have hr0 := hr r (by simp)
    by_cases he : s.endpoint r
    · obtain ⟨s',h1,h2⟩ := ih s (fun x hx => hr x (by simp [hx]))
      refine ⟨s',?_,h2⟩
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst x; exact h2 r he
      · exact h1 x e
    · have hq : ¬(s.fraction r hr0).endpoint := fun h => he ((belyi_fraction_endpoint s r hr0).mp h)
      obtain ⟨b,hb⟩ := beta_maps_chosen_to_one (s.fraction r hr0) hq
      obtain ⟨s1,hc,hD,hp⟩ := belyiSupport_step s b
      have he1 : s1.endpoint r := by
        obtain ⟨h1,h2⟩ := belyi_step_matches s s1 b hc hp r hr0
        right
        rw [h1,h2,hb]
      have hpres : ∀ x : Int, s.endpoint x → s1.endpoint x := by
        intro x hx
        left
        rw [hp]
        rcases hx with h | h
        · rw [h,Int.mul_zero]
          have hz := int_pow_eq_zero_iff b.m_pos (x:=0)
          rw [hz.mpr rfl,Int.zero_mul]
        · rw [h,Int.sub_self,Int.mul_zero]
          have hz := int_pow_eq_zero_iff b.n_pos (x:=0)
          rw [hz.mpr rfl,Int.mul_zero]
      obtain ⟨s',h1,h2⟩ := ih s1 (fun x hx => belyi_step_inRange s s1 b hc hp x (hr x (by simp [hx])))
      refine ⟨s',?_,fun x hx => h2 x (hpres x hx)⟩
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst x; exact h2 r he1
      · exact h1 x e

/-- Initial affine map for a block of roots in [-c,0]. -/
def belyiAffineState (c : Nat) (hc : 0<c) : BelyiSupportState := by
  let P : List Int := [(c:Int),1]
  let S : List Int := ascMul P [0,1]
  have he (x : Int) : ascEval x P=(c:Int)+x := by simp [P,ascEval]
  have hs (x : Int) : ascEval x S=((c:Int)+x)*x := by
    dsimp [S]
    rw [ascMul_eval,he]
    simp [ascEval]
  refine ⟨P,S,c,1,1,hc,by decide,by decide,by simp [P],?_,?_,?_,?_⟩
  · exact Nat.le_trans (ascMul_length_le P [0,1]) (by simp [P])
  · intro x
    rw [hs,he,Int.mul_eq_zero]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · right; omega
    · exact Or.inl h
    · right; omega
  · intro x p hp hd
    rw [he,show (c:Int)+x-(c:Int)=x by omega] at hd
    rw [hs,Int.natAbs_mul,Nat.one_mul]
    exact hd
  · refine ⟨1,1,by decide,?_⟩
    intro a ha ha1
    rw [he,Nat.pow_one,Nat.one_mul]
    have hh := Int.natAbs_of_nonneg (show 0≤(c:Int)+(a:Int) by omega)
    omega

end JSP146.AgentB.Analysis
