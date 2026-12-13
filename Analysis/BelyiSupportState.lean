module

public import Analysis.BetaPeakFactor
public import Analysis.CorePolynomialCompose
public import Analysis.BelyiNormalization

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Polynomial pair with a controlled radical support. The support is not
assumed squarefree; only the degree bound and its exact vanishing locus matter. -/
structure BelyiSupportState where
  P : List Int
  S : List Int
  c : Nat
  D : Nat
  H : Nat
  c_pos : 0 < c
  D_pos : 0 < D
  H_pos : 0 < H
  P_len : P.length ≤ D+1
  S_len : S.length ≤ D+2
  zeros : ∀ x : Int, ascEval x S=0 ↔ ascEval x P=0 ∨ ascEval x P=(c:Int)
  support : ∀ (x : Int) (p : Nat), CorePrime p →
    p ∣ (ascEval x P).natAbs*(ascEval x P-(c:Int)).natAbs → p ∣ H*(ascEval x S).natAbs
  growth : ∃ C A : Nat, 0 < C ∧ ∀ a : Nat, 0 < a → A ≤ a → a^D ≤ C*(ascEval (a:Int) P).natAbs

private theorem prime_dvd_int_pow {p e : Nat} {x : Int} (hp : CorePrime p) (hd : p ∣ (x^e).natAbs) : p ∣ x.natAbs := by
  rw [int_natAbs_pow] at hd
  exact corePrime_dvd_pow hp hd

theorem int_pow_eq_zero_iff {x : Int} {n : Nat} (hn : 0 < n) : x^n=0 ↔ x=0 := by
  constructor
  · intro h
    have hh := congrArg Int.natAbs h
    rw [int_natAbs_pow] at hh
    by_cases hz : x=0
    · exact hz
    · have hpos := Nat.pow_pos (Int.natAbs_pos.mpr hz) (n:=n)
      simp at hh
      omega
  · intro h
    subst x
    cases n with
    | zero => omega
    | succ n => rw [Int.pow_succ,Int.mul_zero]

private theorem two_mul_abs_sub_ge (z : Int) (c : Nat) (h : 2*c ≤ z.natAbs) : z.natAbs ≤ 2*((c:Int)-z).natAbs := by
  have hh := int_abs_const_sub_ge z c
  omega

/-- Growth under a nonconstant beta composition; constants need not be
optimized. Works for either sign of the polynomial outside [0,c]. -/
theorem beta_composition_growth (P : List Int) (D c m n : Nat)
    (hD : 0 < D) (hm : 0 < m) (hn : 0 < n)
    (hg : ∃ C A : Nat, 0 < C ∧ ∀ a : Nat, 0 < a → A ≤ a → a^D ≤ C*(ascEval (a:Int) P).natAbs) :
    ∃ C A : Nat, 0 < C ∧ ∀ a : Nat, 0 < a → A ≤ a → a^(D*(m+n)) ≤
      C*((((m+n:Nat):Int)*ascEval (a:Int) P)^m*(((m+n:Nat):Int)*((c:Int)-ascEval (a:Int) P))^n).natAbs := by
  obtain ⟨K,A,hK,hg⟩ := hg
  refine ⟨K^m*(2*K)^n,A+2*c*K,Nat.mul_pos (Nat.pow_pos hK) (Nat.pow_pos (by omega)),?_⟩
  intro a ha haA
  let z := ascEval (a:Int) P
  have h := hg a ha (by omega)
  change a^D ≤ K*z.natAbs at h
  have haD : a ≤ a^D := Nat.le_pow hD
  have hbig : 2*c*K ≤ K*z.natAbs := by omega
  have hz : 2*c ≤ z.natAbs := by
    apply Nat.le_of_mul_le_mul_left (c:=K) _ hK
    simpa only [Nat.mul_comm K (2*c)] using hbig
  have hsub := two_mul_abs_sub_ge z c hz
  have h' : a^D ≤ (2*K)*((c:Int)-z).natAbs := by
    exact Nat.le_trans h (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left K hsub)
  have hp := Nat.pow_le_pow_left h m
  have hq := Nat.pow_le_pow_left h' n
  have hu : z.natAbs ≤ (m+n)*z.natAbs := by simpa using Nat.mul_le_mul_right z.natAbs (show 1 ≤ m+n by omega)
  have hv : ((c:Int)-z).natAbs ≤ (m+n)*((c:Int)-z).natAbs := by simpa using Nat.mul_le_mul_right ((c:Int)-z).natAbs (show 1 ≤ m+n by omega)
  rw [Nat.pow_mul,Nat.pow_add]
  calc
    (a^D)^m*(a^D)^n ≤ (K*z.natAbs)^m*((2*K)*((c:Int)-z).natAbs)^n := Nat.mul_le_mul hp hq
    _ = (K^m*(2*K)^n)*(z.natAbs^m*((c:Int)-z).natAbs^n) := by rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl
    _ ≤ (K^m*(2*K)^n)*(((m+n)*z.natAbs)^m*((m+n)*((c:Int)-z).natAbs)^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hu m) (Nat.pow_le_pow_left hv n))
    _ = _ := by simp only [Int.natAbs_mul,int_natAbs_pow,Int.natAbs_natCast]; rfl


/-- One beta composition preserves the exact radical-support invariant and
multiplies the growth degree by m+n. The old support plus the peak linear
factor and its quotient have degree at most D(m+n)+1. -/
theorem belyiSupport_step (s : BelyiSupportState) (b : BetaStep) :
    ∃ s' : BelyiSupportState,
      s'.c = b.m^b.m*b.n^b.n*s.c^(b.m+b.n) ∧
      s'.D = s.D*(b.m+b.n) ∧
      ∀ x : Int, ascEval x s'.P =
        (((b.m+b.n:Nat):Int)*ascEval x s.P)^b.m *
        (((b.m+b.n:Nat):Int)*((s.c:Int)-ascEval x s.P))^b.n := by
  let m := b.m
  let n := b.n
  let k := m+n
  have hm : 0 < m := b.m_pos
  have hn : 0 < n := b.n_pos
  have hk : 0 < k := by dsimp [k]; omega
  let c' := m^m*n^n*s.c^k
  have hc' : 0 < c' := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos hn)) (Nat.pow_pos s.c_pos)
  have hc'Int : (c':Int) = ((m:Int)*(s.c:Int))^m*((n:Int)*(s.c:Int))^n := by
    have hh : c' = (m*s.c)^m*(n*s.c)^n := by
      dsimp [c',k]
      rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add]
      ac_rfl
    rw [hh]
    push_cast
    rfl
  obtain ⟨R,hR,hfac⟩ := betaPeak_quadratic_factor m n hm hn (s.c:Int)
  let Q := ascAdd [(s.c:Int)] (ascScale (-1) s.P)
  let P' := ascMul (ascPow (ascScale (k:Int) s.P) m) (ascPow (ascScale (k:Int) Q) n)
  let Z := ascAdd (ascScale (k:Int) s.P) [-(m:Int)*(s.c:Int)]
  let RR := ascCompose R Z
  let S' := ascMul (ascMul s.S Z) RR
  have hQ (x : Int) : ascEval x Q = (s.c:Int)-ascEval x s.P := by
    dsimp [Q]
    rw [ascAdd_eval,ascScale_eval]
    simp [ascEval,Int.sub_eq_add_neg]
  have hP (x : Int) : ascEval x P' = ((k:Int)*ascEval x s.P)^m*((k:Int)*((s.c:Int)-ascEval x s.P))^n := by
    dsimp [P']
    rw [ascMul_eval,ascPow_eval,ascPow_eval,ascScale_eval,ascScale_eval,hQ]
  have hZ (x : Int) : ascEval x Z = (k:Int)*ascEval x s.P-(m:Int)*(s.c:Int) := by
    dsimp [Z]
    rw [ascAdd_eval,ascScale_eval]
    simp [ascEval,Int.sub_eq_add_neg,Int.neg_mul]
  have hRR (x : Int) : ascEval x RR = ascEval (ascEval x Z) R := ascCompose_eval x R Z
  have hS (x : Int) : ascEval x S' = ascEval x s.S*ascEval x Z*ascEval x RR := by dsimp [S']; rw [ascMul_eval,ascMul_eval]
  have hfactor (x : Int) : ascEval x P'-(c':Int) = (ascEval x Z)^2*ascEval x RR := by
    rw [hP,hc'Int,hRR,hZ]
    exact hfac (ascEval x s.P)
  have hQlen : Q.length ≤ s.D+1 := by
    dsimp [Q]; rw [ascAdd_length,ascScale_length]
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    have := s.P_len
    omega
  have hZlen : Z.length ≤ s.D+1 := by
    dsimp [Z]; rw [ascAdd_length,ascScale_length]
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    have := s.P_len
    omega
  have hPlen : P'.length ≤ s.D*k+1 := by
    have ha := ascPow_length_le (ascScale (k:Int) s.P) s.D (by rw [ascScale_length]; exact s.P_len) m
    have hb := ascPow_length_le (ascScale (k:Int) Q) s.D (by rw [ascScale_length]; exact hQlen) n
    have hc := ascMul_length_le (ascPow (ascScale (k:Int) s.P) m) (ascPow (ascScale (k:Int) Q) n)
    dsimp [P',k] at ha hb hc ⊢
    rw [Nat.mul_add]
    omega
  have hSlen : S'.length ≤ s.D*k+2 := by
    have hr := ascCompose_length_le R Z s.D hZlen
    have hm' := ascMul_length_le s.S Z
    have hn' := ascMul_length_le (ascMul s.S Z) RR
    have hs := s.S_len
    have hk2 : k=(R.length-1)+2+(k-(R.length-1+2)) := by dsimp [k]; omega
    have hle : (R.length-1)+2 ≤ k := by dsimp [k]; omega
    have hp := Nat.mul_le_mul_left s.D hle
    rw [Nat.mul_add,Nat.mul_succ,Nat.mul_one] at hp
    dsimp [S',RR] at hn' ⊢
    omega
  have hzeroP (x : Int) : ascEval x P'=0 ↔ ascEval x s.P=0 ∨ ascEval x s.P=(s.c:Int) := by
    rw [hP,Int.mul_eq_zero,int_pow_eq_zero_iff hm,int_pow_eq_zero_iff hn,Int.mul_eq_zero,Int.mul_eq_zero]
    have hki : (k:Int) ≠ 0 := by omega
    simp only [hki,false_or]
    constructor <;> intro h <;> rcases h with h | h <;> omega
  have hzeroDiff (x : Int) : ascEval x P'=(c':Int) ↔ ascEval x Z=0 ∨ ascEval x RR=0 := by
    have he := hfactor x
    constructor
    · intro h
      have hz : (ascEval x Z)^2*ascEval x RR=0 := by omega
      rw [Int.mul_eq_zero,int_pow_eq_zero_iff (by decide : 0<2)] at hz
      exact hz
    · intro h
      rcases h with h | h
      · rw [h] at he
        simp at he
        omega
      · rw [h,Int.mul_zero] at he
        omega
  have hzeros (x : Int) : ascEval x S'=0 ↔ ascEval x P'=0 ∨ ascEval x P'=(c':Int) := by
    rw [hS,Int.mul_eq_zero,Int.mul_eq_zero,hzeroP,hzeroDiff,s.zeros]
    exact or_assoc
  have hsupport (x : Int) (p : Nat) (hp : CorePrime p)
      (hd : p ∣ (ascEval x P').natAbs*(ascEval x P'-(c':Int)).natAbs) :
      p ∣ (s.H*k)*(ascEval x S').natAbs := by
    let u := (ascEval x s.P).natAbs
    let v := (ascEval x s.P-(s.c:Int)).natAbs
    let t := (ascEval x s.S).natAbs
    let z := (ascEval x Z).natAbs
    let r := (ascEval x RR).natAbs
    have hh : (s.H*k)*(ascEval x S').natAbs = (s.H*k)*(t*z*r) := by rw [hS,Int.natAbs_mul,Int.natAbs_mul]
    rw [hh]
    have hold (h : p ∣ s.H*t) : p ∣ (s.H*k)*(t*z*r) := Nat.dvd_trans h ⟨k*z*r,by ac_rfl⟩
    have hkd (h : p ∣ k) : p ∣ (s.H*k)*(t*z*r) := Nat.dvd_trans h ⟨s.H*t*z*r,by ac_rfl⟩
    have hzd (h : p ∣ z) : p ∣ (s.H*k)*(t*z*r) := Nat.dvd_trans h ⟨s.H*k*t*r,by ac_rfl⟩
    have hrd (h : p ∣ r) : p ∣ (s.H*k)*(t*z*r) := Nat.dvd_trans h ⟨s.H*k*t*z,by ac_rfl⟩
    have hv : ((s.c:Int)-ascEval x s.P).natAbs = v := by
      change ((s.c:Int)-ascEval x s.P).natAbs = (ascEval x s.P-(s.c:Int)).natAbs
      rw [show (s.c:Int)-ascEval x s.P = -(ascEval x s.P-(s.c:Int)) by omega,Int.natAbs_neg]
    rcases corePrime_dvd_mul hp hd with h | h
    · rw [hP,Int.natAbs_mul,int_natAbs_pow,int_natAbs_pow,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hv] at h
      change p ∣ (k*u)^m*(k*v)^n at h
      rcases corePrime_dvd_mul hp h with h | h
      · rcases corePrime_dvd_mul hp (corePrime_dvd_pow hp h) with h | h
        · exact hkd h
        · exact hold (s.support x p hp (Nat.dvd_trans h (Nat.dvd_mul_right u v)))
      · rcases corePrime_dvd_mul hp (corePrime_dvd_pow hp h) with h | h
        · exact hkd h
        · exact hold (s.support x p hp (Nat.dvd_trans h (Nat.dvd_mul_left v u)))
    · rw [hfactor,Int.natAbs_mul,int_natAbs_pow] at h
      rcases corePrime_dvd_mul hp h with h | h
      · exact hzd (corePrime_dvd_pow hp h)
      · exact hrd h
  have hg : ∃ C A : Nat, 0<C ∧ ∀ a : Nat, 0<a → A≤a → a^(s.D*k)≤C*(ascEval (a:Int) P').natAbs := by
    obtain ⟨C,A,hC,hh⟩ := beta_composition_growth s.P s.D s.c m n s.D_pos hm hn s.growth
    refine ⟨C,A,hC,?_⟩
    intro a ha hA
    rw [hP]
    exact hh a ha hA
  let s' : BelyiSupportState := ⟨P',S',c',s.D*k,s.H*k,hc',Nat.mul_pos s.D_pos hk,Nat.mul_pos s.H_pos hk,hPlen,hSlen,hzeros,hsupport,hg⟩
  exact ⟨s',rfl,rfl,hP⟩

end JSP146.AgentB.Analysis
