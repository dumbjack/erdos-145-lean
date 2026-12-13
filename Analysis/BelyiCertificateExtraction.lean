module

public import Analysis.BelyiCollapseState
public import Analysis.PolynomialCertificateGrowth

@[expose] public section
namespace JSP146.AgentB.Analysis

def consecutiveRoots (L : Nat) : List Int := (List.range L).map (fun j : Nat => -(j:Int))

theorem consecutiveRoots_length (L : Nat) : (consecutiveRoots L).length=L := by simp [consecutiveRoots]

theorem consecutiveRoots_nodup (L : Nat) : (consecutiveRoots L).Nodup := by
  unfold consecutiveRoots
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b h e
  apply h
  omega

theorem consecutiveRoots_mem_range {L : Nat} {r : Int} (h : r ∈ consecutiveRoots L) : ∃ j : Nat, j<L ∧ r= -(j:Int) := by
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  exact ⟨j,List.mem_range.mp hj,he.symm⟩

theorem rootProduct_append (x : Int) (rs ts : List Int) : rootProduct x (rs++ts)=rootProduct x rs*rootProduct x ts := by
  induction rs with
  | nil => simp [rootProduct]
  | cons r rs ih => simp [rootProduct,ih,Int.mul_assoc]

theorem consecutiveProduct_succ_right (a L : Nat) : consecutiveProduct a (L+1)=consecutiveProduct a L*(a+L) := by
  induction L generalizing a with
  | zero => simp [consecutiveProduct,finProd]
  | succ L ih =>
    have hfirst (a k : Nat) : consecutiveProduct a (k+1)=a*consecutiveProduct (a+1) k := by
      unfold consecutiveProduct
      rw [finProd]
      congr 1
      apply congrArg (finProd k)
      funext i
      simp only [Fin.val_succ]
      omega
    rw [hfirst,ih (a+1),hfirst]
    rw [Nat.mul_assoc]
    rw [show a+1+L=a+(L+1) by omega]

theorem consecutiveRoots_product (a L : Nat) : rootProduct (a:Int) (consecutiveRoots L) = (consecutiveProduct a L:Int) := by
  induction L with
  | zero => simp [consecutiveRoots,rootProduct,consecutiveProduct,finProd]
  | succ L ih =>
    unfold consecutiveRoots at *
    rw [List.range_succ,List.map_append,rootProduct_append,ih,consecutiveProduct_succ_right,Int.natCast_mul]
    simp [rootProduct,Int.natCast_add]

/-- Coefficient mass bound for the ascending representation. -/
theorem ascEval_abs_le (a : Nat) (ha : 0<a) (cs : List Int) :
    (ascEval (a:Int) cs).natAbs ≤ coefficientMass cs*a^(cs.length-1) := by
  induction cs with
  | nil => simp [ascEval,coefficientMass]
  | cons c cs ih =>
    cases cs with
    | nil => simp [ascEval,coefficientMass]
    | cons b cs =>
      have h := Int.natAbs_add_le c ((a:Int)*ascEval (a:Int) (b::cs))
      rw [Int.natAbs_mul,Int.natAbs_natCast] at h
      have hb : 1 ≤ a^((b::cs).length) := by have := Nat.pow_pos (n:=(b::cs).length) ha; omega
      change (c+(a:Int)*ascEval (a:Int) (b::cs)).natAbs ≤ (c.natAbs+coefficientMass (b::cs))*a^((b::cs).length)
      calc
        _ ≤ c.natAbs+a*(ascEval (a:Int) (b::cs)).natAbs := h
        _ ≤ c.natAbs+a*(coefficientMass (b::cs)*a^((b::cs).length-1)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
        _ = c.natAbs+coefficientMass (b::cs)*a^((b::cs).length) := by
          have he : (b::cs).length=(b::cs).length-1+1 := by simp
          rw [show a^((b::cs).length)=a^((b::cs).length-1)*a by simp [List.length_cons,Nat.pow_succ]]
          ac_rfl
        _ ≤ _ := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left c.natAbs hb) _

/-- A signed polynomial value outside [0,c] yields a positive triple with
constant first entry c. The two variable factors are exactly |P| and |P-c|. -/
theorem signed_outside_positive_triple (P : Int) (c : Nat) (hc : 0<c) (h : c<P.natAbs) :
    ∃ v w : Nat, 0<v ∧ c+v=w ∧ P.natAbs≤w ∧ v*w=P.natAbs*(P-(c:Int)).natAbs := by
  by_cases hp : 0≤P
  · have hP := Int.natAbs_of_nonneg hp
    have hh : 0≤P-(c:Int) := by omega
    have hQ := Int.natAbs_of_nonneg hh
    refine ⟨(P-(c:Int)).natAbs,P.natAbs,by omega,by omega,Nat.le_refl _,by ac_rfl⟩
  · have hP : (P.natAbs:Int) = -P := by
      have hh := Int.natAbs_of_nonneg (show 0≤ -P by omega)
      simpa [Int.natAbs_neg] using hh
    have hQ : ((P-(c:Int)).natAbs:Int) = -(P-(c:Int)) := by
      have hh := Int.natAbs_of_nonneg (show 0≤ -(P-(c:Int)) by omega)
      simpa [Int.natAbs_neg] using hh
    exact ⟨P.natAbs,(P-(c:Int)).natAbs,by omega,by omega,by omega,rfl⟩

/-- Extract the raw ABC certificate by removing the L prescribed consecutive
linear factors from the controlled support polynomial. -/
theorem rawCertificate_of_support_state (L : Nat) (s : BelyiSupportState)
    (hroots : ∀ r ∈ consecutiveRoots L, s.endpoint r) : RawConsecutiveBelyiCertificate L := by
  obtain ⟨C,A,hC,hg⟩ := s.growth
  let A' := A+(s.c+1)*C+1
  have hlarge (a : Nat) (ha : 0<a) (hA : A'≤a) : s.c<(ascEval (a:Int) s.P).natAbs := by
    have h := hg a ha (by dsimp [A'] at hA; omega)
    have haD : a≤a^s.D := Nat.le_pow s.D_pos
    have hh : (s.c+1)*C ≤ C*(ascEval (a:Int) s.P).natAbs := by dsimp [A'] at hA; omega
    have h' : C*(s.c+1)≤C*(ascEval (a:Int) s.P).natAbs := by simpa only [Nat.mul_comm] using hh
    have h'' := Nat.le_of_mul_le_mul_left h' hC
    omega
  let R := removeLinearFactors (consecutiveRoots L) s.S
  have hSroots : ∀ r ∈ consecutiveRoots L, ascEval r s.S=0 := fun r hr => (s.zeros r).mpr (hroots r hr)
  have hfactor (a : Nat) : ascEval (a:Int) s.S=(consecutiveProduct a L:Int)*ascEval (a:Int) R := by
    have h := removeLinearFactors_identity (consecutiveRoots L) s.S (consecutiveRoots_nodup L) hSroots (a:Int)
    rw [consecutiveRoots_product] at h
    exact h
  have hRnonzero (a : Nat) (ha : 0<a) (hA : A'≤a) : ascEval (a:Int) R≠0 := by
    intro hz
    have hS := hfactor a
    rw [hz,Int.mul_zero] at hS
    have he := (s.zeros (a:Int)).mp hS
    have hh := hlarge a ha hA
    rcases he with he | he <;> simp [he] at hh
  have hlen : R.length=s.S.length-L := by
    dsimp [R]
    rw [removeLinearFactors_length,consecutiveRoots_length]
  have hRpos : 0<R.length := by
    by_cases h : R.length=0
    · have he := List.eq_nil_iff_length_eq_zero.mpr h
      have hh := hRnonzero (A'+1) (by omega) (by omega)
      exact False.elim (hh (by simp [he,ascEval]))
    · omega
  have hSL := s.S_len
  have hLD : L≤s.D+1 := by omega
  have hRdeg : R.length-1≤s.D+1-L := by omega
  let K₀ := C+s.c+coefficientMass R+1
  let K := s.c*s.H*K₀
  have hK₀ : 0<K₀ := by dsimp [K₀]; omega
  have hK : 0<K := Nat.mul_pos (Nat.mul_pos s.c_pos s.H_pos) hK₀
  have hKle : K₀≤K := Nat.le_mul_of_pos_left _ (Nat.mul_pos s.c_pos s.H_pos)
  refine ⟨s.D,K,A',s.D_pos,hLD,hK,?_⟩
  intro a ha hA
  let P := ascEval (a:Int) s.P
  let r := (ascEval (a:Int) R).natAbs
  obtain ⟨v,w,hv,he,hw,hprod⟩ := signed_outside_positive_triple P s.c s.c_pos (hlarge a ha hA)
  have hr : 0<r := Int.natAbs_pos.mpr (hRnonzero a ha hA)
  refine ⟨s.c,v,w,r,s.c_pos,hv,he,?_,hr,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_dvd s.c_pos (Nat.gcd_dvd_left s.c v)) (by dsimp [K₀] at hKle; omega)
  · have hg' := hg a ha (by dsimp [A'] at hA; omega)
    exact Nat.le_trans hg' (Nat.mul_le_mul (by dsimp [K₀] at hKle; omega) hw)
  · have hh := ascEval_abs_le a ha R
    exact Nat.le_trans hh (Nat.mul_le_mul (by dsimp [K₀] at hKle; omega) (Nat.pow_le_pow_right ha hRdeg))
  · intro p hp hd
    have hd' : p ∣ s.c*(P.natAbs*(P-(s.c:Int)).natAbs) := by
      rw [←hprod,←Nat.mul_assoc]
      exact hd
    have hsupp (hh : p ∣ P.natAbs*(P-(s.c:Int)).natAbs) : p ∣ s.H*(consecutiveProduct a L*r) := by
      have hs := s.support (a:Int) p hp hh
      rw [hfactor a,Int.natAbs_mul,Int.natAbs_natCast] at hs
      exact hs
    rcases corePrime_dvd_mul hp hd' with hd' | hd'
    · exact Nat.dvd_trans hd' ⟨s.H*K₀*consecutiveProduct a L*r,by dsimp [K]; ac_rfl⟩
    · exact Nat.dvd_trans (hsupp hd') ⟨s.c*K₀,by dsimp [K]; ac_rfl⟩

end JSP146.AgentB.Analysis
