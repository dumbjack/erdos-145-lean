module

public import Analysis.ABCRadicalReduction

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Certificate prior to dividing the three polynomial values by their gcd.
The bound K is uniform in the evaluation point. -/
def RawConsecutiveBelyiCertificate (L : Nat) : Prop :=
  ∃ D K a₀ : Nat, 0 < D ∧ L ≤ D+1 ∧ 0 < K ∧ ∀ a : Nat, 0 < a → a₀ ≤ a →
    ∃ u v w s : Nat, 0 < u ∧ 0 < v ∧ u+v=w ∧ Nat.gcd u v ≤ K ∧ 0 < s ∧
      a^D ≤ K*w ∧ s ≤ K*a^(D+1-L) ∧
      (∀ p, CorePrime p → p ∣ u*v*w → p ∣ K*consecutiveProduct a L*s)

theorem normalize_positive_triple (u v w : Nat) (hu : 0 < u) (hv : 0 < v) (he : u+v=w) :
    let g := Nat.gcd u v
    0 < g ∧ 0 < u/g ∧ 0 < v/g ∧ u/g+v/g=w/g ∧ Nat.gcd (u/g) (v/g)=1 ∧
      (u/g)*g=u ∧ (v/g)*g=v ∧ (w/g)*g=w := by
  dsimp only
  let g := Nat.gcd u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hgw : g ∣ w := he ▸ Nat.dvd_add hgu hgv
  have hsum : u/g+v/g=w/g := by
    rw [←he, Nat.add_div hg, Nat.mod_eq_zero_of_dvd hgu, Nat.mod_eq_zero_of_dvd hgv]
    simp [show ¬g≤0 by omega]
  exact ⟨hg,Nat.div_pos (Nat.le_of_dvd hu hgu) hg,Nat.div_pos (Nat.le_of_dvd hv hgv) hg,hsum,
    Nat.gcd_div_gcd_div_gcd_of_pos_left hu,Nat.div_mul_cancel hgu,Nat.div_mul_cancel hgv,Nat.div_mul_cancel hgw⟩

theorem rawCertificate_normalize {L : Nat} (h : RawConsecutiveBelyiCertificate L) : ConsecutiveBelyiCertificate L := by
  obtain ⟨D,K,a₀,hD,hL,hK,h⟩ := h
  have hKK : K ≤ K*K := by simpa using Nat.mul_le_mul_left K (show 1 ≤ K by omega)
  refine ⟨D,K*K,a₀,hD,hL,Nat.mul_pos hK hK,?_⟩
  intro a ha ha₀
  obtain ⟨u,v,w,s,hu,hv,he,hgK,hs,hw,hsg,hp⟩ := h a ha ha₀
  let g := Nat.gcd u v
  obtain ⟨hg,hu',hv',he',hcop,hum,hvm,hwm⟩ := normalize_positive_triple u v w hu hv he
  change 0 < g at hg
  change 0 < u/g at hu'
  change 0 < v/g at hv'
  change u/g+v/g=w/g at he'
  change Nat.gcd (u/g) (v/g)=1 at hcop
  change (u/g)*g=u at hum
  change (v/g)*g=v at hvm
  change (w/g)*g=w at hwm
  refine ⟨u/g,v/g,w/g,s,hu',hv',he',hcop,hs,?_,?_,?_⟩
  · calc
      a^D ≤ K*w := hw
      _ = K*((w/g)*g) := by rw [hwm]
      _ = (K*g)*(w/g) := by ac_rfl
      _ ≤ (K*K)*(w/g) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hgK)
  · exact Nat.le_trans hsg (Nat.mul_le_mul_right _ hKK)
  · intro p hprime hd
    have hprod : (u/g)*(v/g)*(w/g) ∣ u*v*w := by
      refine ⟨g*g*g,?_⟩
      calc
        u*v*w = ((u/g)*g)*((v/g)*g)*((w/g)*g) := by rw [hum,hvm,hwm]
        _ = (u/g*(v/g)*(w/g))*(g*g*g) := by ac_rfl
    have hd' := hp p hprime (Nat.dvd_trans hd hprod)
    exact Nat.dvd_trans hd' ⟨K,by ac_rfl⟩

/-- Fixed prime-power factorization certificates suffice for prime support. -/
theorem corePrime_dvd_pow {p n e : Nat} (hp : CorePrime p) (h : p ∣ n^e) : p ∣ n := by
  induction e with
  | zero =>
    have hh := Nat.le_of_dvd (by decide : 0 < 1) (show p ∣ 1 by simpa using h)
    have := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at h
    rcases corePrime_dvd_mul hp h with hd | hd
    · exact ih hd
    · exact hd

theorem primeSupport_of_product_dvd_pow {u v w K a L s e : Nat}
    (h : u*v*w ∣ (K*consecutiveProduct a L*s)^e) :
    ∀ p, CorePrime p → p ∣ u*v*w → p ∣ K*consecutiveProduct a L*s :=
  fun _ hp hd => corePrime_dvd_pow hp (Nat.dvd_trans hd h)

/-- Standard ABC and raw (not necessarily coprime) certificates suffice. -/
theorem consecutiveSquarefreeDivisorBound_of_abc_rawCertificates (hABC : StandardABC)
    (hcert : ∀ L, 2 ≤ L → RawConsecutiveBelyiCertificate L) : ConsecutiveSquarefreeDivisorBound :=
  consecutiveSquarefreeDivisorBound_of_abc_certificates hABC (fun L hL => rawCertificate_normalize (hcert L hL))

end JSP146.AgentB.Analysis
