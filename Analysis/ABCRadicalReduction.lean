module

public import Analysis.CoreRadical

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Integer-exponent formulation of the ordinary ABC conjecture, restricted
    to positive coprime triples. Quantifying over k >= 1 is equivalent
    mathematically to quantifying over positive real epsilon. -/
def StandardABC : Prop := ∀ k : Nat, 0 < k → ∃ C : Nat, ∀ u v w : Nat,
  0 < u → 0 < v → u+v=w → Nat.gcd u v=1 →
  w^k ≤ C*(coreRadical (u*v*w))^(k+1)

/-- Arithmetic interface of a polynomial Belyi certificate for the L roots.
    D is the degree of the map; the squarefree residual polynomial has degree
    at most D+1-L. K absorbs fixed denominators, gcds, and growth constants.
    This interface is not assumed to follow from ABC in this file. -/
def ConsecutiveBelyiCertificate (L : Nat) : Prop :=
  ∃ D K a₀ : Nat, 0 < D ∧ L ≤ D+1 ∧ 0 < K ∧ ∀ a : Nat, 0 < a → a₀ ≤ a →
    ∃ u v w s : Nat, 0 < u ∧ 0 < v ∧ u+v=w ∧ Nat.gcd u v=1 ∧ 0 < s ∧
      a^D ≤ K*w ∧ s ≤ K*a^(D+1-L) ∧
      (∀ p, CorePrime p → p ∣ u*v*w → p ∣ K*consecutiveProduct a L*s)

theorem corePrime_support_radical_residual {n N K s : Nat} (hn : 0 < n) (hN : 0 < N)
    (h : ∀ p, CorePrime p → p ∣ n → p ∣ K*N*s) :
    coreRadical n ∣ K*coreRadical N*s := by
  apply coreRadical_dvd_of_primeSupport hn
  intro p hp hd
  rcases corePrime_dvd_mul hp (h p hp hd) with h' | h'
  · rcases corePrime_dvd_mul hp h' with hk | hN'
    · exact Nat.dvd_trans (Nat.dvd_trans hk (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (Nat.dvd_trans ((coreRadical_spec N hN).2.2 p hp hN') (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  · exact Nat.dvd_trans h' (Nat.dvd_mul_left _ _)

private theorem le_of_pow_le_pow {a b k : Nat} (hk : 0 < k) (h : a^k ≤ b^k) : a ≤ b := by
  by_cases he : a ≤ b
  · exact he
  · have hh := Nat.pow_lt_pow_left (show b < a by omega) (show k ≠ 0 by omega)
    omega

/-- The exact exponent calculation: loss of two degrees, not a loss
    proportional to L. No real powers or asymptotic lemmas required. -/
theorem abc_certificate_growth (a L D K C w r s : Nat)
    (ha : 0 < a) (hL : 2 ≤ L) (hD : 0 < D) (hLD : L ≤ D+1)
    (hw : a^D ≤ K*w) (hs : s ≤ K*a^(D+1-L))
    (habc : w^D ≤ C*(K*r*s)^(D+1)) :
    a^(L-2) ≤ (K^D*C*(K*K)^(D+1)+1)*r := by
  let M := K^D*C*(K*K)^(D+1)
  let E := D+1-L
  have hpower : a^(D*D) ≤ M*(r^(D+1)*a^(E*(D+1))) := by
    calc
      a^(D*D) = (a^D)^D := Nat.pow_mul ..
      _ ≤ (K*w)^D := Nat.pow_le_pow_left hw D
      _ = K^D*w^D := Nat.mul_pow ..
      _ ≤ K^D*(C*(K*r*s)^(D+1)) := Nat.mul_le_mul_left _ habc
      _ ≤ K^D*(C*(K*r*(K*a^E))^(D+1)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        exact Nat.mul_le_mul_left _ hs
      _ = M*(r^(D+1)*a^(E*(D+1))) := by
        dsimp [M]
        rw [show K*r*(K*a^E) = (K*K)*r*a^E by ac_rfl]
        rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
        ac_rfl
  have he : (L-2)+E = D-1 := by dsimp [E]; omega
  have hdegree : ((L-2)+E)*(D+1) ≤ D*D := by
    rw [he]
    have hD' : D-1+1=D := by omega
    have h := congrArg (fun n : Nat => n*D) hD'
    change (D-1+1)*D = D*D at h
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hsmall : (a^(L-2))^(D+1)*a^(E*(D+1)) ≤ M*(r^(D+1)*a^(E*(D+1))) := by
    calc
      (a^(L-2))^(D+1)*a^(E*(D+1)) = a^(((L-2)+E)*(D+1)) := by
        rw [←Nat.pow_mul,←Nat.pow_add,←Nat.add_mul]
      _ ≤ a^(D*D) := Nat.pow_le_pow_right ha hdegree
      _ ≤ _ := hpower
  have hcancel : (a^(L-2))^(D+1) ≤ M*r^(D+1) := by
    apply Nat.le_of_mul_le_mul_left (c := a^(E*(D+1))) _ (Nat.pow_pos ha)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hsmall
  apply le_of_pow_le_pow (k := D+1) (by omega)
  rw [Nat.mul_pow]
  have hM : M ≤ (M+1)^(D+1) := by
    calc
      M ≤ (M+1)^1 := by simp
      _ ≤ (M+1)^(D+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans hcancel (Nat.mul_le_mul_right _ hM)

/-- Standard ABC plus an explicit Belyi certificate for one fixed block
    implies the desired radical lower bound. The finite exceptional range
    a<a₀ is absorbed into the constant. -/
theorem consecutive_radical_bound_of_abc_certificate (hABC : StandardABC) (L : Nat)
    (hL : 2 ≤ L) (hcert : ConsecutiveBelyiCertificate L) :
    ∃ C : Nat, ∀ a : Nat, 0 < a → a^(L-2) ≤ C*coreRadical (consecutiveProduct a L) := by
  obtain ⟨D,K,a₀,hD,hLD,hK,hcert⟩ := hcert
  obtain ⟨C,hC⟩ := hABC D hD
  let M := K^D*C*(K*K)^(D+1)+1
  refine ⟨M+a₀^(L-2),?_⟩
  intro a ha
  let N := consecutiveProduct a L
  let r := coreRadical N
  have hN : 0 < N := consecutiveProduct_pos a L ha
  have hr : 0 < r := coreRadical_pos N hN
  change a^(L-2) ≤ (M+a₀^(L-2))*r
  by_cases hsmall : a < a₀
  · have h₁ := Nat.pow_le_pow_left (Nat.le_of_lt hsmall) (L-2)
    have h₂ : a₀^(L-2) ≤ (M+a₀^(L-2))*r := by
      calc
        a₀^(L-2) = a₀^(L-2)*1 := by simp
        _ ≤ (M+a₀^(L-2))*r := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans h₁ h₂
  · obtain ⟨u,v,w,s,hu,hv,he,hg,hsp,hw,hs,hprime⟩ := hcert a ha (by omega)
    have hwp : 0 < w := by omega
    have hn : 0 < u*v*w := Nat.mul_pos (Nat.mul_pos hu hv) hwp
    have hrad := corePrime_support_radical_residual hn hN hprime
    have habc := hC u v w hu hv he hg
    have hradpos : 0 < K*r*s := Nat.mul_pos (Nat.mul_pos hK hr) hsp
    have hbound := Nat.le_of_dvd hradpos hrad
    have habc' := Nat.le_trans habc (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound (D+1)))
    have hh := abc_certificate_growth a L D K C w r s ha hL hD hLD hw hs habc'
    exact Nat.le_trans hh (Nat.mul_le_mul_right r (show M ≤ M+a₀^(L-2) by omega))

/-- The remaining certificate-existence theorem is explicit, not an axiom. -/
theorem consecutiveSquarefreeDivisorBound_of_abc_certificates (hABC : StandardABC)
    (hcert : ∀ L, 2 ≤ L → ConsecutiveBelyiCertificate L) : ConsecutiveSquarefreeDivisorBound := by
  intro L hL
  obtain ⟨C,hC⟩ := consecutive_radical_bound_of_abc_certificate hABC L hL (hcert L hL)
  refine ⟨C,?_⟩
  intro a ha
  have hr := coreRadical_spec _ (consecutiveProduct_pos a L ha)
  exact ⟨_,hr.1,hr.2.1,hC a ha⟩
end JSP146.AgentB.Analysis
