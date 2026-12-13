import Analysis.BelyiNormalization
namespace JSP146.AgentB.Analysis

/-- For two consecutive factors, the identity a+1=a+1 gives a degree-one certificate. -/
theorem consecutiveBelyiCertificate_two : ConsecutiveBelyiCertificate 2 := by
  refine ⟨1,1,1,by decide,by decide,by decide,?_⟩
  intro a ha ha₀
  refine ⟨a,1,a+1,1,ha,by decide,rfl,by simp,by decide,by simp,by simp,?_⟩
  intro p hp hd
  simpa [consecutiveProduct,finProd] using hd

/-- For three consecutive factors, 1+a(a+2)=(a+1)^2 gives degree two.
No unproved Belyi existence input is used. -/
theorem consecutiveBelyiCertificate_three : ConsecutiveBelyiCertificate 3 := by
  refine ⟨2,1,1,by decide,by decide,by decide,?_⟩
  intro a ha ha₀
  have hpos : 0 < a*(a+2) := Nat.mul_pos ha (by omega)
  have he : 1+a*(a+2)=(a+1)^2 := by
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    rw [show a*2=a+a by omega]
    omega
  refine ⟨1,a*(a+2),(a+1)^2,1,by decide,hpos,he,by simp,by decide,?_,by simp,?_⟩
  · simpa using Nat.pow_le_pow_left (show a ≤ a+1 by omega) 2
  · intro p hp hd
    simp only [Nat.one_mul] at hd
    have hN : consecutiveProduct a 3 = a*(a+1)*(a+2) := by
      simp [consecutiveProduct,finProd,Nat.mul_assoc]
    have hdiv := corePrime_dvd_mul hp hd
    rcases hdiv with h | h
    · rcases corePrime_dvd_mul hp h with hd₀ | hd₂
      · rw [Nat.one_mul,Nat.mul_one,hN]
        exact Nat.dvd_trans hd₀ (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
      · rw [Nat.one_mul,Nat.mul_one,hN]
        exact Nat.dvd_trans hd₂ (Nat.dvd_mul_left _ _)
    · have hd₁ := corePrime_dvd_pow hp h
      rw [Nat.one_mul,Nat.mul_one,hN]
      exact Nat.dvd_trans hd₁ (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))

theorem abc_radical_three (hABC : StandardABC) : ∃ C : Nat, ∀ a : Nat, 0 < a → a ≤ C*coreRadical (consecutiveProduct a 3) := by
  simpa using consecutive_radical_bound_of_abc_certificate hABC 3 (by decide) consecutiveBelyiCertificate_three
end JSP146.AgentB.Analysis
