module
public import RationalPrime
@[expose] public section
namespace JSP000270.Round19
open NumberField IsDedekindDomain

/-- The ideal norm determines a rational finite place. -/
theorem rational_place_norm_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v w h
  obtain ⟨p, hp, hv, hpn⟩ := rational_place_prime v
  obtain ⟨q, hq, hw, hqn⟩ := rational_place_prime w
  have e : p = q := hpn.symm.trans (h.trans hqn)
  exact HeightOneSpectrum.ext (hv.trans (e ▸ hw.symm))

/-- Rational finite-place valuations of integer coordinates are one exactly
when the associated rational prime does not divide the coordinate. -/
theorem rational_valuation_intCast_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    v.valuation ℚ (z : ℚ) = 1 ↔ ¬ Ideal.absNorm v.asIdeal ∣ z.natAbs := by
  obtain ⟨p, hp, hspan, hnorm⟩ := rational_place_prime v
  have he (x : ℤ) : Rat.ringOfIntegersEquiv.symm x = algebraMap ℤ (𝓞 ℚ) x := by simp
  have hcast : (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) z) := by simp
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff,
      hnorm, hspan, Ideal.mem_span_singleton, ← he z, ← he (p : ℤ)]
  apply not_congr
  constructor
  · rintro ⟨w, hw⟩
    have h := congrArg Rat.ringOfIntegersEquiv hw
    simp only [RingEquiv.apply_symm_apply, map_mul] at h
    exact Int.natAbs_dvd_natAbs.mpr ⟨_, h⟩
  · intro h
    have h' : (p : ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h)
    obtain ⟨w, hw⟩ := h'
    exact ⟨Rat.ringOfIntegersEquiv.symm w, by rw [hw, map_mul]⟩

#print axioms rational_place_norm_injective
#print axioms rational_valuation_intCast_eq_one_iff
end JSP000270.Round19
