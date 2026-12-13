module

public import Analysis.BelyiCertificateExtraction

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- The fixed-width certificate exists for every L>=2, without hypotheses.
All polynomial manipulations are over explicit integer coefficient lists. -/
theorem consecutiveRawBelyiCertificate_all (L : Nat) (hL : 2≤L) : RawConsecutiveBelyiCertificate L := by
  let s := belyiAffineState (L-1) (by omega)
  have hr : ∀ r ∈ consecutiveRoots L, s.inRange r := by
    intro r hr
    obtain ⟨j,hj,he⟩ := consecutiveRoots_mem_range hr
    subst r
    change 0≤ascEval (-(j:Int)) [((L-1:Nat):Int),1] ∧ ascEval (-(j:Int)) [((L-1:Nat):Int),1]≤((L-1:Nat):Int)
    simp only [ascEval,Int.mul_zero,Int.add_zero,Int.mul_one]
    omega
  obtain ⟨s',hs',_⟩ := belyi_state_collapse (consecutiveRoots L) s hr
  exact rawCertificate_of_support_state L s' hs'

/-- Standard ABC implies the consecutive-product radical estimate, with no
extra mathematical hypotheses. -/
theorem consecutiveSquarefreeDivisorBound_of_ABC (hABC : StandardABC) : ConsecutiveSquarefreeDivisorBound :=
  consecutiveSquarefreeDivisorBound_of_abc_rawCertificates hABC consecutiveRawBelyiCertificate_all

/-- The required arbitrary-small-power gap control follows from ABC. -/
theorem pointwiseGapPowerBound_of_ABC (hABC : StandardABC) : PointwiseGapPowerBound :=
  pointwiseGapPowerBound_of_consecutiveSquarefreeDivisorBound (consecutiveSquarefreeDivisorBound_of_ABC hABC)

/-- For every nonnegative integer order, the original sequence-index moments
satisfy the exact rational Cauchy criterion under ABC alone. -/
theorem sequencePowerMoment_cauchy_of_ABC (hABC : StandardABC) (k : Nat) :
    FrequencyCauchy (sequenceMomentSum (fun t => t^k)) :=
  sequencePowerMoment_cauchy k (pointwiseGapPowerBound_of_ABC hABC)

/-- ABC implies joint Cauchy convergence of polynomially dominated uniform
rational approximants. The two weight conditions are explicit assumptions
on the input approximation family, not additional number theoretic axioms. -/
theorem sequenceApproxMoment_joint_cauchy_of_ABC (hABC : StandardABC)
    (W : Nat → Nat → Nat) (happrox : UniformRationalApprox W)
    (k : Nat) (hbound : ∀ q, 0<q → ∃ C : Nat, ∀ t, W q t≤C*t^k) :
    ∀ d : Nat, 0<d → ∃ Q X : Nat, 0<Q ∧ 0<X ∧ ∀ r s i j,
      Q≤r → Q≤s → X≤i → X≤j →
      FractionClose d (sequenceMomentSum (W r) i) (r*i) (sequenceMomentSum (W s) j) (s*j) :=
  sequenceApproxMoment_joint_cauchy W happrox k hbound (pointwiseGapPowerBound_of_ABC hABC)

end JSP146.AgentB.Analysis
