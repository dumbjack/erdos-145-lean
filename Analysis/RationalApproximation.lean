module

public import Analysis.ScaledWeightMoments

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Exact distance <= 1/d between two nonnegative fractions a/b and c/e.
The useful interpretation assumes positive denominators. -/
def FractionClose (d a b c e : Nat) : Prop :=
  d*(a*e) ≤ d*(c*b)+b*e ∧ d*(c*b) ≤ d*(a*e)+b*e

theorem fractionClose_symm {d a b c e : Nat} (h : FractionClose d a b c e) : FractionClose d c e a b := by
  exact ⟨by simpa only [Nat.mul_comm b e] using h.2,by simpa only [Nat.mul_comm b e] using h.1⟩

theorem fractionClose_halfPrecision {d a b c e : Nat} (h : FractionClose (2*d) a b c e) : FractionClose d a b c e := by
  unfold FractionClose at *
  simp only [Nat.mul_assoc] at h
  omega

/-- Exact triangle inequality with the usual half-error allocation. -/
theorem fractionClose_triangle {d a b c e f g : Nat} (he : 0 < e)
    (h1 : FractionClose (2*d) a b c e) (h2 : FractionClose (2*d) c e f g) : FractionClose d a b f g := by
  have aux (a b c e f g : Nat) (he : 0 < e)
      (h1 : (2*d)*(a*e) ≤ (2*d)*(c*b)+b*e)
      (h2 : (2*d)*(c*g) ≤ (2*d)*(f*e)+e*g) :
      d*(a*g) ≤ d*(f*b)+b*g := by
    have h1' := Nat.mul_le_mul_right g h1
    have h2' := Nat.mul_le_mul_right b h2
    rw [Nat.add_mul] at h1' h2'
    have ha : 2*(e*(d*(a*g))) ≤ (2*d)*(c*b*g)+e*(b*g) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1'
    have hb : (2*d)*(c*b*g) ≤ 2*(e*(d*(f*b)))+e*(b*g) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2'
    apply Nat.le_of_mul_le_mul_left (c := e) _ he
    rw [Nat.mul_add]
    omega
  exact ⟨aux a b c e f g he h1.1 h2.1,
    by simpa only [Nat.mul_comm b g] using aux f g c e a b he (fractionClose_symm h2).1 (fractionClose_symm h1).1⟩

/-- A family of rational approximants W(q,t)/q has at most 1/q+1/r
pairwise error at all t. This is satisfied by floors of q times a fixed
nonnegative real weight. The real-valued construction is not asserted here. -/
def UniformRationalApprox (W : Nat → Nat → Nat) : Prop :=
  ∀ q r t, 0 < q → 0 < r → W q t*r ≤ W r t*q+(q+r)

theorem sequenceMoment_approx_compare (W : Nat → Nat → Nat) (h : UniformRationalApprox W)
    (q r i : Nat) (hq : 0 < q) (hr : 0 < r) :
    sequenceMomentSum (W q) i*r ≤ sequenceMomentSum (W r) i*q+i*(q+r) := by
  unfold sequenceMomentSum
  let l := List.range i
  let v := fun j => squarefreeSequence (j+1)-squarefreeSequence j
  change sumN l (fun j => W q (v j))*r ≤ sumN l (fun j => W r (v j))*q+i*(q+r)
  have hh := sumN_mono l (fun j => W q (v j)*r) (fun j => W r (v j)*q+(q+r))
    (fun j _ => h q r (v j) hq hr)
  rw [sumN_add',sumN_const] at hh
  have hl : l.length=i := by simp [l]
  rw [hl] at hh
  have aux (a : Nat → Nat) (b : Nat) : sumN l (fun j => a j*b) = sumN l a*b := by
    have he : (fun j => a j*b) = (fun j => b*a j) := by funext j; exact Nat.mul_comm _ _
    rw [he,sumN_mul,Nat.mul_comm]
  rwa [aux,aux] at hh

/-- If q,r>=2d then the averaged approximants on the same sample differ
by at most 1/d. No upper bound on the sample values is needed. -/
theorem sequenceMoment_approx_close (W : Nat → Nat → Nat) (h : UniformRationalApprox W)
    (q r i d : Nat) (hd : 0 < d) (hq : 2*d ≤ q) (hr : 2*d ≤ r) :
    FractionClose d (sequenceMomentSum (W q) i) (q*i) (sequenceMomentSum (W r) i) (r*i) := by
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have aux (q r : Nat) (hq : 2*d ≤ q) (hr : 2*d ≤ r) (hq0 : 0 < q) (hr0 : 0 < r) :
      d*(sequenceMomentSum (W q) i*(r*i)) ≤ d*(sequenceMomentSum (W r) i*(q*i))+(q*i)*(r*i) := by
    have ha := Nat.mul_le_mul_right q hr
    have hb := Nat.mul_le_mul_right r hq
    have hb' : 2*d*r ≤ q*r := hb
    have ha' : 2*d*q ≤ q*r := by simpa only [Nat.mul_comm q r] using ha
    have hc : d*(q+r) ≤ q*r := by rw [Nat.mul_add]; simp only [Nat.mul_assoc] at ha' hb'; omega
    have hh := sequenceMoment_approx_compare W h q r i hq0 hr0
    have hh' := Nat.mul_le_mul_left d hh
    rw [Nat.mul_add] at hh'
    have hm : d*(i*(q+r)) ≤ i*(q*r) := by
      calc
        d*(i*(q+r)) = i*(d*(q+r)) := by ac_rfl
        _ ≤ i*(q*r) := Nat.mul_le_mul_left _ hc
    have hle := Nat.le_trans hh' (Nat.add_le_add_left hm _)
    have hmul := Nat.mul_le_mul_right i hle
    rw [Nat.add_mul] at hmul
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul
  exact ⟨aux q r hq hr hq0 hr0,by simpa only [Nat.mul_comm (r*i) (q*i)] using aux r q hr hq hr0 hq0⟩

/-- Joint Cauchy criterion: the sample size AND rational approximation scale
may vary independently. Only polynomial domination at each fixed scale is
required. This is the analytic uniform-approximation step for general real
nonnegative weights, expressed before invoking Mathlib real completeness. -/
theorem sequenceApproxMoment_joint_cauchy (W : Nat → Nat → Nat) (happrox : UniformRationalApprox W)
    (k : Nat) (hbound : ∀ q, 0 < q → ∃ C : Nat, ∀ t, W q t ≤ C*t^k)
    (hgap : PointwiseGapPowerBound) :
    ∀ d : Nat, 0 < d → ∃ Q X : Nat, 0 < Q ∧ 0 < X ∧ ∀ r s i j,
      Q ≤ r → Q ≤ s → X ≤ i → X ≤ j →
      FractionClose d (sequenceMomentSum (W r) i) (r*i) (sequenceMomentSum (W s) j) (s*j) := by
  intro d hd
  let Q := 8*d
  have hQ : 0 < Q := by dsimp [Q]; omega
  obtain ⟨C,hC⟩ := hbound Q hQ
  obtain ⟨X,hX,hc⟩ := sequenceRationalWeightMoment_cauchy (W Q) Q k C hQ hC hgap (4*d) (by omega)
  refine ⟨Q,X,hQ,hX,?_⟩
  intro r s i j hr hs hi hj
  have hq4 : 2*(4*d) ≤ Q := by dsimp [Q]; omega
  have h1 := sequenceMoment_approx_close W happrox r Q i (4*d) (by omega) (by omega) hq4
  have h2 : FractionClose (4*d) (sequenceMomentSum (W Q) i) (Q*i) (sequenceMomentSum (W Q) j) (Q*j) := hc i j hi hj
  have h3 := sequenceMoment_approx_close W happrox Q s j (4*d) (by omega) hq4 (by omega)
  have hi0 : 0 < Q*i := Nat.mul_pos hQ (by omega)
  have hj0 : 0 < Q*j := Nat.mul_pos hQ (by omega)
  have h1' : FractionClose (2*(2*d)) (sequenceMomentSum (W r) i) (r*i) (sequenceMomentSum (W Q) i) (Q*i) := by
    rw [show 2*(2*d)=4*d by omega]
    exact h1
  have h2' : FractionClose (2*(2*d)) (sequenceMomentSum (W Q) i) (Q*i) (sequenceMomentSum (W Q) j) (Q*j) := by
    rw [show 2*(2*d)=4*d by omega]
    exact h2
  have h3' : FractionClose (2*(2*d)) (sequenceMomentSum (W Q) j) (Q*j) (sequenceMomentSum (W s) j) (s*j) := by
    rw [show 2*(2*d)=4*d by omega]
    exact h3
  have h12 := fractionClose_triangle (d := 2*d) hi0 h1' h2'
  exact fractionClose_triangle hj0 h12 (fractionClose_halfPrecision h3')

#print axioms fractionClose_symm
#print axioms fractionClose_halfPrecision
#print axioms fractionClose_triangle
#print axioms sequenceMoment_approx_compare
#print axioms sequenceMoment_approx_close
#print axioms sequenceApproxMoment_joint_cauchy
end JSP146.AgentB.Analysis
