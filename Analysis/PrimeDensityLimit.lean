import Analysis.ExactGapProduct
import Analysis.GapDensityCauchy
namespace JSP146.AgentB.Analysis

/-- Uniform approximation for every sufficiently large prime cutoff, rather
than just existence of a convenient cutoff. The denominator is the actual
prime-square Euler product period. -/
theorem prime_cutoff_uniform_error (d t y : Nat) (hd : 0 < d)
    (hy : 4*d*(t+1) ≤ y) :
    ∃ X : Nat, 0 < X ∧ ∀ x, X ≤ x →
      let q := primeSievePeriod y
      let c := cutoffGapCount q t y
      d*(trueGapCount x t*q) ≤ d*(c*x)+q*x ∧
      d*(c*x) ≤ d*(trueGapCount x t*q)+q*x := by
  let q := primeSievePeriod y
  let c := cutoffGapCount q t y
  let X := 2*y*y+t+2*d*q+1
  have hpos : 0 < 4*d*(t+1) := Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)
  have hy0 : 0 < y := by omega
  refine ⟨X,by dsimp [X]; omega,?_⟩
  intro x hx
  change d*(trueGapCount x t*q) ≤ d*(c*x)+q*x ∧ d*(c*x) ≤ d*(trueGapCount x t*q)+q*x
  obtain ⟨N,hN,hroot⟩ := square_root_bracket (x+t)
  let E := (t+1)*(x/y+(N-y))
  have hx1 : 2*y*y ≤ x := by dsimp [X] at hx; omega
  have hx2 : t ≤ x := by dsimp [X] at hx; omega
  have hrootmul := mul_root_le x t y N hx1 hx2 hN
  have hEraw : y*(x/y+(N-y)) ≤ 2*x := by
    rw [Nat.mul_add]
    have ha := Nat.mul_div_le x y
    have hb := Nat.mul_le_mul_left y (Nat.sub_le N y)
    omega
  have hE4 : 4*d*E ≤ 2*x := by
    calc
      4*d*E = (4*d*(t+1))*(x/y+(N-y)) := by dsimp [E]; ac_rfl
      _ ≤ y*(x/y+(N-y)) := Nat.mul_le_mul_right _ hy
      _ ≤ 2*x := hEraw
  have hE : 2*d*E ≤ x := by
    have he : 4*d*E = 2*(2*d*E) := by
      have h4 : (4:Nat) = 2*2 := rfl
      calc
        4*d*E = (2*2)*d*E := congrArg (fun v : Nat => v*d*E) h4
        _ = 2*(2*d*E) := by ac_rfl
    omega
  have hc : c ≤ q := by
    unfold c cutoffGapCount
    simpa using (List.countP_le_length (p := fun m => exactGapIndicator (cutoffSquarefree y) (m+1) t) (l := List.range q))
  have hcmul := Nat.mul_le_mul_left (2*d) hc
  have hc' : 2*d*c ≤ x := by dsimp [X] at hx; omega
  have herr : d*(c+E) ≤ x := by
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hE hc'
    omega
  have h := trueGap_prime_product_approximation x t y N hy0 hroot
  change trueGapCount x t*q ≤ c*x+q*c+E*q ∧ c*x ≤ trueGapCount x t*q+q*c+E*q at h
  have herr' : d*(q*c+E*q) ≤ q*x := by
    calc
      d*(q*c+E*q) = q*(d*(c+E)) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
      _ ≤ q*x := Nat.mul_le_mul_left _ herr
  have hleft := Nat.mul_le_mul_left d h.1
  have hright := Nat.mul_le_mul_left d h.2
  rw [Nat.mul_add, Nat.mul_add] at hleft hright
  rw [Nat.mul_add] at herr'
  omega

/-- Cross-multiplied Cauchy criterion for the actual finite prime-product
exact-gap densities as the prime cutoff tends to infinity. -/
theorem prime_density_cauchy (d t : Nat) (hd : 0 < d) :
    ∃ Y : Nat, 0 < Y ∧ ∀ y z, Y ≤ y → Y ≤ z →
      let q := primeSievePeriod y
      let r := primeSievePeriod z
      let c := cutoffGapCount q t y
      let e := cutoffGapCount r t z
      d*(c*r) ≤ d*(e*q)+q*r ∧ d*(e*q) ≤ d*(c*r)+q*r := by
  let Y := 4*(2*d)*(t+1)
  have hY : 0 < Y := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  refine ⟨Y,hY,?_⟩
  intro y z hy hz
  obtain ⟨X,hX,hx⟩ := prime_cutoff_uniform_error (2*d) t y (by omega) hy
  obtain ⟨Z,hZ,hz'⟩ := prime_cutoff_uniform_error (2*d) t z (by omega) hz
  let n := X+Z
  let q := primeSievePeriod y
  let r := primeSievePeriod z
  let c := cutoffGapCount q t y
  let e := cutoffGapCount r t z
  let s := trueGapCount n t
  have a := hx n (by dsimp [n]; omega)
  have b := hz' n (by dsimp [n]; omega)
  change (2*d)*(s*q) ≤ (2*d)*(c*n)+q*n ∧ (2*d)*(c*n) ≤ (2*d)*(s*q)+q*n at a
  change (2*d)*(s*r) ≤ (2*d)*(e*n)+r*n ∧ (2*d)*(e*n) ≤ (2*d)*(s*r)+r*n at b
  change d*(c*r) ≤ d*(e*q)+q*r ∧ d*(e*q) ≤ d*(c*r)+q*r
  have aux (p v f g : Nat) (ha : (2*d)*(f*n) ≤ (2*d)*(s*p)+p*n)
      (hb : (2*d)*(s*v) ≤ (2*d)*(g*n)+v*n) :
      d*(f*v) ≤ d*(g*p)+p*v := by
    have h1 := Nat.mul_le_mul_right v ha
    have h2 := Nat.mul_le_mul_right p hb
    rw [Nat.add_mul] at h1 h2
    have h1' : 2*n*(d*(f*v)) ≤ 2*d*s*p*v+n*(p*v) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1
    have h2' : 2*d*s*p*v ≤ 2*n*(d*(g*p))+n*(p*v) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2
    apply Nat.le_of_mul_le_mul_left (c := 2*n) _ (Nat.mul_pos (by decide) (by dsimp [n]; omega))
    change 2*n*(d*(f*v)) ≤ 2*n*(d*(g*p)+p*v)
    calc
      2*n*(d*(f*v)) ≤ 2*n*(d*(g*p))+2*(n*(p*v)) := by omega
      _ = 2*n*(d*(g*p)+p*v) := by
        exact (calc
          2*n*(d*(g*p)+p*v) = 2*n*(d*(g*p))+(2*n)*(p*v) := Nat.mul_add _ _ _
          _ = 2*n*(d*(g*p))+2*(n*(p*v)) := congrArg (fun a : Nat => 2*n*(d*(g*p))+a) (Nat.mul_assoc 2 n (p*v))).symm
  exact ⟨aux q r c e a.2 b.1,by simpa [Nat.mul_comm q r] using aux r q e c b.2 a.1⟩

#print axioms prime_cutoff_uniform_error
#print axioms prime_density_cauchy
end JSP146.AgentB.Analysis
