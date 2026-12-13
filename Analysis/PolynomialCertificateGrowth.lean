module

public import Analysis.BelyiNormalization

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Coefficients in descending order; integer polynomial evaluation at a natural. -/
def intPolyValue (a : Nat) : List Int → Int
  | [] => 0
  | c::cs => c * ((a^cs.length : Nat) : Int) + intPolyValue a cs

def coefficientMass : List Int → Nat
  | [] => 0
  | c::cs => c.natAbs + coefficientMass cs

/-- Absolute polynomial value controlled by coefficient mass times a^degree. -/
theorem intPolyValue_abs_le (a : Nat) (ha : 0 < a) (cs : List Int) :
    (intPolyValue a cs).natAbs ≤ coefficientMass cs * a^(cs.length-1) := by
  induction cs with
  | nil => simp [intPolyValue,coefficientMass]
  | cons c cs ih =>
    have hpow : a^(cs.length-1) ≤ a^cs.length := Nat.pow_le_pow_right ha (by omega)
    calc
      (intPolyValue a (c::cs)).natAbs ≤ (c * ((a^cs.length : Nat) : Int)).natAbs + (intPolyValue a cs).natAbs := Int.natAbs_add_le ..
      _ = c.natAbs*a^cs.length + (intPolyValue a cs).natAbs := by rw [Int.natAbs_mul]; rfl
      _ ≤ c.natAbs*a^cs.length + coefficientMass cs*a^cs.length :=
        Nat.add_le_add_left (Nat.le_trans ih (Nat.mul_le_mul_left _ hpow)) _
      _ = coefficientMass (c::cs)*a^((c::cs).length-1) := by simp [coefficientMass,Nat.add_mul]

/-- A polynomial with positive leading coefficient eventually grows at least
half as fast as the monic polynomial of the same degree, and exceeds any
fixed integer c. The thresholds are explicit. -/
theorem intPolyValue_positive_growth (a c : Nat) (l : Int) (cs : List Int)
    (hl : 0 < l) (hD : 0 < cs.length)
    (ha : 0 < a) (hlarge : 2*coefficientMass cs+c+1 ≤ a) :
    (c : Int) < intPolyValue a (l::cs) ∧
    a^cs.length ≤ 2*(intPolyValue a (l::cs)).natAbs := by
  let b := a^(cs.length-1)
  let m := coefficientMass cs
  have hb : 0 < b := Nat.pow_pos ha
  have haD : a^cs.length = b*a := by
    have h : cs.length = (cs.length-1)+1 := by omega
    calc
      a^cs.length = a^((cs.length-1)+1) := congrArg (fun n => a^n) h
      _ = b*a := Nat.pow_succ .. 
  have ht := intPolyValue_abs_le a ha cs
  change (intPolyValue a cs).natAbs ≤ m*b at ht
  have ht' : -(((m*b : Nat) : Int)) ≤ intPolyValue a cs := by omega
  have hmul : (2*m+c+1)*b ≤ a*b := Nat.mul_le_mul_right b hlarge
  have hcb : c+1 ≤ (c+1)*b := by simpa using Nat.mul_le_mul_left (c+1) (show 1 ≤ b by omega)
  have hm : 2*(m*b)+(c+1)*b ≤ a*b := by
    calc
      2*(m*b)+(c+1)*b = (2*m+c+1)*b := by simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]; ac_rfl
      _ ≤ a*b := hmul
  have hm' : 2*(m*b)+c+1 ≤ a^cs.length := by rw [haD,Nat.mul_comm b a]; omega
  have hlead : ((a^cs.length : Nat) : Int) ≤ l * ((a^cs.length : Nat) : Int) := by
    simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) (show 0 ≤ ((a^cs.length : Nat) : Int) by omega)
  have hval : (c : Int) < intPolyValue a (l::cs) := by
    simp only [intPolyValue]
    omega
  refine ⟨hval,?_⟩
  have hnon : 0 ≤ intPolyValue a (l::cs) := Int.le_trans (by omega : 0 ≤ (c : Int)) (Int.le_of_lt hval)
  have hcast := Int.natAbs_of_nonneg hnon
  have hval' : intPolyValue a (l::cs) = l * ((a^cs.length : Nat) : Int) + intPolyValue a cs := rfl
  omega

/-- A fixed constant difference bounds the gcd of the polynomial values. -/
theorem gcd_le_of_constant_sum (u v c : Nat) (hc : 0 < c) (hu : u=c) : Nat.gcd u v ≤ c := by
  rw [hu]
  exact Nat.le_of_dvd hc (Nat.gcd_dvd_left c v)

end JSP146.AgentB.Analysis

namespace JSP146.AgentB.Analysis

theorem intPolyValue_eventually_pos (l : Int) (cs : List Int) (hl : 0 < l) :
    ∃ a₀ : Nat, ∀ a : Nat, 0 < a → a₀ ≤ a → 0 < intPolyValue a (l::cs) := by
  by_cases h : cs.length = 0
  · have hnil : cs = [] := List.length_eq_zero_iff.mp h
    subst cs
    exact ⟨1,fun a _ _ => by simpa [intPolyValue] using hl⟩
  · refine ⟨2*coefficientMass cs+1,?_⟩
    intro a ha hlarge
    have hh := (intPolyValue_positive_growth a 0 l cs hl (by omega) ha (by omega)).1
    simpa using hh

/-- The remaining purely algebraic task: a polynomial P with constant
c>0, a nonzero residual R of degree <= D+1-L, and a factorization certificate
for P(P-c)c over the prescribed consecutive roots and R. No analytic growth
conditions or gcd bounds are included. Coefficients are in descending order. -/
def ConsecutivePolynomialData (L : Nat) : Prop :=
  ∃ (l r : Int) (cs rs : List Int) (c H e a₀ : Nat),
    0 < l ∧ 0 < r ∧ 0 < cs.length ∧ L ≤ cs.length+1 ∧ rs.length ≤ cs.length+1-L ∧
    0 < c ∧ 0 < H ∧
    ∀ a : Nat, 0 < a → a₀ ≤ a →
      c*(intPolyValue a (l::cs)).natAbs*(intPolyValue a (l::cs)-(c:Int)).natAbs ∣
        (H*consecutiveProduct a L*(intPolyValue a (r::rs)).natAbs)^e

/-- The degree and factorization data automatically give the raw Belyi certificate. -/
theorem rawCertificate_of_polynomialData {L : Nat} (h : ConsecutivePolynomialData L) :
    RawConsecutiveBelyiCertificate L := by
  obtain ⟨l,r,cs,rs,c,H,e,a₀,hl,hr,hD,hLD,hR,hc,hH,hfac⟩ := h
  obtain ⟨a₁,ha₁⟩ := intPolyValue_eventually_pos r rs hr
  let K := H*(c+2+coefficientMass (r::rs))
  have hK : 0 < K := Nat.mul_pos hH (by omega)
  have hKs : c+2+coefficientMass (r::rs) ≤ K := Nat.le_mul_of_pos_left _ hH
  refine ⟨cs.length,K,a₀+a₁+2*coefficientMass cs+c+1,hD,hLD,hK,?_⟩
  intro a ha hlarge
  let P := intPolyValue a (l::cs)
  let R := intPolyValue a (r::rs)
  have hP := intPolyValue_positive_growth a c l cs hl hD ha (by omega)
  change (c:Int) < P ∧ a^cs.length ≤ 2*P.natAbs at hP
  have hPpos : 0 < P := by omega
  have hQpos : 0 < P-(c:Int) := by omega
  have hRpos : 0 < R := ha₁ a ha (by omega)
  have hsum : c+(P-(c:Int)).natAbs=P.natAbs := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add,Int.natAbs_of_nonneg (Int.le_of_lt hQpos),Int.natAbs_of_nonneg (Int.le_of_lt hPpos)]
    omega
  refine ⟨c,(P-(c:Int)).natAbs,P.natAbs,R.natAbs,hc,Int.natAbs_pos.mpr (by omega),hsum,?_,Int.natAbs_pos.mpr (by omega),?_,?_,?_⟩
  · exact Nat.le_trans (gcd_le_of_constant_sum _ _ c hc rfl) (by omega)
  · exact Nat.le_trans hP.2 (Nat.mul_le_mul_right _ (by omega))
  · have hmass := intPolyValue_abs_le a ha (r::rs)
    change R.natAbs ≤ coefficientMass (r::rs)*a^rs.length at hmass
    exact Nat.le_trans hmass (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right ha hR))
  · intro p hp hd
    have hfd := hfac a ha (by omega)
    have hd' : p ∣ c*P.natAbs*(P-(c:Int)).natAbs := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hd
    have hp' := corePrime_dvd_pow hp (Nat.dvd_trans hd' hfd)
    exact Nat.dvd_trans hp' ⟨c+2+coefficientMass (r::rs),by dsimp [K]; ac_rfl⟩

/-- No analytic estimate remains between the finite algebraic data and
ABC's radical consequence. Certificate existence for every L is still open here. -/
theorem consecutiveSquarefreeDivisorBound_of_abc_polynomialData (hABC : StandardABC)
    (h : ∀ L, 2 ≤ L → ConsecutivePolynomialData L) : ConsecutiveSquarefreeDivisorBound :=
  consecutiveSquarefreeDivisorBound_of_abc_rawCertificates hABC (fun L hL => rawCertificate_of_polynomialData (h L hL))
end JSP146.AgentB.Analysis
