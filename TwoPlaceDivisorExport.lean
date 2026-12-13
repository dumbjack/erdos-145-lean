module

public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount

public section
namespace JSP000270.Round16
open OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FinitenessOfSupport] [DivisorTheory]

/-- A degree-zero principal divisor supported on at most two specified places
has opposite orders at those places. -/
theorem opposite_orders (P Q : Place F) (hPQ : P ≠ Q) (x : F)
    (hout : ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0) :
    Q.ord x = - P.ord x := by
  classical
  have hs : (divs x).support ⊆ {P,Q} := by
    intro R hR
    by_contra hn
    have hne : R ≠ P ∧ R ≠ Q := by simpa using hn
    exact (Finsupp.mem_support_iff.mp hR) (by simpa using hout R hne.1 hne.2)
  have hd := deg_eq_sum (divs x) hs
  rw [deg_divs, Finset.sum_pair hPQ, divs_apply, divs_apply] at hd
  omega

/-- Equal orders at one of the two possible support places imply a constant
ratio, using the actual upstream product formula and pole criterion. -/
theorem constant_ratio_of_two_places (P Q : Place F) (hPQ : P ≠ Q)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (houtx : ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0)
    (houty : ∀ R : Place F, R ≠ P → R ≠ Q → R.ord y = 0)
    (heq : P.ord x = P.ord y) : ∃ t : K, x = algebraMap K F t * y := by
  have hQ : Q.ord x = Q.ord y := by
    rw [opposite_orders P Q hPQ x houtx, opposite_orders P Q hPQ y houty, heq]
  have hall (R : Place F) : R.ord x = R.ord y := by
    by_cases hRP : R = P
    · simpa [hRP] using heq
    by_cases hRQ : R = Q
    · simpa [hRQ] using hQ
    rw [houtx R hRP hRQ, houty R hRP hRQ]
  obtain ⟨t, ht⟩ := constant_of_reg (x := x/y) (fun R => by
    change 0 ≤ R.ord (x/y)
    rw [R.ord_div hx hy, hall R, sub_self])
  exact ⟨t, by rw [ht, div_mul_cancel₀ _ hy]⟩

/-- With a coordinate normalized to one, non-marked places have order zero. -/
theorem order_zero_off_marks {ι : Type} (f : ι → F) (i₀ : ι) (h₀ : f i₀ = 1)
    (R : Place F) (hR : R ∉ marks f) (i : ι) : R.ord (f i) = 0 := by
  have h : R.ord (f i) = R.ord (f i₀) := by
    by_contra hn
    exact hR ⟨i,i₀,hn⟩
  rw [h, h₀, R.ord_one]

#print axioms opposite_orders
#print axioms constant_ratio_of_two_places
#print axioms order_zero_off_marks
end JSP000270.Round16

namespace JSP000270.Round16
open OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [DivisorTheory]

/-- A zero-sum four-tuple with nonzero complementary pair sums cannot have
one coordinate of strictly smaller order than each of the other three. -/
theorem no_unique_min (P : Place F) (a b c d : F) (ha : a ≠ 0)
    (hs : a+b+c+d = 0) (hab : a+b ≠ 0) (hcd : c+d ≠ 0)
    (h₁ : P.ord a < P.ord b) (h₂ : P.ord a < P.ord c)
    (h₃ : P.ord a < P.ord d) : False := by
  have e : a+b = -(c+d) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_assoc] using hs
  have horder : P.ord (a+b) = P.ord (c+d) := by rw [e, P.ord_neg]
  rw [P.ord_add_of_lt ha h₁] at horder
  have hl := P.min_ord_le hcd
  omega

/-- The actual valuation forces one of the three equal-order pairings
when all four functions have divisor support on the same two places. -/
theorem two_place_pairing (P Q : Place F) (hPQ : P ≠ Q)
    (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a+b+c+d = 0) (hab : a+b ≠ 0) (hcd : c+d ≠ 0)
    (hout : ∀ x ∈ [a,b,c,d], ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0) :
    (P.ord a = P.ord b ∧ P.ord c = P.ord d) ∨
    (P.ord a = P.ord c ∧ P.ord b = P.ord d) ∨
    (P.ord a = P.ord d ∧ P.ord b = P.ord c) := by
  have ha' := opposite_orders P Q hPQ a (hout a (by simp))
  have hb' := opposite_orders P Q hPQ b (hout b (by simp))
  have hc' := opposite_orders P Q hPQ c (hout c (by simp))
  have hd' := opposite_orders P Q hPQ d (hout d (by simp))
  have hmins (R : Place F) :
      ¬ (R.ord a < R.ord b ∧ R.ord a < R.ord c ∧ R.ord a < R.ord d) ∧
      ¬ (R.ord b < R.ord a ∧ R.ord b < R.ord c ∧ R.ord b < R.ord d) ∧
      ¬ (R.ord c < R.ord a ∧ R.ord c < R.ord b ∧ R.ord c < R.ord d) ∧
      ¬ (R.ord d < R.ord a ∧ R.ord d < R.ord b ∧ R.ord d < R.ord c) := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨h1,h2,h3⟩
      exact no_unique_min R a b c d ha hs hab hcd h1 h2 h3
    · rintro ⟨h1,h2,h3⟩
      exact no_unique_min R b a c d hb (by simpa [add_comm b a] using hs)
        (by simpa [add_comm b a] using hab) hcd h1 h2 h3
    · rintro ⟨h1,h2,h3⟩
      exact no_unique_min R c d a b hc (by simpa [add_assoc, add_comm, add_left_comm] using hs)
        hcd hab h3 h1 h2
    · rintro ⟨h1,h2,h3⟩
      exact no_unique_min R d c a b hd (by simpa [add_assoc, add_comm, add_left_comm] using hs)
        (by simpa [add_comm d c] using hcd) hab h3 h1 h2
  have hP := hmins P
  have hQ := hmins Q
  omega

#print axioms no_unique_min
#print axioms two_place_pairing
end JSP000270.Round16

namespace JSP000270.Round16
open OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [DivisorTheory]

/-- Internally proportional complementary pairs of a nondegenerate zero sum
must have the same order. -/
theorem complementary_pair_order (P Q : Place F) (hPQ : P ≠ Q)
    (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a+b+c+d = 0) (hab : a+b ≠ 0) (hcd : c+d ≠ 0)
    (hout : ∀ x ∈ [a,b,c,d], ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0)
    (h₁ : P.ord a = P.ord b) (h₂ : P.ord c = P.ord d) : P.ord a = P.ord c := by
  have pair (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0)
      (hxo : ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0)
      (hyo : ∀ R : Place F, R ≠ P → R ≠ Q → R.ord y = 0)
      (hord : P.ord x = P.ord y) : P.ord (x+y) = P.ord y := by
    obtain ⟨t, ht⟩ := constant_ratio_of_two_places P Q hPQ x y hx hy hxo hyo hord
    have e : x+y = algebraMap K F (t+1) * y := by
      rw [map_add, map_one, add_mul, one_mul, ← ht]
    have ht' : t+1 ≠ 0 := by
      intro hz
      apply hxy
      rw [e, hz, map_zero, zero_mul]
    rw [e, P.ord_C_mul ht']
  have e₁ := pair a b ha hb hab (hout a (by simp)) (hout b (by simp)) h₁
  have e₂ := pair c d hc hd hcd (hout c (by simp)) (hout d (by simp)) h₂
  have e : a+b = -(c+d) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_assoc] using hs
  have e₃ : P.ord (a+b) = P.ord (c+d) := by rw [e, P.ord_neg]
  omega

/-- Main two-place exclusion at the genuine upstream valuation level.
For a normalized nondegenerate four-term zero sum supported on two places,
every coordinate is a constant in the ground field. -/
theorem two_place_normalized_constants (P Q : Place F) (hPQ : P ≠ Q)
    (a b c d : F) (ha : a = 1) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a+b+c+d = 0)
    (hab : a+b ≠ 0) (hac : a+c ≠ 0) (had : a+d ≠ 0)
    (hbc : b+c ≠ 0) (hbd : b+d ≠ 0) (hcd : c+d ≠ 0)
    (hout : ∀ x ∈ [a,b,c,d], ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0) :
    (∃ t : K, algebraMap K F t = b) ∧ (∃ t : K, algebraMap K F t = c) ∧
    (∃ t : K, algebraMap K F t = d) := by
  have ha0 : a ≠ 0 := by simp [ha]
  have hpair := two_place_pairing P Q hPQ a b c d ha0 hb hc hd hs hab hcd hout
  have hall : P.ord a = P.ord b ∧ P.ord a = P.ord c ∧ P.ord a = P.ord d := by
    rcases hpair with h | h | h
    · have e := complementary_pair_order P Q hPQ a b c d ha0 hb hc hd hs hab hcd hout h.1 h.2
      omega
    · have hs' : a+c+b+d = 0 := by simpa [add_assoc, add_comm, add_left_comm] using hs
      have hout' : ∀ x ∈ [a,c,b,d], ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0 := by
        intro x hx; apply hout x; simpa [or_comm, or_left_comm, or_assoc] using hx
      have e := complementary_pair_order P Q hPQ a c b d ha0 hc hb hd hs' hac hbd hout' h.1 h.2
      omega
    · have hs' : a+d+b+c = 0 := by simpa [add_assoc, add_comm, add_left_comm] using hs
      have hout' : ∀ x ∈ [a,d,b,c], ∀ R : Place F, R ≠ P → R ≠ Q → R.ord x = 0 := by
        intro x hx; apply hout x; simpa [or_comm, or_left_comm, or_assoc] using hx
      have e := complementary_pair_order P Q hPQ a d b c ha0 hd hb hc hs' had hbc hout' h.1 h.2
      omega
  have const (x : F) (hx : x ≠ 0) (hmem : x ∈ [a,b,c,d]) (hord : P.ord a = P.ord x) :
      ∃ t : K, algebraMap K F t = x := by
    obtain ⟨t, ht⟩ := constant_ratio_of_two_places P Q hPQ x a hx ha0
      (hout x hmem) (hout a (by simp)) hord.symm
    exact ⟨t, by simpa [ha] using ht.symm⟩
  exact ⟨const b hb (by simp) hall.1, const c hc (by simp) hall.2.1,
    const d hd (by simp) hall.2.2⟩

#print axioms complementary_pair_order
#print axioms two_place_normalized_constants
end JSP000270.Round16

namespace JSP000270.Round16
open OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [DivisorTheory]

/-- A normalized nondegenerate nonconstant four-term function tuple has
at least three marked places. This includes the cases of zero or one mark. -/
theorem three_marks_of_nonconstant (f : Fin 4 → F) (h₀ : f 0 = 1)
    (hne : ∀ i, f i ≠ 0) (hs : f 0+f 1+f 2+f 3 = 0)
    (hpair : ∀ i j : Fin 4, i ≠ j → f i+f j ≠ 0)
    (hnc : ∃ i : Fin 4, Nonconstant (f i)) : 3 ≤ (marks f).ncard := by
  classical
  obtain ⟨i, hi⟩ := hnc
  obtain ⟨P, hP⟩ := hi.exists_pole
  obtain ⟨Q, hQ⟩ := hi.exists_zero
  have hpq : P ≠ Q := by
    intro e
    rw [e] at hP
    omega
  have hm (R : Place F) (hR : R.ord (f i) ≠ 0) : R ∈ marks f := by
    refine ⟨i, 0, ?_⟩
    simpa [h₀] using hR
  have hPm := hm P (ne_of_lt hP)
  have hQm := hm Q (ne_of_gt hQ)
  have hfin := marks_finite f
  have hsub : ({P,Q} : Set (Place F)) ⊆ marks f := by
    intro R hR
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl
    · exact hPm
    · exact hQm
  have hlow := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hpq] at hlow
  by_contra hbad
  have heq : (marks f).ncard = 2 := by omega
  obtain ⟨R,S,hRS,hmarks⟩ := Set.ncard_eq_two.mp heq
  have hout : ∀ x ∈ [f 0,f 1,f 2,f 3], ∀ T : Place F, T ≠ R → T ≠ S → T.ord x = 0 := by
    intro x hx T hTR hTS
    have hTm : T ∉ marks f := by simp [hmarks, hTR, hTS]
    have hzero (j : Fin 4) := order_zero_off_marks f 0 h₀ T hTm j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e|e|e|e <;> rw [e] <;> apply hzero
  have hc := two_place_normalized_constants R S hRS (f 0) (f 1) (f 2) (f 3)
    h₀ (hne 1) (hne 2) (hne 3) hs
    (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 0 3 (by decide))
    (hpair 1 2 (by decide)) (hpair 1 3 (by decide)) (hpair 2 3 (by decide)) hout
  apply hi
  have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hic with rfl|rfl|rfl|rfl
  · exact ⟨1, by simp [h₀]⟩
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

#print axioms three_marks_of_nonconstant
end JSP000270.Round16
