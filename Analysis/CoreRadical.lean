module

public import Analysis.ConsecutiveRadicalBridge
public import Analysis.SquarefreeSuccessor

@[expose] public section
namespace JSP146.AgentB.Analysis

def CoreSquarefree (n : Nat) : Prop := ∀ p, CorePrime p → ¬ p^2 ∣ n

theorem corePrime_dvd_mul {p a b : Nat} (hp : CorePrime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp h
  have hup : u ∣ p := he ▸ Nat.dvd_mul_right u v
  rcases hp.2 u hup with h1 | h2
  · right
    have he' : v = p := by simpa [h1] using he
    simpa [he'] using hv
  · left; simpa [h2] using hu

theorem coreSquarefree_dvd {a b : Nat} (h : a ∣ b) (hb : CoreSquarefree b) : CoreSquarefree a :=
  fun p hp hd => hb p hp (Nat.dvd_trans hd h)

theorem coreSquarefree_one : CoreSquarefree 1 := by
  intro p hp hd
  have h := Nat.le_of_dvd (by decide : 0 < 1) hd
  have h2 := Nat.pow_le_pow_left hp.1 2
  omega

theorem prime_gcd_eq_one_of_not_dvd {p n : Nat} (hp : CorePrime p) (h : ¬ p ∣ n) : Nat.gcd p n = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hn
  rcases hp.2 d hd with he | he
  · exact he
  · exact False.elim (h (he ▸ hn))

theorem coreSquarefree_mul_prime {p r : Nat} (hp : CorePrime p) (hr : CoreSquarefree r) (hn : ¬ p ∣ r) : CoreSquarefree (p*r) := by
  intro q hq hd
  by_cases he : q = p
  · subst q
    exact hn (prime_dvd_quotient_of_square_dvd hp (by
      intro h; have hh := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) h
      have hp2 := hp.1
      have hmul := Nat.mul_le_mul_left p hp2
      rw [Nat.mul_comm p 2] at hmul
      rw [Nat.pow_two] at hh
      omega) hd)
  · have hg : Nat.gcd (q^2) p = 1 := Nat.gcd_pow_left_of_gcd_eq_one (corePrime_gcd_eq_one hq hp he)
    rw [Nat.mul_comm] at hd
    have hh := Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd
    rw [hg,Nat.mul_one] at hh
    exact hr q hq hh

theorem coreSquarefree_dvd_of_primeSupport (r n : Nat) (hr : 0 < r) (hs : CoreSquarefree r)
    (h : ∀ p, CorePrime p → p ∣ r → p ∣ n) : r ∣ n := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h1 : r = 1
    · simp [h1]
    · obtain ⟨p,hp,hd⟩ := corePrime_divisor_exists r (by omega)
      obtain ⟨q,he⟩ := hd
      have hqpos : 0 < q := by
        by_cases hh : q = 0
        · simp [hh] at he; omega
        · omega
      have hqlt : q < r := by
        have hh := Nat.mul_le_mul_right q hp.1
        rw [Nat.mul_comm 2 q] at hh
        rw [he]; omega
      have hqd : q ∣ r := by rw [he]; exact Nat.dvd_mul_left _ _
      have hpn : p ∣ n := h p hp ⟨q,he⟩
      have hqn : q ∣ n := ih q hqlt hqpos (coreSquarefree_dvd hqd hs) (fun s hp' hd' => h s hp' (Nat.dvd_trans hd' hqd))
      have hnot : ¬ p ∣ q := by
        intro hdiv
        obtain ⟨v,hv⟩ := hdiv
        apply hs p hp
        exact ⟨v,by rw [he,hv,Nat.pow_two,Nat.mul_assoc]⟩
      have hg := prime_gcd_eq_one_of_not_dvd hp hnot
      have hl := Nat.gcd_mul_lcm p q
      rw [hg,Nat.one_mul] at hl
      rw [he,←hl]
      exact Nat.lcm_dvd hpn hqn

/-- Exact prime support and no repeated prime factor. -/
def IsCoreRadical (n r : Nat) : Prop := r ∣ n ∧ CoreSquarefree r ∧ ∀ p, CorePrime p → p ∣ n → p ∣ r

theorem coreRadical_exists (n : Nat) (hn : 0 < n) : ∃ r, IsCoreRadical n r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · refine ⟨1,by simp [h1],coreSquarefree_one,?_⟩
      intro p hp hd; simpa [h1] using hd
    · obtain ⟨p,hp,hd⟩ := corePrime_divisor_exists n (by omega)
      obtain ⟨q,he⟩ := hd
      have hq : 0 < q := by
        by_cases hh : q = 0
        · simp [hh] at he; omega
        · omega
      have hlt : q < n := by
        have hh := Nat.mul_le_mul_right q hp.1
        rw [Nat.mul_comm 2 q] at hh
        rw [he]; omega
      obtain ⟨r,hr,hs,hcover⟩ := ih q hlt hq
      by_cases hpr : p ∣ r
      · refine ⟨r, Nat.dvd_trans hr (by rw [he]; exact Nat.dvd_mul_left _ _), hs, ?_⟩
        intro s hp' hd'
        rw [he] at hd'
        rcases corePrime_dvd_mul hp' hd' with hsp | hsq
        · rcases hp.2 s hsp with h | h
          · have := hp'.1; omega
          · simpa [h] using hpr
        · exact hcover s hp' hsq
      · refine ⟨p*r,by rw [he]; exact Nat.mul_dvd_mul_left p hr,coreSquarefree_mul_prime hp hs hpr,?_⟩
        intro s hp' hd'
        rw [he] at hd'
        rcases corePrime_dvd_mul hp' hd' with hsp | hsq
        · exact Nat.dvd_trans hsp (Nat.dvd_mul_right _ _)
        · exact Nat.dvd_trans (hcover s hp' hsq) (Nat.dvd_mul_left _ _)

theorem coreRadical_unique {n r s : Nat} (hn : 0 < n) (hr : IsCoreRadical n r) (hs : IsCoreRadical n s) : r = s := by
  have hrp : 0 < r := by
    obtain ⟨q,hq⟩ := hr.1
    by_cases h : r = 0
    · simp [h] at hq; omega
    · omega
  have hsp : 0 < s := by
    obtain ⟨q,hq⟩ := hs.1
    by_cases h : s = 0
    · simp [h] at hq; omega
    · omega
  apply Nat.dvd_antisymm
  · exact coreSquarefree_dvd_of_primeSupport r s hrp hr.2.1 (fun p hp hd => hs.2.2 p hp (Nat.dvd_trans hd hr.1))
  · exact coreSquarefree_dvd_of_primeSupport s r hsp hs.2.1 (fun p hp hd => hr.2.2 p hp (Nat.dvd_trans hd hs.1))

noncomputable def coreRadical (n : Nat) : Nat := if h : 0 < n then Classical.choose (coreRadical_exists n h) else 1

theorem coreRadical_spec (n : Nat) (hn : 0 < n) : IsCoreRadical n (coreRadical n) := by
  rw [coreRadical,dif_pos hn]
  exact Classical.choose_spec (coreRadical_exists n hn)

theorem coreRadical_pos (n : Nat) (hn : 0 < n) : 0 < coreRadical n := by
  obtain ⟨q,hq⟩ := (coreRadical_spec n hn).1
  by_cases h : coreRadical n = 0
  · simp [h] at hq; omega
  · omega

theorem coreRadical_dvd_of_primeSupport {n m : Nat} (hn : 0 < n)
    (h : ∀ p, CorePrime p → p ∣ n → p ∣ m) : coreRadical n ∣ m := by
  have hr := coreRadical_spec n hn
  exact coreSquarefree_dvd_of_primeSupport _ _ (coreRadical_pos n hn) hr.2.1 (fun p hp hd => h p hp (Nat.dvd_trans hd hr.1))

end JSP146.AgentB.Analysis
