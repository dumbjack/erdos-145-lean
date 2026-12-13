module

public import Lean

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Products in this file are deliberately core-only. -/
def natListProd : List Nat → Nat
  | [] => 1
  | a::xs => a * natListProd xs

theorem natListProd_append (xs ys : List Nat) : natListProd (xs++ys) = natListProd xs * natListProd ys := by
  induction xs with
  | nil => simp [natListProd]
  | cons a xs ih => simp [natListProd,ih,Nat.mul_assoc]

theorem natListSum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

theorem natListProd_perm {xs ys : List Nat} (h : xs.Perm ys) : natListProd xs = natListProd ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [natListProd,ih]
  | swap a b l => simp only [natListProd]; ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem natListSum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem natListProd_le_pow_of_all_le (m : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ m) : natListProd xs ≤ m^xs.length := by
  induction xs with
  | nil => simp [natListProd]
  | cons a xs ih =>
    simp only [natListProd,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (m^xs.length) m]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem natListSum_ge_mul_of_all_ge (m : Nat) (xs : List Nat) (h : ∀ x ∈ xs, m ≤ x) : m*xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    rw [Nat.add_comm (m*xs.length) m]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem nat_product_balance (a m b : Nat) (ha : a ≤ m) (hb : m ≤ b) : a*b ≤ m*(a+b-m) := by
  have he : b = m+(b-m) := by omega
  have hs : a+b-m = a+(b-m) := by omega
  calc
    a*b = a*m+a*(b-m) := by conv => lhs; rw [he]; rw [Nat.mul_add]
    _ ≤ m*a+m*(b-m) := by rw [Nat.mul_comm a m]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _
    _ = m*(a+b-m) := by rw [hs,Nat.mul_add]

/-- Integer AM–GM for a list whose arithmetic mean is bounded by an integer m.
The proof balances one below-mean and one above-mean entry, then removes m. -/
theorem natListProd_le_pow_of_sum_le (m : Nat) (xs : List Nat)
    (hs : xs.sum ≤ m*xs.length) : natListProd xs ≤ m^xs.length := by
  classical
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases hall : ∀ x ∈ xs, x ≤ m
    · simpa [hn] using natListProd_le_pow_of_all_le m xs hall
    · have hhigh : ∃ b ∈ xs, m < b := by
        apply Classical.byContradiction
        intro h
        apply hall
        intro b hb
        apply Classical.byContradiction
        intro hb'
        exact h ⟨b,hb,by omega⟩
      obtain ⟨b,hb,hbgt⟩ := hhigh
      obtain ⟨s,t,hst⟩ := List.mem_iff_append.mp hb
      let ys := s++t
      have hp : xs.Perm (b::ys) := by rw [hst]; exact List.perm_middle
      have hs' := natListSum_perm hp
      have hl' := hp.length_eq
      have hlow : ∃ a ∈ ys, a < m := by
        apply Classical.byContradiction
        intro h
        have hh : ∀ a ∈ ys, m ≤ a := by
          intro a ha
          apply Classical.byContradiction
          intro hh'
          exact h ⟨a,ha,by omega⟩
        have hh' := natListSum_ge_mul_of_all_ge m ys hh
        simp only [List.sum_cons,List.length_cons] at hs' hl'
        rw [hl',Nat.mul_succ] at hs
        omega
      obtain ⟨a,ha,hagt⟩ := hlow
      obtain ⟨s',t',hst'⟩ := List.mem_iff_append.mp ha
      let zs := s'++t'
      have hp' : ys.Perm (a::zs) := by rw [hst']; exact List.perm_middle
      have hperm : xs.Perm (b::a::zs) := hp.trans (hp'.cons b)
      have hsum := natListSum_perm hperm
      have hlen := hperm.length_eq
      let c := a+b-m
      have hlen' : (c::zs).length < n := by simp only [List.length_cons] at hlen ⊢; omega
      have hsum' : (c::zs).sum ≤ m*(c::zs).length := by
        simp only [List.sum_cons,List.length_cons] at hsum hlen ⊢
        rw [hlen,Nat.mul_succ,Nat.mul_succ] at hs
        rw [Nat.mul_succ]
        dsimp [c]
        omega
      have hi := ih (c::zs).length hlen' (c::zs) hsum' rfl
      have hbal := nat_product_balance a m b (by omega) (by omega)
      calc
        natListProd xs = b*(a*natListProd zs) := natListProd_perm hperm
        _ = (a*b)*natListProd zs := by ac_rfl
        _ ≤ (m*c)*natListProd zs := Nat.mul_le_mul_right _ hbal
        _ = m*natListProd (c::zs) := by simp [natListProd,Nat.mul_assoc]
        _ ≤ m*m^(c::zs).length := Nat.mul_le_mul_left _ hi
        _ = m^n := by rw [← hn,show xs.length = (c::zs).length+1 by simp only [List.length_cons] at hlen ⊢; omega,Nat.pow_succ,Nat.mul_comm]


theorem natListProd_replicate (n a : Nat) : natListProd (List.replicate n a) = a^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,natListProd,ih,Nat.pow_succ,Nat.mul_comm]

theorem natListSum_replicate (n a : Nat) : (List.replicate n a).sum = n*a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

/-- Weighted AM–GM, cleared of all denominators. This is exactly the
range inequality for the rational Belyi beta map with positive exponents. -/
theorem betaMap_range_inequality (m n x d : Nat) (hm : 0 < m) (hn : 0 < n) (hx : x ≤ d) :
    (m+n)^(m+n)*x^m*(d-x)^n ≤ m^m*n^n*d^(m+n) := by
  let a := x*n*(m+n)
  let b := (d-x)*m*(m+n)
  let c := m*n*d
  let xs := List.replicate m a ++ List.replicate n b
  have hl : xs.length=m+n := by simp [xs]
  have hs : xs.sum=c*xs.length := by
    rw [hl]
    simp only [xs,natListSum_append,natListSum_replicate,a,b,c]
    calc
      m*(x*n*(m+n))+n*((d-x)*m*(m+n)) = m*n*(m+n)*x+m*n*(m+n)*(d-x) := by ac_rfl
      _ = m*n*(m+n)*(x+(d-x)) := (Nat.mul_add _ _ _).symm
      _ = m*n*d*(m+n) := by rw [Nat.add_sub_of_le hx]; ac_rfl
  have hp := natListProd_le_pow_of_sum_le c xs (Nat.le_of_eq hs)
  rw [hl] at hp
  simp only [xs,natListProd_append,natListProd_replicate,a,b,c,Nat.mul_pow] at hp
  have hcancel : 0 < n^m*m^n := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hm)
  have hh : (n^m*m^n)*((m+n)^(m+n)*x^m*(d-x)^n) ≤
      (n^m*m^n)*(m^m*n^n*d^(m+n)) := by
    calc
      _ = x^m*n^m*(m+n)^m*((d-x)^n*m^n*(m+n)^n) := by rw [Nat.pow_add (m+n) m n]; ac_rfl
      _ ≤ m^(m+n)*n^(m+n)*d^(m+n) := hp
      _ = _ := by rw [Nat.pow_add m m n,Nat.pow_add n m n]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hh hcancel

end JSP146.AgentB.Analysis
