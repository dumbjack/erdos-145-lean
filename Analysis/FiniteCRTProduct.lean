module

public import Analysis.GapDensityCauchy

@[expose] public section
namespace JSP146.AgentB.Analysis

/-- Equality of residues gives divisibility of the nonnegative difference. -/
theorem dvd_sub_of_same_mod (q n m : Nat) (hnm : n ≤ m) (he : n%q = m%q) : q ∣ m-n := by
  have h1 := Nat.div_add_mod n q
  have h2 := Nat.div_add_mod m q
  rw [← he] at h2
  have hh : m-n = q*(m/q)-q*(n/q) := by omega
  rw [hh]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem crt_pair_injective (a b n m : Nat) (hcop : Nat.gcd a b = 1)
    (hn : n<a*b) (hm : m<a*b) (he : (n%a,n%b) = (m%a,m%b)) : n=m := by
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have aux (u v : Nat) (hu : u<a*b) (hv : v<a*b) (h : u≤v)
      (h₁ : u%a=v%a) (h₂ : u%b=v%b) : u=v := by
    have hD := Nat.lcm_dvd (dvd_sub_of_same_mod a u v h h₁) (dvd_sub_of_same_mod b u v h h₂)
    have hL := Nat.gcd_mul_lcm a b
    rw [hcop, Nat.one_mul] at hL
    rw [hL] at hD
    by_cases hne : u=v
    · exact hne
    · have hpos : 0<v-u := by omega
      have hle := Nat.le_of_dvd hpos hD
      omega
  by_cases h : n≤m
  · exact aux n m hn hm h ha hb
  · exact (aux m n hm hn (by omega) ha.symm hb.symm).symm

def residueGrid (xs ys : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun a => ys.map fun b => (a,b)

theorem mem_residueGrid (xs ys : List Nat) (v : Nat × Nat) :
    v ∈ residueGrid xs ys ↔ v.1 ∈ xs ∧ v.2 ∈ ys := by
  rcases v with ⟨a,b⟩
  simp [residueGrid, List.mem_flatMap, List.mem_map]

theorem residueGrid_nodup (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup) :
    (residueGrid xs ys).Nodup := by
  unfold residueGrid
  apply nodup_flatMap_of_disjoint _ _ hx
  · intro a ha
    apply nodup_map_of_inj_on _ _ hy
    intro b hb c hc h
    exact congrArg Prod.snd h
  · intro a ha b hb hne z hz hz'
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hz
    obtain ⟨v,hv,he'⟩ := List.mem_map.mp hz'
    exact hne (congrArg Prod.fst (he.trans he'.symm))

theorem residueGrid_length (xs ys : List Nat) : (residueGrid xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [residueGrid]
  | cons a xs ih =>
    change (ys.map (fun b => (a,b)) ++ residueGrid xs ys).length = (xs.length+1)*ys.length
    rw [List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- An injective finite image with the same size as its containing list is
surjective; proof by erasing a missing element. -/
theorem complete_of_equal_length {α : Type} (xs ys : List α) (hn : xs.Nodup)
    (hs : ∀ a ∈ xs, a ∈ ys) (hl : xs.length = ys.length) : ∀ a ∈ ys, a ∈ xs := by
  classical
  intro a ha
  by_cases h : a ∈ xs
  · exact h
  · have hsub : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have hne : b ≠ a := by intro e; subst b; exact h hb
      exact (List.mem_erase_of_ne hne).2 (hs b hb)
    have hle := nodup_length_le_of_mem _ _ hn hsub
    rw [List.length_erase_of_mem ha] at hle
    have hpos := List.length_pos_of_mem ha
    omega

/-- Exact finite CRT bijection, not merely uniqueness. -/
theorem crt_pair_image_complete (a b : Nat) (ha : 0<a) (hb : 0<b) (hc : Nat.gcd a b = 1) :
    ∀ v : Nat × Nat, v ∈ ((List.range (a*b)).map (fun n => (n%a,n%b))) ↔
       v ∈ residueGrid (List.range a) (List.range b) := by
  let xs := (List.range (a*b)).map (fun n => (n%a,n%b))
  let ys := residueGrid (List.range a) (List.range b)
  have hn : xs.Nodup := nodup_map_of_inj_on _ _ List.nodup_range (fun n hn m hm he =>
    crt_pair_injective a b n m hc (List.mem_range.mp hn) (List.mem_range.mp hm) he)
  have hs : ∀ v ∈ xs, v ∈ ys := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
    exact (mem_residueGrid _ _ _).2 ⟨List.mem_range.mpr (Nat.mod_lt _ ha),List.mem_range.mpr (Nat.mod_lt _ hb)⟩
  have hl : xs.length = ys.length := by simp [xs,ys,residueGrid_length]
  intro v
  exact ⟨hs v, complete_of_equal_length xs ys hn hs hl v⟩

theorem countP_same_members {α : Type} (xs ys : List α) (p : α → Bool)
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.countP p = ys.countP p := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  have hx' : (xs.filter p).Nodup := List.Pairwise.sublist List.filter_sublist hx
  have hy' : (ys.filter p).Nodup := List.Pairwise.sublist List.filter_sublist hy
  have h' : ∀ a, a ∈ xs.filter p ↔ a ∈ ys.filter p := by intro a; simp only [List.mem_filter,h a]
  exact Nat.le_antisymm (nodup_length_le_of_mem _ _ hx' (fun a ha => (h' a).1 ha))
    (nodup_length_le_of_mem _ _ hy' (fun a ha => (h' a).2 ha))

theorem countP_grid_and (xs ys : List Nat) (f g : Nat → Bool) :
    (residueGrid xs ys).countP (fun v => f v.1 && g v.2) = xs.countP f * ys.countP g := by
  induction xs with
  | nil => simp [residueGrid]
  | cons a xs ih =>
    change ((ys.map (fun b => (a,b))) ++ residueGrid xs ys).countP (fun v => f v.1 && g v.2) = (a::xs).countP f * ys.countP g
    rw [List.countP_append, List.countP_map, ih,List.countP_cons]
    cases h : f a <;> simp [Function.comp_def,h,Nat.add_mul,Nat.add_comm]

/-- Count of accepted residues for two independent local tests factors
exactly over coprime moduli. -/
theorem crt_pair_count_product (a b : Nat) (f g : Nat → Bool)
    (ha : 0<a) (hb : 0<b) (hc : Nat.gcd a b = 1) :
    (List.range (a*b)).countP (fun n => f (n%a) && g (n%b)) =
      (List.range a).countP f * (List.range b).countP g := by
  let xs := (List.range (a*b)).map (fun n => (n%a,n%b))
  let ys := residueGrid (List.range a) (List.range b)
  have hx : xs.Nodup := nodup_map_of_inj_on _ _ List.nodup_range (fun n hn m hm he =>
    crt_pair_injective a b n m hc (List.mem_range.mp hn) (List.mem_range.mp hm) he)
  have hy : ys.Nodup := residueGrid_nodup _ _ List.nodup_range List.nodup_range
  have he := countP_same_members xs ys (fun v => f v.1 && g v.2) hx hy (crt_pair_image_complete a b ha hb hc)
  rw [countP_grid_and] at he
  simpa [xs,ys,List.countP_map,Function.comp_def] using he

/-- Product of local Boolean predicates, evaluated on their residue classes. -/
def localTests : (B : Nat) → (Fin B → Nat) → (Fin B → Nat → Bool) → Nat → Bool
  | 0, _, _, _ => true
  | B+1, q, f, n => f 0 (n % q 0) && localTests B (fun i => q i.succ) (fun i => f i.succ) n

theorem localTests_congr (B : Nat) (q : Fin B → Nat) (f : Fin B → Nat → Bool)
    (n m : Nat) (h : ∀ i, n % q i = m % q i) :
    localTests B q f n = localTests B q f m := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [localTests,h 0,ih (fun i => q i.succ) (fun i => f i.succ) (fun i => h i.succ)]

theorem dvd_finProd_each (B : Nat) (q : Fin B → Nat) (i : Fin B) : q i ∣ finProd B q := by
  induction B with
  | zero => exact Fin.elim0 i
  | succ B ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (fun j => q j.succ) j) (Nat.dvd_mul_left _ _)

theorem localTests_period (B : Nat) (q : Fin B → Nat) (f : Fin B → Nat → Bool) (n : Nat) :
    localTests B q f (n % finProd B q) = localTests B q f n := by
  apply localTests_congr
  intro i
  exact Nat.mod_mod_of_dvd n (dvd_finProd_each B q i)

theorem localTests_count_product (B : Nat) (q : Fin B → Nat) (f : Fin B → Nat → Bool)
    (hp : ∀ i, 0 < q i) (hc : ∀ i j, i ≠ j → Nat.gcd (q i) (q j) = 1) :
    (List.range (finProd B q)).countP (localTests B q f) =
    finProd B (fun i => (List.range (q i)).countP (f i)) := by
  induction B with
  | zero => simp [finProd,localTests]
  | succ B ih =>
    let r := fun i : Fin B => q i.succ
    let g := fun i : Fin B => f i.succ
    have hpos : 0 < finProd B r := finProd_pos B r (fun i => hp i.succ)
    have hgcd : Nat.gcd (q 0) (finProd B r) = 1 := by
      apply gcd_finProd_eq_one
      intro i
      apply hc
      intro he
      have h := congrArg Fin.val he
      simp at h
    have htail := ih r g (fun i => hp i.succ) (fun i j hij => hc i.succ j.succ (fun he => hij (Fin.succ_inj.mp he)))
    change (List.range (q 0 * finProd B r)).countP (fun n => f 0 (n % q 0) && localTests B r g n) = _
    have he : (fun n => f 0 (n % q 0) && localTests B r g n) =
        (fun n => f 0 (n % q 0) && localTests B r g (n % finProd B r)) := by
      funext n
      rw [localTests_period]
    rw [he,crt_pair_count_product _ _ _ _ (hp 0) hpos hgcd,htail]
    rfl

/-- Exact count for an arbitrary finite list of distinct prime-square moduli,
with independently chosen local acceptance predicates. -/
theorem primeSquare_local_count_product (B : Nat) (p : Fin B → Nat) (f : Fin B → Nat → Bool)
    (hp : ∀ i, CorePrime (p i)) (hi : InjectiveOnFin p) :
    (List.range ((finProd B p)^2)).countP (localTests B (fun i => p i^2) f) =
      finProd B (fun i => (List.range (p i^2)).countP (f i)) := by
  rw [← finProd_square]
  apply localTests_count_product
  · intro i
    exact Nat.pow_pos (by have h := (hp i).1; omega)
  · intro i j hij
    exact Nat.pow_gcd_pow_of_gcd_eq_one (corePrime_gcd_eq_one (hp i) (hp j) (fun he => hij (hi he)))

#print axioms dvd_sub_of_same_mod
#print axioms crt_pair_injective
#print axioms crt_pair_image_complete
#print axioms crt_pair_count_product
#print axioms localTests_count_product
#print axioms primeSquare_local_count_product
end JSP146.AgentB.Analysis
