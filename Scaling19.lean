module
public import Init
public import Lean
@[expose] public section
namespace JSP000270.Round14

theorem scaled_collision_iff (k g a b c d : Nat) (hg : 0 < g) :
    (g*a)^k + (g*b)^k = (g*c)^k + (g*d)^k ↔
      a^k + b^k = c^k + d^k := by
  simp only [Nat.mul_pow, ← Nat.mul_add]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg) h, fun h => congrArg (g^k * ·) h⟩

theorem primitive_implies_all (k : Nat)
    (h : ∀ a b c d : Nat, a < b → c < d → (∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)) →
      a^k + b^k = c^k + d^k → a = c ∧ b = d) :
    ∀ a b c d : Nat, a < b → c < d → a^k + b^k = c^k + d^k → a = c ∧ b = d := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro c d hab hcd he
    by_cases hp : ∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)
    · exact h a b c d hab hcd hp he
    · classical
      have hex : ∃ g : Nat, 1 < g ∧ g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d := by
        apply Classical.byContradiction; intro hn
        apply hp
        intro g hg hd
        exact hn ⟨g, hg, hd⟩
      obtain ⟨g, hg, ha, hb, hc, hd⟩ := hex
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      obtain ⟨c', rfl⟩ := hc
      obtain ⟨d', rfl⟩ := hd
      have hg0 : 0 < g := by omega
      have hab' : a' < b' := Nat.lt_of_mul_lt_mul_left hab
      have hcd' : c' < d' := Nat.lt_of_mul_lt_mul_left hcd
      have hb' : b' < g*b' := by
        have := Nat.mul_lt_mul_of_pos_right hg (by omega : 0 < b')
        simpa using this
      obtain ⟨e₁,e₂⟩ := ih b' hb' a' c' d' hab' hcd' ((scaled_collision_iff k g a' b' c' d' hg0).mp he)
      exact ⟨congrArg (g * ·) e₁, congrArg (g * ·) e₂⟩
#print axioms scaled_collision_iff
#print axioms primitive_implies_all
end JSP000270.Round14
