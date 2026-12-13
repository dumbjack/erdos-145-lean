module
public import Scaling19
@[expose] public section
namespace JSP000270.Round15
open JSP000270.Round14

def PositiveSidon (k : Nat) : Prop :=
  ∀ a b c d : Nat, 0 < a → a < b → 0 < c → c < d →
    a^k + b^k = c^k + d^k → a = c ∧ b = d

def PrimitivePositiveSidon (k : Nat) : Prop :=
  ∀ a b c d : Nat, 0 < a → a < b → 0 < c → c < d →
    (∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)) →
    a^k + b^k = c^k + d^k → a = c ∧ b = d

theorem positive_primitive_implies_all (k : Nat) (h : PrimitivePositiveSidon k) : PositiveSidon k := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro c d ha hab hc hcd he
    by_cases hp : ∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)
    · exact h a b c d ha hab hc hcd hp he
    · classical
      have hex : ∃ g : Nat, 1 < g ∧ g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d := by
        apply Classical.byContradiction; intro hn
        exact hp (fun g hg hd => hn ⟨g, hg, hd⟩)
      obtain ⟨g, hg, hga, hgb, hgc, hgd⟩ := hex
      obtain ⟨a', rfl⟩ := hga
      obtain ⟨b', rfl⟩ := hgb
      obtain ⟨c', rfl⟩ := hgc
      obtain ⟨d', rfl⟩ := hgd
      have hg0 : 0 < g := by omega
      have ha' : 0 < a' := by
        apply Nat.pos_of_ne_zero
        intro hzero
        simp [hzero] at ha
      have hc' : 0 < c' := by
        apply Nat.pos_of_ne_zero
        intro hzero
        simp [hzero] at hc
      have hab' := Nat.lt_of_mul_lt_mul_left hab
      have hcd' := Nat.lt_of_mul_lt_mul_left hcd
      have hb' : b' < g*b' := by
        have := Nat.mul_lt_mul_of_pos_right hg (by omega : 0 < b')
        simpa using this
      obtain ⟨e₁,e₂⟩ := ih b' hb' a' c' d' ha' hab' hc' hcd' ((scaled_collision_iff k g a' b' c' d' hg0).mp he)
      exact ⟨congrArg (g * ·) e₁, congrArg (g * ·) e₂⟩

theorem shifted_sidon (k : Nat) (h : PositiveSidon k) :
    ∀ a b c d : Nat, a < b → c < d →
    (a+1)^k + (b+1)^k = (c+1)^k + (d+1)^k → a = c ∧ b = d := by
  intro a b c d hab hcd he
  obtain ⟨e₁,e₂⟩ := h (a+1) (b+1) (c+1) (d+1) (by omega) (by omega) (by omega) (by omega) he
  exact ⟨by omega, by omega⟩

#print axioms positive_primitive_implies_all
#print axioms shifted_sidon
end JSP000270.Round15
