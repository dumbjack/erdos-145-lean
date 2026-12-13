module

public import Lean

@[expose] public section

namespace JSP146.AgentB.Analysis

/-- Whether a position lies below the chosen anchor. -/
def belowAnchor (anchor n : Nat) : Bool := decide (n < anchor)

/-- The unsigned offset from an anchor. -/
def offsetMagnitude (anchor n : Nat) : Nat :=
  if n < anchor then anchor - n else n - anchor

/-- Reconstruct a position from its side-of-anchor bit and offset magnitude. -/
def decodeOffset (anchor : Nat) (below : Bool) (distance : Nat) : Nat :=
  if below then anchor - distance else anchor + distance

/-- The side bit and offset magnitude uniquely reconstruct the position. -/
theorem decodeOffset_encode (anchor n : Nat) :
    decodeOffset anchor (belowAnchor anchor n) (offsetMagnitude anchor n) = n := by
  by_cases h : n < anchor
  · simp [decodeOffset, belowAnchor, offsetMagnitude, h]
    omega
  · have h' : anchor ≤ n := by omega
    simp [decodeOffset, belowAnchor, offsetMagnitude, h, h']

/-- The offset code of a position in an interval of width `2T` has magnitude
strictly below `2T`. -/
theorem offsetMagnitude_lt_of_common_interval
    (L T anchor n : Nat)
    (ha : L ≤ anchor) (ha' : anchor < L + 2 * T)
    (hn : L ≤ n) (hn' : n < L + 2 * T) :
    offsetMagnitude anchor n < 2 * T := by
  by_cases h : n < anchor
  · simp [offsetMagnitude, h]
    omega
  · have h' : anchor ≤ n := by omega
    simp [offsetMagnitude, h, h']
    omega

/-- Equality of the anchor and every signed-offset code forces equality of
all selected positions. This makes the `(anchor, sign, distance)` encoding
injective for ordered tuples. -/
theorem positions_eq_of_offset_code
    {B : Nat} (anchor : Nat) (m n : Fin B → Nat)
    (hcode : ∀ i, (belowAnchor anchor (m i), offsetMagnitude anchor (m i)) =
      (belowAnchor anchor (n i), offsetMagnitude anchor (n i))) :
    ∀ i, m i = n i := by
  intro i
  have hside : belowAnchor anchor (m i) = belowAnchor anchor (n i) := by
    simpa using congrArg Prod.fst (hcode i)
  have hoff : offsetMagnitude anchor (m i) = offsetMagnitude anchor (n i) := by
    simpa using congrArg Prod.snd (hcode i)
  calc
    m i = decodeOffset anchor (belowAnchor anchor (m i))
      (offsetMagnitude anchor (m i)) := (decodeOffset_encode anchor (m i)).symm
    _ = decodeOffset anchor (belowAnchor anchor (n i))
      (offsetMagnitude anchor (n i)) := by rw [hside, hoff]
    _ = n i := decodeOffset_encode anchor (n i)

/-- There are `2T` possible offset magnitudes and two side bits, hence at
most `4T` side-offset pairs per non-anchor coordinate. -/
theorem side_offset_code_bound (T : Nat) : 2 * (2 * T) = 4 * T := by omega

#print axioms decodeOffset_encode
#print axioms offsetMagnitude_lt_of_common_interval
#print axioms positions_eq_of_offset_code
#print axioms side_offset_code_bound

end JSP146.AgentB.Analysis
