import Aim.Algebra.Theorems.OrderedField.Addition.Addition

/-! # Adding and cancelling a summand on both sides -/

namespace Aim

universe u

attribute [aim_ring] add_zero zero_add IsAddNegCancel.add_neg_cancel neg_add_cancel neg_neg neg_zero
  neg_add_rev IsAddAssoc.add_assoc

section
variable {X : Type u} [Add X] [IsAddAssoc X] [IsAddComm X]

private theorem addLeftComm (a b c : X) : a + (b + c) = b + (a + c) := by
  rw [← IsAddAssoc.add_assoc, IsAddComm.add_comm a b, IsAddAssoc.add_assoc]

variable [Zero X] [Neg X] [IsZeroAdd X] [IsAddNegCancel X]

omit [IsAddComm X] in
private theorem cancelPos (a b : X) : a + (-a + b) = b := by
  rw [← IsAddAssoc.add_assoc, IsAddNegCancel.add_neg_cancel, zero_add]

private theorem cancelNeg (a b : X) : -a + (a + b) = b := by
  rw [← IsAddAssoc.add_assoc, neg_add_cancel, zero_add]

end

/-- A term and its negative cancel around the term between them. The name
is Mathlib's.

  ∀ a b : X,  a + (b + -a) = b -/
theorem add_neg_cancel_comm_assoc {X : Type u}
    [Add X] [IsAddComm X] [IsAddAssoc X] [Neg X] [Zero X] [IsZeroAdd X] [IsAddNegCancel X]
    (a b : X) : a + (b + -a) = b := by
  rw [addLeftComm, IsAddNegCancel.add_neg_cancel, add_zero]

theorem add_eq_add_iff_right {X : Type u} [Add X] [IsAddRightCancel X] (a b c : X) :
    a + c = b + c ↔ a = b :=
  ⟨add_right_cancel c a b, congrArg (· + c)⟩

theorem add_eq_add_iff_left {X : Type u} [Add X] [IsAddLeftCancel X] (a b c : X) :
    c + a = c + b ↔ a = b :=
  ⟨add_left_cancel c a b, congrArg (c + ·)⟩

attribute [aim_order_cancel] add_eq_add_iff_right add_eq_add_iff_left
attribute [aim_order_sum] cancelPos cancelNeg add_neg_cancel_comm_assoc addLeftComm IsAddComm.add_comm

section
variable {X : Type u}
  [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]

-- `add_lt_add_iff_left` is proved, and its proof still rests on an open
-- proof below it. This copy stands in until it does not.
private theorem ltLeftIff (a b c : X) : c + a < c + b ↔ a < b := by
  simp only [IsLTIffLENotLE.lt_iff_le_not_le, add_le_add_iff_left]

attribute [aim_order_cancel] add_le_add_iff_left add_le_add_iff_right ltLeftIff add_lt_add_iff_right

end

end Aim
