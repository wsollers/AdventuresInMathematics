import Aim.Algebra.Arithmetic.Addition.Order
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic

/-! # Adding and cancelling a summand on both sides -/

namespace Aim

universe u

attribute [aim_ring] add_zero zero_add IsAddNegCancel.add_neg_cancel neg_add_cancel neg_neg neg_zero
  neg_add_rev IsAddAssoc.add_assoc

/-- A term and its negative cancel around the term between them. The name
is Mathlib's.

  ∀ a b : X,  a + (b + -a) = b -/
theorem add_neg_cancel_comm_assoc {X : Type u} [AddCommGroup X]
    (a b : X) : a + (b + -a) = b := by
  rw [add_left_comm, IsAddNegCancel.add_neg_cancel, add_zero]

attribute [aim_order_cancel] add_left_inj add_right_inj
attribute [aim_order_sum] add_neg_cancel_left neg_add_cancel_left add_neg_cancel_comm_assoc
  add_left_comm IsAddComm.add_comm

attribute [aim_order_cancel] add_le_add_iff_left add_le_add_iff_right add_lt_add_iff_left
  add_lt_add_iff_right

end Aim
