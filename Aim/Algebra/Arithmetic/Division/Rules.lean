import Aim.Algebra.Arithmetic.Division.Order

/-!
# Clearing denominators in equations and inequalities

Registrations for the arithmetic tactics. Until 27 December 2026 this file
had its own proved copies of the lemmas it registered. Each now has its
proof under Mathlib's name, in `Basic.lean` or `Order.lean`.
-/

namespace Aim

universe u

attribute [aim_product] IsDivEqMulInv.div_eq_mul_inv
attribute [aim_fraction] mul_div_cancel_right₀ mul_div_cancel_left₀ div_mul_cancel₀
  mul_div_cancel₀ IsMulInvCancel.mul_inv_cancel inv_mul_cancel₀

attribute [aim_cross] div_mul_eq_mul_div
  div_eq_iff eq_div_iff
  div_lt_iff₀ div_lt_iff_of_neg
  lt_div_iff₀ lt_div_iff_of_neg
  div_le_iff₀ div_le_iff_of_neg
  le_div_iff₀ le_div_iff_of_neg

end Aim
