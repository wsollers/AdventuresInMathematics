import Aim.Algebra.Theorems.OrderedField.Multiplication.Multiplication
import Aim.Algebra.Theorems.OrderedField.Order.Rules
import Aim.Algebra.Numerals

/-! # Expanding products and cancelling signed or nonzero factors -/

namespace Aim

universe u

private theorem mul_left_comm {F : Type u} [Mul F] [IsMulAssoc F] [IsMulComm F]
    (a b c : F) : a * (b * c) = b * (a * c) := by ac_rfl

-- A coefficient such as 3 expands to three copies through distributivity.
private theorem expand_coefficient {F : Type u} [Add F] [One F] (n : Nat) :
    OfNat.ofNat (α := F) (n + 2) = (numeral n : F) + 1 := rfl

attribute [aim_product] expand_coefficient numeral_zero numeral_succ
attribute [aim_product] IsMulAssoc.mul_assoc mul_left_comm IsMulComm.mul_comm
  IsMulAdd.mul_add IsAddMul.add_mul IsZeroMul.zero_mul IsMulZero.mul_zero
  IsOneMul.one_mul IsMulOne.mul_one neg_mul mul_neg

attribute [aim_expand] IsMulAdd.mul_add IsAddMul.add_mul mul_sub sub_mul

theorem mul_eq_mul_right_iff {F : Type u} [Field F] {a b c : F} (hc : c ≠ 0) :
    a * c = b * c ↔ a = b :=
  ⟨mul_right_cancel c a b hc, congrArg (· * c)⟩

section
variable {F : Type u} [OrderedField F] {a b c : F}

theorem mul_lt_mul_iff_of_neg_right (hc : c < 0) : a * c < b * c ↔ b < a := by
  have hn : 0 < -c := by aim_sub_order
  have rev (x y : F) : -x < -y ↔ y < x := by aim_sub_order
  simpa only [mul_neg, rev] using (mul_lt_mul_iff_of_pos_right (a := -c) (b := b) (c := a) hn)

theorem mul_le_mul_iff_of_neg_right (hc : c < 0) : a * c ≤ b * c ↔ b ≤ a :=
  le_iff_of_reverse_lt_iff (mul_lt_mul_iff_of_neg_right hc)

theorem mul_le_mul_iff_of_pos_right (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b :=
  le_iff_of_reverse_lt_iff (mul_lt_mul_iff_of_pos_right hc)

private theorem mul_eq_mul_left_iff {K : Type u} [Field K] {x y z : K} (hz : z ≠ 0) :
    z * x = z * y ↔ x = y :=
  ⟨mul_left_cancel z x y hz, congrArg (z * ·)⟩

private theorem cancel_lt_neg_left (hc : c < 0) :
    c * a < c * b ↔ b < a := by
  rw [IsMulComm.mul_comm c a, IsMulComm.mul_comm c b]
  exact mul_lt_mul_iff_of_neg_right hc

private theorem cancel_le_neg_left (hc : c < 0) :
    c * a ≤ c * b ↔ b ≤ a := by
  rw [IsMulComm.mul_comm c a, IsMulComm.mul_comm c b]
  exact mul_le_mul_iff_of_neg_right hc

private theorem cancel_le_pos_left (hc : 0 < c) :
    c * a ≤ c * b ↔ a ≤ b := by
  rw [IsMulComm.mul_comm c a, IsMulComm.mul_comm c b]
  exact mul_le_mul_iff_of_pos_right hc

end

attribute [aim_factor_cancel] mul_eq_mul_right_iff mul_lt_mul_iff_of_pos_right
  mul_lt_mul_iff_of_neg_right mul_le_mul_iff_of_pos_right mul_le_mul_iff_of_neg_right
  mul_eq_mul_left_iff mul_lt_mul_iff_of_pos_left cancel_lt_neg_left cancel_le_neg_left cancel_le_pos_left

end Aim
