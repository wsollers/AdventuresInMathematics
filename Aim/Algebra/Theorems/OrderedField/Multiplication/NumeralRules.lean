/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Multiplication.Signs
import Aim.Algebra.Theorems.OrderedField.Addition.AdditionSigns
import Aim.Algebra.Numerals

/-!
# Numerals are positive

Tactic support: `aim_side_condition` uses `ofNat_pos` to know that a
numeral such as `2` is positive, hence nonzero, in an ordered field. In a
field without an order this is false: `2 = 0` in the field with two
elements.

Both lemmas rest on `zero_lt_one` and `add_pos`.
-/

namespace Aim

universe u

/-- The sum of `n + 1` ones is positive.

  ∀ n : Nat,  0 < numeral n -/
theorem numeral_pos {F : Type u} [OrderedField F] (n : Nat) :
    (0 : F) < numeral n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact add_pos ih zero_lt_one

/-- A numeral literal from `2` upward is positive.

  ∀ n : Nat,  0 < n + 2,  the literal read in `F` -/
theorem ofNat_pos {F : Type u} [OrderedField F] (n : Nat) :
    (0 : F) < OfNat.ofNat (n + 2) := by
  exact numeral_pos (n + 1)

end Aim
