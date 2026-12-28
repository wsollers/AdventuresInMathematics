/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Multiplication.Signs
import Aim.Algebra.Arithmetic.Addition.Signs
import Aim.Algebra.Numerals

/-!
# Numerals are positive

Tactic support: `aim_side_condition` uses `ofNat_pos` to know that a
numeral such as `2` is positive, hence nonzero, in a strictly ordered ring,
and so in an ordered field. In a field without an order this is false:
`2 = 0` in the field with two elements.

Both lemmas rest on `zero_lt_one` and `add_pos`.
-/

namespace Aim

universe u

/-- The sum of `n + 1` ones is positive.

  ∀ n : Nat,  0 < numeral n -/
theorem numeral_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (n : Nat) :
    (0 : R) < numeral n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact add_pos ih zero_lt_one

/-- A numeral literal from `2` upward is positive.

  ∀ n : Nat,  0 < n + 2,  the literal read in `R` -/
theorem ofNat_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (n : Nat) :
    (0 : R) < OfNat.ofNat (n + 2) := by
  exact numeral_pos (n + 1)

end Aim
