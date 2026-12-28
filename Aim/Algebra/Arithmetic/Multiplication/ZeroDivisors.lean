/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Division.Basic
import Aim.Algebra.Arithmetic.Multiplication.Ring
import Aim.Algebra.Structures.Field

/-!
# Products that are zero

A product is zero only when a factor is. Mathlib asks for this as a class,
`NoZeroDivisors`. The project has no such class: the statements ask for the
weakest structure of the ladder in which they hold.

| Statements | It asks for |
|---|---|
| `mul_eq_zero`, `zero_eq_mul`, `mul_ne_zero`, `mul_ne_zero_iff`, `mul_self_eq_zero` | a commutative group with zero, `[CommGroupWithZero R]` |
| `mul_self_eq_mul_self_iff`, `mul_self_eq_one_iff` | a field, `[Field F]`: they also use `-x` |

In a commutative group with zero the proof multiplies by the inverse of a
nonzero factor. So this file comes after `Division/Basic.lean`.

`mul_eq_zero_of_left` and `mul_eq_zero_of_right` need only that `0`
absorbs, and are in `Basic.lean`.
-/

namespace Aim

universe u

/-- A product is zero exactly when a factor is zero.

  ∀ a b : R,  a * b = 0 ↔ a = 0 ∨ b = 0 -/
lemma mul_eq_zero {R : Type u} [CommGroupWithZero R] {a b : R} :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  sorry

/-- `mul_eq_zero` with the equation written the other way.

  ∀ a b : R,  0 = a * b ↔ a = 0 ∨ b = 0 -/
lemma zero_eq_mul {R : Type u} [CommGroupWithZero R] {a b : R} :
    0 = a * b ↔ a = 0 ∨ b = 0 := by
  sorry

/-- The product of two nonzero elements is nonzero.

  ∀ a b : R,  a ≠ 0 → b ≠ 0 → a * b ≠ 0 -/
lemma mul_ne_zero {R : Type u} [CommGroupWithZero R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  sorry

/-- A product is nonzero exactly when both factors are.

  ∀ a b : R,  a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 -/
lemma mul_ne_zero_iff {R : Type u} [CommGroupWithZero R] {a b : R} :
    a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  sorry

/-- A square is zero exactly when the element is.

  ∀ a : R,  a * a = 0 ↔ a = 0 -/
lemma mul_self_eq_zero {R : Type u} [CommGroupWithZero R] {a : R} :
    a * a = 0 ↔ a = 0 := by
  sorry

-- ## Equal squares

/-- Two elements have the same square exactly when they are equal or negations of each other.

  ∀ a b : F,  a * a = b * b ↔ a = b ∨ a = -b -/
lemma mul_self_eq_mul_self_iff {F : Type u} [Field F] {a b : F} :
    a * a = b * b ↔ a = b ∨ a = -b := by
  sorry

/-- The square of an element is one exactly when the element is one or minus one.

  ∀ a : F,  a * a = 1 ↔ a = 1 ∨ a = -1 -/
lemma mul_self_eq_one_iff {F : Type u} [Field F] {a : F} :
    a * a = 1 ↔ a = 1 ∨ a = -1 := by
  sorry

end Aim
