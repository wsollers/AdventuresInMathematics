/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field

/-!
# Borrowed: the square root

The square root of a non-negative element of a complete ordered field, used
before the project proves that it exists.

**What is borrowed.** One statement, `exists_nonneg_square_root`: every
`a ≥ 0` has an `r ≥ 0` with `r * r = a`. Its proof is open.

**What is built on it.** `sqrtNonneg a ha` is an `r` chosen from that
statement, and `sqrtNonneg_spec` gives its two properties. Use
`sqrtNonneg_spec`; nothing else is known about the value.

**What repays it.** A proof of `exists_nonneg_square_root` from
completeness: the least upper bound of `{x | 0 ≤ x ∧ x * x ≤ a}`, or the
intermediate value theorem applied to `x * x`. No new assumption is needed,
only the proof.

**Not here.** That the root is unique, and that it is monotone, are
theorems of an ordered field, not loans.

Throughout, `F` is a complete ordered field and `a` is an element of `F`
with `0 ≤ a`.
-/

namespace Aim

universe u

/-- Existence of the principal square root in a complete ordered field.
This is the borrowed statement. -/
theorem exists_nonneg_square_root {F : Type u} [SetModel F] [CompleteOrderedField F] (a : F) (ha : 0 ≤ a) :
    ∃ r : F, 0 ≤ r ∧ r * r = a := by
  sorry

/-- The principal root of a nonnegative scalar. -/
noncomputable def sqrtNonneg {F : Type u} [SetModel F] [CompleteOrderedField F] (a : F) (ha : 0 ≤ a) : F :=
  Classical.choose (exists_nonneg_square_root a ha)

/-- The two properties of the square root: it is not negative, and its
square is `a`. -/
theorem sqrtNonneg_spec {F : Type u} [SetModel F] [CompleteOrderedField F] (a : F) (ha : 0 ≤ a) :
    0 ≤ sqrtNonneg a ha ∧ sqrtNonneg a ha * sqrtNonneg a ha = a := by
  exact Classical.choose_spec (exists_nonneg_square_root a ha)

end Aim
