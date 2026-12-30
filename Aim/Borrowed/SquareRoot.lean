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

**What is built on it.** `HasNonnegSquareRoots` isolates the existence
property. The borrowed statement supplies it for a complete ordered field.
`sqrtNonneg a ha` selects a root and `sqrtNonneg_spec` gives its two properties.

**What repays it.** A proof of `exists_nonneg_square_root` from
completeness: the least upper bound of `{x | 0 ≤ x ∧ x * x ≤ a}`, or the
intermediate value theorem applied to `x * x`. No new assumption is needed,
only the proof.

**Not here.** That the root is unique, and that it is monotone, are
theorems of an ordered field, not loans.

Only the borrowed statement and its instance require completeness.
-/

namespace Aim

universe u

/-- Existence of the principal square root in a complete ordered field.
This is the borrowed statement. -/
theorem exists_nonneg_square_root {F : Type u} [SetModel F] [CompleteOrderedField F] (a : F) (ha : 0 ≤ a) :
    ∃ r : F, 0 ≤ r ∧ r * r = a := by
  sorry

/-- Every nonnegative element has a nonnegative square root. -/
class HasNonnegSquareRoots (F : Type u) [Zero F] [Mul F] [LE F] : Prop where
  exists_root : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : HasNonnegSquareRoots F :=
  ⟨exists_nonneg_square_root⟩

/-- A nonnegative square root of a nonnegative scalar. -/
noncomputable def sqrtNonneg {F : Type u} [Zero F] [Mul F] [LE F]
    [HasNonnegSquareRoots F] (a : F) (ha : 0 ≤ a) : F :=
  Classical.choose (HasNonnegSquareRoots.exists_root a ha)

/-- The two properties of the square root: it is not negative, and its
square is `a`. -/
theorem sqrtNonneg_spec {F : Type u} [Zero F] [Mul F] [LE F]
    [HasNonnegSquareRoots F] (a : F) (ha : 0 ≤ a) :
    0 ≤ sqrtNonneg a ha ∧ sqrtNonneg a ha * sqrtNonneg a ha = a := by
  exact Classical.choose_spec (HasNonnegSquareRoots.exists_root a ha)

end Aim
