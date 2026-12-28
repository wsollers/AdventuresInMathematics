/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Ring
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic

/-!
# Products of sums of two squares

Gray, *A History of Abstract Algebra*, §1.2, Lemma 1.1, p. 2.
The product question makes sense in any commutative ring. The quotient
question in Lemma 1.2 belongs to `Aim/NumberTheory/Diophantine/`.
-/

namespace Aim

universe u

/-- Gray, Lemma 1.1. The product of two sums of two squares is a sum of two squares. -/
theorem sum_two_squares_mul {R : Type u} [CommRing R] (x y u v : R) :
    ∃ a b : R, (x * x + y * y) * (u * u + v * v) = a * a + b * b := by
  sorry

end Aim
