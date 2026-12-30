/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Ring
import Aim.Borrowed.Power

/-!
# The general second-degree equation in two variables

The general second-degree equation in `x` and `y` is

`a x² + b x y + c y² + d x + e y + f = 0`.

`secondDegree a b c d e f x y` is its left side. The equation has degree two
when `a`, `b` and `c` are not all zero. The set of points of the plane that
satisfy it is `generalConic`, in
`Aim/Geometry/AnalyticGeometry/ConicSections/ConicSections.lean`, with the
discriminant `b² - 4ac`.

The square is written `x ^ 2`, with the borrowed power of
`Aim/Borrowed/Power.lean`.

Throughout, `R` carries the indicated operations, `a`, `b`, `c`, `d`, `e` and `f` are
the coefficients, and `x` and `y` are the two variables, all elements of `R`.
-/

namespace Aim

universe u

/-- The second-degree expression `a x² + b x y + c y² + d x + e y + f`. -/
def secondDegree {R : Type u} [One R] [Add R] [Mul R] (a b c d e f x y : R) : R :=
    a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f

/-- The expression has degree two: `a`, `b` and `c` are not all zero. -/
def IsSecondDegree {R : Type u} [Zero R] (a b c : R) : Prop :=
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0

/-- Exchanging `x` and `y` exchanges `a` with `c` and `d` with `e`. -/
theorem secondDegree_swap {R : Type u} [One R] [Add R] [Mul R]
    [IsAddAssoc R] [IsAddComm R] [IsMulAssoc R] [IsMulComm R]
    (a b c d e f x y : R) :
    secondDegree a b c d e f y x = secondDegree c b a e d f x y := by
    sorry

/-- With `a = b = c = 0` the expression is the first-degree expression
`d x + e y + f`. -/
theorem secondDegree_zero_zero_zero {R : Type u} [Zero R] [One R] [Add R] [Mul R]
    [IsZeroAdd R] [IsZeroMul R] (d e f x y : R) :
    secondDegree 0 0 0 d e f x y = d * x + e * y + f := by
    sorry

end Aim
