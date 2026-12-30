/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.Circle

/-!
# Ellipses

An ellipse is the set of all points of the plane the sum of whose distances
from two fixed points, the foci, is a constant. The constant is written
`2 a` and is greater than the distance between the foci.
`ellipse f₁ f₂ a` is the set of points whose distances from `f₁` and `f₂`
have the sum `2 a`, with the Euclidean distance, and `IsEllipse S` says that
`S` is such a set with `2 a` greater than the distance between the foci.

Its standard equation has the center at the origin:
`x² / a² + y² / b² = 1`, which is `standardEllipse a b`. With the foci
`(-c, 0)` and `(c, 0)` and `a² = b² + c²`, the foci are on the `x`-axis and
`a` is the half-length of the major axis. With the coordinates swapped the
foci are `(0, -c)` and `(0, c)` and the equation is `x² / b² + y² / a² = 1`,
which is `standardEllipse b a`.

A circle is an ellipse whose two foci are the same point.

The definition by distance needs the square root, so it is stated over a
complete ordered field `R`. The equation needs only a field `F`.

Throughout, `f₁` and `f₂` are the foci, `a` and `b` are the half-lengths of
the axes, `c` is the distance from the center to a focus, and `p` is a point
of the plane.
-/

namespace Aim

universe u

-- ## The definition by distance

/-- The set of all points whose distances from `f₁` and `f₂` have the sum
`2 a`. It is the ellipse with foci `f₁` and `f₂` when `2 a` is greater than
the distance between them. -/
def ellipse {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (f₁ f₂ : R2 R) (a : R) : Set (R2 R) :=
    {p | (euclideanSpace R 2).dist p f₁ + (euclideanSpace R 2).dist p f₂ = 2 * a}

/-- A set of points is an ellipse if it is the set of points whose distances
from two points have a constant sum, greater than the distance between the
two points. -/
def IsEllipse {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (S : Set (R2 R)) : Prop :=
    ∃ (f₁ f₂ : R2 R) (a : R),
        (euclideanSpace R 2).dist f₁ f₂ < 2 * a ∧ S = ellipse f₁ f₂ a

theorem mem_ellipse_iff {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (f₁ f₂ : R2 R) (a : R) (p : R2 R) :
    p ∈ ellipse f₁ f₂ a ↔
        (euclideanSpace R 2).dist p f₁ + (euclideanSpace R 2).dist p f₂ = 2 * a := by
    sorry

-- ## The standard equation

/-- Standard equation `x² / a² + y² / b² = 1`: center at the origin, axes
along the coordinate axes. It is an ellipse when `a` and `b` are nonzero. -/
def standardEllipse {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) : Set (Vector F 2) :=
    {p | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1}

theorem mem_standardEllipse_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (p : Vector F 2) :
    p ∈ standardEllipse a b ↔
        (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1 := by
    sorry

-- ## The definition and the equation agree

/-- With the foci `(-c, 0)` and `(c, 0)` and `a² = b² + c²`, the ellipse is
`x² / a² + y² / b² = 1`. -/
theorem ellipse_eq_standardEllipse {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b c : R) (a_pos : 0 < a) (b_pos : 0 < b)
    (a_sq_eq : a ^ 2 = b ^ 2 + c ^ 2) :
    ellipse (R2.mk (-c) 0) (R2.mk c 0) a = standardEllipse a b := by
    sorry

/-- With the foci `(0, -c)` and `(0, c)` and `a² = b² + c²`, the ellipse is
`x² / b² + y² / a² = 1`. -/
theorem ellipse_eq_standardEllipse_swapped {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b c : R) (a_pos : 0 < a) (b_pos : 0 < b)
    (a_sq_eq : a ^ 2 = b ^ 2 + c ^ 2) :
    ellipse (R2.mk 0 (-c)) (R2.mk 0 c) a = standardEllipse b a := by
    sorry

/-- The standard equation with positive `a` and `b` is the equation of an
ellipse. -/
theorem isEllipse_standardEllipse {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b : R) (a_pos : 0 < a) (b_pos : 0 < b) :
    IsEllipse (standardEllipse a b) := by
    sorry

-- ## The coordinates swapped

/-- Swapping the coordinates exchanges the two axes. -/
theorem swapCoordinates_standardEllipse {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) :
    swapCoordinates (standardEllipse a b) = standardEllipse b a := by
    sorry

-- ## As a second-degree equation

/-- Cleared of fractions, the equation is `b² x² + a² y² - a² b² = 0`. -/
theorem standardEllipse_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    standardEllipse a b = generalConic (b ^ 2) 0 (a ^ 2) 0 0 (-(a ^ 2 * b ^ 2)) := by
    sorry

/-- The equation of an ellipse has a negative discriminant. -/
theorem isEllipticType_standardEllipse {F : Type u} [OrderedField F]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    IsEllipticType (b ^ 2) 0 (a ^ 2) := by
    sorry

-- ## The circle as an ellipse

/-- An ellipse with equal axes is a circle about the origin. -/
theorem standardEllipse_self {F : Type u} [Field F] [SetModel (Vector F 2)]
    (r : F) (r_ne_zero : r ≠ 0) :
    standardEllipse r r = standardCircle 0 0 r := by
    sorry

/-- An ellipse whose two foci are the point `c` is the circle about `c`. -/
theorem ellipse_self {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (c : R2 R) (r : R) :
    ellipse c c r = circle c r := by
    sorry

end Aim
