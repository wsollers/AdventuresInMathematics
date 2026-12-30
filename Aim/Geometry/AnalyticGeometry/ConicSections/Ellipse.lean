/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.Circle

/-!
# Ellipses

An ellipse is the set of all points of the plane the sum of whose distances
from two fixed points, the foci, is a constant. The constant is written
`2 a` and is greater than the distance between the foci.
`ellipse f₁ f₂ a` is that set, with the Euclidean distance.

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

/-- The ellipse with foci `f₁` and `f₂`: the set of all points whose
distances from `f₁` and `f₂` have the sum `2 a`. -/
def ellipse {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (f₁ f₂ : R2 R) (a : R)
    (_dist_foci_lt : (euclideanSpace R 2).dist f₁ f₂ < 2 * a) : Set (R2 R) :=
    {p | (euclideanSpace R 2).dist p f₁ + (euclideanSpace R 2).dist p f₂ = 2 * a}

theorem mem_ellipse_iff {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (f₁ f₂ : R2 R) (a : R)
    (dist_foci_lt : (euclideanSpace R 2).dist f₁ f₂ < 2 * a) (p : R2 R) :
    p ∈ ellipse f₁ f₂ a dist_foci_lt ↔
        (euclideanSpace R 2).dist p f₁ + (euclideanSpace R 2).dist p f₂ = 2 * a := by
    sorry

-- ## The standard equation

/-- Standard equation `x² / a² + y² / b² = 1`: center at the origin, axes
along the coordinate axes. -/
def standardEllipse {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (_a_ne_zero : a ≠ 0) (_b_ne_zero : b ≠ 0) : Set (Vector F 2) :=
    {p | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1}

theorem mem_standardEllipse_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) (p : Vector F 2) :
    p ∈ standardEllipse a b a_ne_zero b_ne_zero ↔
        (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1 := by
    sorry

-- ## The definition and the equation agree

/-- With the foci `(-c, 0)` and `(c, 0)` and `a² = b² + c²`, the ellipse is
`x² / a² + y² / b² = 1`. -/
theorem ellipse_eq_standardEllipse {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b c : R) (a_pos : 0 < a) (b_pos : 0 < b)
    (a_sq_eq : a ^ 2 = b ^ 2 + c ^ 2)
    (dist_foci_lt : (euclideanSpace R 2).dist (R2.mk (-c) 0) (R2.mk c 0) < 2 * a) :
    ellipse (R2.mk (-c) 0) (R2.mk c 0) a dist_foci_lt =
        standardEllipse a b (ne_of_gt a_pos) (ne_of_gt b_pos) := by
    sorry

/-- With the foci `(0, -c)` and `(0, c)` and `a² = b² + c²`, the ellipse is
`x² / b² + y² / a² = 1`. -/
theorem ellipse_eq_standardEllipse_swapped {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b c : R) (a_pos : 0 < a) (b_pos : 0 < b)
    (a_sq_eq : a ^ 2 = b ^ 2 + c ^ 2)
    (dist_foci_lt : (euclideanSpace R 2).dist (R2.mk 0 (-c)) (R2.mk 0 c) < 2 * a) :
    ellipse (R2.mk 0 (-c)) (R2.mk 0 c) a dist_foci_lt =
        standardEllipse b a (ne_of_gt b_pos) (ne_of_gt a_pos) := by
    sorry

-- ## The coordinates swapped

/-- Swapping the coordinates exchanges the two axes. -/
theorem swapCoordinates_standardEllipse {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    swapCoordinates (standardEllipse a b a_ne_zero b_ne_zero) =
        standardEllipse b a b_ne_zero a_ne_zero := by
    sorry

-- ## As a second-degree equation

/-- Cleared of fractions, the equation is `b² x² + a² y² - a² b² = 0`. -/
theorem standardEllipse_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    standardEllipse a b a_ne_zero b_ne_zero =
        generalConic (b ^ 2) 0 (a ^ 2) 0 0 (-(a ^ 2 * b ^ 2)) := by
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
    standardEllipse r r r_ne_zero r_ne_zero = standardCircle 0 0 r := by
    sorry

/-- An ellipse whose two foci are the point `c` is the circle about `c`. -/
theorem ellipse_self {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (c : R2 R) (r : R) (r_pos : 0 < r)
    (dist_foci_lt : (euclideanSpace R 2).dist c c < 2 * r) :
    ellipse c c r dist_foci_lt = circle c r r_pos := by
    sorry

end Aim
