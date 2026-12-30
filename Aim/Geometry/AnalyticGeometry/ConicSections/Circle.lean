/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.ConicSections
import Aim.Analysis.Euclidean.Euclidean

/-!
# Circles

A circle is the set of all points of the plane at a fixed distance, the
radius, from a fixed point, the center. The radius is positive. `circle c r`
is the set of points at distance `r` from `c`, with the Euclidean distance,
and `IsCircle S` says that `S` is such a set for some center and some
positive radius.

Its standard equation is `(x - h)² + (y - k)² = r²`, for the center `(h, k)`
and the radius `r`: `standardCircle h k r`. Multiplied out it is the general
form `x² + y² + d x + e y + f = 0`: `generalCircle d e f`.

Swapping the coordinates of a circle gives the circle with the coordinates
of its center swapped.

The definition by distance needs the square root, so it is stated over a
complete ordered field `R`. The equations need only a field `F`.

Throughout, `c` is the center, `r` is the radius, `h` and `k` are the
coordinates of the center, and `p` is a point of the plane.
-/

namespace Aim

universe u

-- ## The definition by distance

/-- The set of all points at distance `r` from `c`. It is the circle with
center `c` and radius `r` when `0 < r`. -/
def circle {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (c : R2 R) (r : R) : Set (R2 R) :=
    {p | (euclideanSpace R 2).dist p c = r}

/-- A set of points is a circle if it is the set of points at a positive
distance `r` from some point `c`. -/
def IsCircle {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (S : Set (R2 R)) : Prop :=
    ∃ (c : R2 R) (r : R), 0 < r ∧ S = circle c r

theorem mem_circle_iff {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (c : R2 R) (r : R) (p : R2 R) :
    p ∈ circle c r ↔ (euclideanSpace R 2).dist p c = r := by
    sorry

-- ## The equations

/-- Standard equation `(x - h)² + (y - k)² = r²`: center `(h, k)`, radius `r`. -/
def standardCircle {F : Type u} [Field F] [SetModel (Vector F 2)]
    (h k r : F) : Set (Vector F 2) :=
    {p | (p 0 - h) ^ 2 + (p 1 - k) ^ 2 = r ^ 2}

/-- General form `x² + y² + d x + e y + f = 0`. -/
def generalCircle {F : Type u} [Field F] [SetModel (Vector F 2)]
    (d e f : F) : Set (Vector F 2) :=
    {p | (p 0) ^ 2 + (p 1) ^ 2 + d * p 0 + e * p 1 + f = 0}

theorem mem_standardCircle_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (h k r : F) (p : Vector F 2) :
    p ∈ standardCircle h k r ↔ (p 0 - h) ^ 2 + (p 1 - k) ^ 2 = r ^ 2 := by
    sorry

theorem mem_generalCircle_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (d e f : F) (p : Vector F 2) :
    p ∈ generalCircle d e f ↔ (p 0) ^ 2 + (p 1) ^ 2 + d * p 0 + e * p 1 + f = 0 := by
    sorry

-- ## The definition and the equations agree

/-- The points at distance `r` from `c` are the points that satisfy the
standard equation. -/
theorem circle_eq_standardCircle {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (c : R2 R) (r : R) (r_pos : 0 < r) :
    circle c r = standardCircle (c 0) (c 1) r := by
    sorry

/-- The standard equation with a positive radius is the equation of a circle. -/
theorem isCircle_standardCircle {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (h k r : R) (r_pos : 0 < r) :
    IsCircle (standardCircle h k r) := by
    sorry

/-- Multiplying out the standard equation gives the general form. -/
theorem standardCircle_eq_generalCircle {F : Type u} [Field F] [SetModel (Vector F 2)]
    (h k r : F) :
    standardCircle h k r = generalCircle (-(2 * h)) (-(2 * k)) (h ^ 2 + k ^ 2 - r ^ 2) := by
    sorry

/-- A circle is a second-degree equation with `a = c = 1` and `b = 0`. -/
theorem generalCircle_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (d e f : F) :
    generalCircle d e f = generalConic 1 0 1 d e f := by
    sorry

/-- The equation of a circle is of the type of an ellipse. -/
theorem isEllipticType_circle {F : Type u} [OrderedField F] :
    IsEllipticType (1 : F) 0 1 := by
    sorry

-- ## The coordinates swapped

/-- Swapping the coordinates swaps the coordinates of the center. -/
theorem swapCoordinates_standardCircle {F : Type u} [Field F] [SetModel (Vector F 2)]
    (h k r : F) :
    swapCoordinates (standardCircle h k r) = standardCircle k h r := by
    sorry

end Aim
