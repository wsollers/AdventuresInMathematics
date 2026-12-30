/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.ConicSections
import Aim.Geometry.AnalyticGeometry.Lines.LineDistances

/-!
# Parabolas

A parabola is the set of all points of the plane equidistant from a fixed
point, the focus, and a fixed line, the directrix. The focus is not on the
directrix. `parabola focus L` is that set, with the Euclidean distance.

Its standard equation has the vertex at the origin. With the focus `(0, p)`
and the directrix `y = -p` it is `x² = 4 p y`: `verticalParabola p`, whose
axis is the `y`-axis. With the coordinates swapped, the focus is `(p, 0)`,
the directrix is `x = -p` and the equation is `y² = 4 p x`:
`horizontalParabola p`, whose axis is the `x`-axis.

The definition by distance needs the square root, so it is stated over a
complete ordered field `R`. The equations need only a field `F`.

Throughout, `focus` is the focus, `L` is the directrix, `p` is the distance
from the vertex to the focus, taken with its sign, and `q` is a point of the
plane.
-/

namespace Aim

universe u

-- ## The definition by distance

/-- The parabola with focus `focus` and directrix `L`: the set of all points
equidistant from `focus` and `L`. -/
def parabola {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (focus : R2 R) (L : Set (R2 R))
    (L_isStraightLine : IsStraightLine L) (_focus_not_mem_L : focus ∉ L) : Set (R2 R) :=
    {q | (euclideanSpace R 2).dist q focus = pointLineDistance q L L_isStraightLine}

theorem mem_parabola_iff {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (focus : R2 R) (L : Set (R2 R))
    (L_isStraightLine : IsStraightLine L) (focus_not_mem_L : focus ∉ L) (q : R2 R) :
    q ∈ parabola focus L L_isStraightLine focus_not_mem_L ↔
        (euclideanSpace R 2).dist q focus = pointLineDistance q L L_isStraightLine := by
    sorry

-- ## The standard equations

/-- Standard equation `x² = 4 p y`: vertex at the origin, focus `(0, p)`,
directrix `y = -p`. The axis is the `y`-axis. -/
def verticalParabola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (_p_ne_zero : p ≠ 0) : Set (Vector F 2) :=
    {q | (q 0) ^ 2 = 4 * p * q 1}

/-- Standard equation `y² = 4 p x`: vertex at the origin, focus `(p, 0)`,
directrix `x = -p`. The axis is the `x`-axis. -/
def horizontalParabola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (_p_ne_zero : p ≠ 0) : Set (Vector F 2) :=
    {q | (q 1) ^ 2 = 4 * p * q 0}

theorem mem_verticalParabola_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) (q : Vector F 2) :
    q ∈ verticalParabola p p_ne_zero ↔ (q 0) ^ 2 = 4 * p * q 1 := by
    sorry

theorem mem_horizontalParabola_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) (q : Vector F 2) :
    q ∈ horizontalParabola p p_ne_zero ↔ (q 1) ^ 2 = 4 * p * q 0 := by
    sorry

/-- The vertex, the origin, is on the parabola. -/
theorem zero_mem_verticalParabola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) :
    Vector.mk2 0 0 ∈ verticalParabola p p_ne_zero := by
    sorry

-- ## The definition and the equations agree

/-- The points equidistant from `(0, p)` and the line `y = -p` are the
points with `x² = 4 p y`. -/
theorem parabola_eq_verticalParabola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] [SetModel (Set (R2 R))] (p : R) (p_ne_zero : p ≠ 0)
    (focus_not_mem_directrix : R2.mk 0 p ∉ horizontalLine (-p)) :
    parabola (R2.mk 0 p) (horizontalLine (-p)) (isStraightLine_horizontalLine (-p))
        focus_not_mem_directrix = verticalParabola p p_ne_zero := by
    sorry

/-- The points equidistant from `(p, 0)` and the line `x = -p` are the
points with `y² = 4 p x`. -/
theorem parabola_eq_horizontalParabola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] [SetModel (Set (R2 R))] (p : R) (p_ne_zero : p ≠ 0)
    (focus_not_mem_directrix : R2.mk p 0 ∉ verticalLine (-p)) :
    parabola (R2.mk p 0) (verticalLine (-p)) (isStraightLine_verticalLine (-p))
        focus_not_mem_directrix = horizontalParabola p p_ne_zero := by
    sorry

-- ## The coordinates swapped

/-- Swapping the coordinates of `x² = 4 p y` gives `y² = 4 p x`. -/
theorem swapCoordinates_verticalParabola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) :
    swapCoordinates (verticalParabola p p_ne_zero) = horizontalParabola p p_ne_zero := by
    sorry

theorem swapCoordinates_horizontalParabola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) :
    swapCoordinates (horizontalParabola p p_ne_zero) = verticalParabola p p_ne_zero := by
    sorry

-- ## As second-degree equations

/-- `x² = 4 p y` is the second-degree equation `x² - 4 p y = 0`. -/
theorem verticalParabola_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) :
    verticalParabola p p_ne_zero = generalConic 1 0 0 0 (-(4 * p)) 0 := by
    sorry

/-- `y² = 4 p x` is the second-degree equation `y² - 4 p x = 0`. -/
theorem horizontalParabola_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (p : F) (p_ne_zero : p ≠ 0) :
    horizontalParabola p p_ne_zero = generalConic 0 0 1 (-(4 * p)) 0 0 := by
    sorry

/-- The equation of a parabola has discriminant zero. -/
theorem isParabolicType_parabola {F : Type u} [Field F] :
    IsParabolicType (1 : F) 0 0 := by
    sorry

end Aim
