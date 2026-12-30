/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.ConicSections
import Aim.Analysis.Euclidean.Euclidean

/-!
# Hyperbolas

A hyperbola is the set of all points of the plane the difference of whose
distances from two fixed points, the foci, is a constant. The difference is
taken in absolute value. The constant is written `2 a`; it is positive and
less than the distance between the foci. `hyperbola f₁ f₂ a` is that set,
with the Euclidean distance.

Its standard equation has the center at the origin. With the foci `(-c, 0)`
and `(c, 0)` and `c² = a² + b²` it is `x² / a² - y² / b² = 1`:
`horizontalHyperbola a b`, which meets the `x`-axis. With the coordinates
swapped the foci are `(0, -c)` and `(0, c)` and the equation is
`y² / a² - x² / b² = 1`: `verticalHyperbola a b`, which meets the `y`-axis.

The definition by distance needs the square root, so it is stated over a
complete ordered field `R`. The equations need only a field `F`.

Throughout, `f₁` and `f₂` are the foci, `a` is the distance from the center
to a vertex, `c` is the distance from the center to a focus, `b` is given by
`c² = a² + b²`, and `p` is a point of the plane.
-/

namespace Aim

universe u

-- ## The definition by distance

/-- The hyperbola with foci `f₁` and `f₂`: the set of all points whose
distances from `f₁` and `f₂` differ by `2 a`. -/
def hyperbola {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (f₁ f₂ : R2 R) (a : R) (_a_pos : 0 < a)
    (_lt_dist_foci : 2 * a < (euclideanSpace R 2).dist f₁ f₂) : Set (R2 R) :=
    {p | abs ((euclideanSpace R 2).dist p f₁ - (euclideanSpace R 2).dist p f₂) = 2 * a}

theorem mem_hyperbola_iff {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    (f₁ f₂ : R2 R) (a : R) (a_pos : 0 < a)
    (lt_dist_foci : 2 * a < (euclideanSpace R 2).dist f₁ f₂) (p : R2 R) :
    p ∈ hyperbola f₁ f₂ a a_pos lt_dist_foci ↔
        abs ((euclideanSpace R 2).dist p f₁ - (euclideanSpace R 2).dist p f₂) = 2 * a := by
    sorry

-- ## The standard equations

/-- Standard equation `x² / a² - y² / b² = 1`: center at the origin, vertices
`(-a, 0)` and `(a, 0)`. -/
def horizontalHyperbola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (_a_ne_zero : a ≠ 0) (_b_ne_zero : b ≠ 0) : Set (Vector F 2) :=
    {p | (p 0) ^ 2 / a ^ 2 - (p 1) ^ 2 / b ^ 2 = 1}

/-- Standard equation `y² / a² - x² / b² = 1`: center at the origin, vertices
`(0, -a)` and `(0, a)`. -/
def verticalHyperbola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (_a_ne_zero : a ≠ 0) (_b_ne_zero : b ≠ 0) : Set (Vector F 2) :=
    {p | (p 1) ^ 2 / a ^ 2 - (p 0) ^ 2 / b ^ 2 = 1}

theorem mem_horizontalHyperbola_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) (p : Vector F 2) :
    p ∈ horizontalHyperbola a b a_ne_zero b_ne_zero ↔
        (p 0) ^ 2 / a ^ 2 - (p 1) ^ 2 / b ^ 2 = 1 := by
    sorry

theorem mem_verticalHyperbola_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) (p : Vector F 2) :
    p ∈ verticalHyperbola a b a_ne_zero b_ne_zero ↔
        (p 1) ^ 2 / a ^ 2 - (p 0) ^ 2 / b ^ 2 = 1 := by
    sorry

-- ## The definition and the equations agree

/-- With the foci `(-c, 0)` and `(c, 0)` and `c² = a² + b²`, the hyperbola
is `x² / a² - y² / b² = 1`. -/
theorem hyperbola_eq_horizontalHyperbola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b c : R) (a_pos : 0 < a) (b_pos : 0 < b)
    (c_sq_eq : c ^ 2 = a ^ 2 + b ^ 2)
    (lt_dist_foci : 2 * a < (euclideanSpace R 2).dist (R2.mk (-c) 0) (R2.mk c 0)) :
    hyperbola (R2.mk (-c) 0) (R2.mk c 0) a a_pos lt_dist_foci =
        horizontalHyperbola a b (ne_of_gt a_pos) (ne_of_gt b_pos) := by
    sorry

/-- With the foci `(0, -c)` and `(0, c)` and `c² = a² + b²`, the hyperbola
is `y² / a² - x² / b² = 1`. -/
theorem hyperbola_eq_verticalHyperbola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (a b c : R) (a_pos : 0 < a) (b_pos : 0 < b)
    (c_sq_eq : c ^ 2 = a ^ 2 + b ^ 2)
    (lt_dist_foci : 2 * a < (euclideanSpace R 2).dist (R2.mk 0 (-c)) (R2.mk 0 c)) :
    hyperbola (R2.mk 0 (-c)) (R2.mk 0 c) a a_pos lt_dist_foci =
        verticalHyperbola a b (ne_of_gt a_pos) (ne_of_gt b_pos) := by
    sorry

-- ## The coordinates swapped

/-- Swapping the coordinates of `x² / a² - y² / b² = 1` gives
`y² / a² - x² / b² = 1`. -/
theorem swapCoordinates_horizontalHyperbola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    swapCoordinates (horizontalHyperbola a b a_ne_zero b_ne_zero) =
        verticalHyperbola a b a_ne_zero b_ne_zero := by
    sorry

theorem swapCoordinates_verticalHyperbola {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    swapCoordinates (verticalHyperbola a b a_ne_zero b_ne_zero) =
        horizontalHyperbola a b a_ne_zero b_ne_zero := by
    sorry

-- ## As second-degree equations

/-- Cleared of fractions, the equation is `b² x² - a² y² - a² b² = 0`. -/
theorem horizontalHyperbola_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    horizontalHyperbola a b a_ne_zero b_ne_zero =
        generalConic (b ^ 2) 0 (-(a ^ 2)) 0 0 (-(a ^ 2 * b ^ 2)) := by
    sorry

/-- Cleared of fractions, the equation is `-a² x² + b² y² - a² b² = 0`. -/
theorem verticalHyperbola_eq_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    verticalHyperbola a b a_ne_zero b_ne_zero =
        generalConic (-(b ^ 2)) 0 (a ^ 2) 0 0 (-(a ^ 2 * b ^ 2)) := by
    sorry

/-- The equation of a hyperbola has a positive discriminant. -/
theorem isHyperbolicType_horizontalHyperbola {F : Type u} [OrderedField F]
    (a b : F) (a_ne_zero : a ≠ 0) (b_ne_zero : b ≠ 0) :
    IsHyperbolicType (b ^ 2) 0 (-(a ^ 2)) := by
    sorry

end Aim
