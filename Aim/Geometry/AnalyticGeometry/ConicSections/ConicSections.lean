/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.SecondDegreeEquation
import Aim.Algebra.Structures.Field
import Aim.Algebra.Numerals
import Aim.Algebra.CoordinateSpace.VectorOperations
import Aim.SetTheory.Predicates

/-!
# Conic sections: what the four curves share

A point `p` of the coordinate plane has coordinates `x = p 0` and `y = p 1`.

* `generalConic a b c d e f` is the set of points that satisfy the general
  second-degree equation `a x² + b x y + c y² + d x + e y + f = 0`. The left
  side is `secondDegree`, in `Aim/Algebra/SecondDegreeEquation.lean`.
* `conicDiscriminant a b c` is `b² - 4ac`. Its sign sorts the equations into
  three types: negative for an ellipse or a circle, zero for a parabola,
  positive for a hyperbola.
* `swapCoordinates S` exchanges the two coordinates of every point of `S`.
  It is the reflection in the line `y = x`. Each curve has a standard
  equation and the same equation with the coordinates swapped; the swap
  theorems in the four files say so.

The circle, the parabola, the ellipse and the hyperbola are in `Circle.lean`,
`Parabola.lean`, `Ellipse.lean` and `Hyperbola.lean`. Each file defines the
curve as a set of points by distances and gives its standard equation.

Throughout, `F` is a field, `a`, `b`, `c`, `d`, `e` and `f` are coefficients
in `F`, `S` is a set of points of the plane, and `p` is a point.
-/

namespace Aim

universe u

-- ## The general second-degree equation as a set of points

/-- The set of points `(x, y)` with `a x² + b x y + c y² + d x + e y + f = 0`. -/
def generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b c d e f : F) : Set (Vector F 2) :=
    {p | secondDegree a b c d e f (p 0) (p 1) = 0}

theorem mem_generalConic_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b c d e f : F) (p : Vector F 2) :
    p ∈ generalConic a b c d e f ↔ secondDegree a b c d e f (p 0) (p 1) = 0 := by
    sorry

-- ## The discriminant

/-- The discriminant `b² - 4ac` of `a x² + b x y + c y² + d x + e y + f = 0`. -/
def conicDiscriminant {F : Type u} [Field F] (a b c : F) : F :=
    b ^ 2 - 4 * a * c

/-- The type of an ellipse or a circle: the discriminant is negative. -/
def IsEllipticType {F : Type u} [OrderedField F] (a b c : F) : Prop :=
    conicDiscriminant a b c < 0

/-- The type of a parabola: the discriminant is zero. -/
def IsParabolicType {F : Type u} [Field F] (a b c : F) : Prop :=
    conicDiscriminant a b c = 0

/-- The type of a hyperbola: the discriminant is positive. -/
def IsHyperbolicType {F : Type u} [OrderedField F] (a b c : F) : Prop :=
    0 < conicDiscriminant a b c

/-- Exchanging `a` and `c` leaves the discriminant unchanged. -/
theorem conicDiscriminant_swap {F : Type u} [Field F] (a b c : F) :
    conicDiscriminant c b a = conicDiscriminant a b c := by
    sorry

/-- Every equation has exactly one of the three types. -/
theorem conicType_trichotomy {F : Type u} [OrderedField F] (a b c : F) :
    (IsEllipticType a b c ∧ ¬ IsParabolicType a b c ∧ ¬ IsHyperbolicType a b c) ∨
    (¬ IsEllipticType a b c ∧ IsParabolicType a b c ∧ ¬ IsHyperbolicType a b c) ∨
    (¬ IsEllipticType a b c ∧ ¬ IsParabolicType a b c ∧ IsHyperbolicType a b c) := by
    sorry

-- ## Swapping the coordinates

/-- Exchange the coordinates of every point of `S`: `(x, y)` is in
`swapCoordinates S` when `(y, x)` is in `S`. -/
def swapCoordinates {F : Type u} [SetModel (Vector F 2)]
    (S : Set (Vector F 2)) : Set (Vector F 2) :=
    {p | Vector.mk2 (p 1) (p 0) ∈ S}

theorem mem_swapCoordinates_iff {F : Type u} [SetModel (Vector F 2)]
    (S : Set (Vector F 2)) (p : Vector F 2) :
    p ∈ swapCoordinates S ↔ Vector.mk2 (p 1) (p 0) ∈ S := by
    sorry

theorem mk2_mem_swapCoordinates_iff {F : Type u} [SetModel (Vector F 2)]
    (S : Set (Vector F 2)) (x y : F) :
    Vector.mk2 x y ∈ swapCoordinates S ↔ Vector.mk2 y x ∈ S := by
    sorry

/-- Swapping twice gives the set back. -/
theorem swapCoordinates_swapCoordinates {F : Type u} [SetModel (Vector F 2)]
    (S : Set (Vector F 2)) :
    swapCoordinates (swapCoordinates S) = S := by
    sorry

/-- Swapping the coordinates exchanges `a` with `c` and `d` with `e`. -/
theorem swapCoordinates_generalConic {F : Type u} [Field F] [SetModel (Vector F 2)]
    (a b c d e f : F) :
    swapCoordinates (generalConic a b c d e f) = generalConic c b a e d f := by
    sorry

end Aim
