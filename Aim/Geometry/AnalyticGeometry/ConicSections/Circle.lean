/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.ConicGraphs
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
complete ordered field `R`. The graph uses the equation alone. Splitting it
into two functions on the full horizontal interval requires nonnegative
square roots in a totally ordered ring.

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

-- ## The equation and its graph

/-- The common equation for an ordered pair and a point of the plane. -/
def circleEquation {F : Type u} [One F] [Add F] [Mul F] [Sub F] (h k r x y : F) : Prop :=
    (x - h) ^ 2 + (y - k) ^ 2 = r ^ 2

/-- The full circle, including both ordinates over an interior abscissa. -/
def circleGraph {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] (h k r : F) : Graph F F :=
    Graph.ofPredicate fun q => circleEquation h k r q.1 q.2

theorem mem_circleGraph_iff {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] (h k r x y : F) :
    (x, y) ∈ circleGraph h k r ↔ (x - h) ^ 2 + (y - k) ^ 2 = r ^ 2 := by
    sorry

/-- The unit circle is the circle of radius one centered at the origin.
Its points are ordered pairs, including both halves of the circle. -/
def unitCircle (F : Type u) [Zero F] [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] : Graph F F :=
    circleGraph 0 0 1

theorem mem_unitCircle_iff {F : Type u} [CommRing F] [SetModel (F × F)] (x y : F) :
    (x, y) ∈ unitCircle F ↔ x ^ 2 + y ^ 2 = 1 := by
    sorry

/-- A circle graph has a center and a positive radius. -/
def Graph.IsCircle {F : Type u} [Zero F] [One F] [Add F] [Mul F] [Sub F] [LT F]
    [SetModel (F × F)] (G : Graph F F) : Prop :=
    ∃ h k r : F, 0 < r ∧ G = circleGraph h k r

/-- Standard equation `(x - h)² + (y - k)² = r²`: center `(h, k)`, radius `r`. -/
def standardCircle {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (Vector F 2)] (h k r : F) : Set (Vector F 2) :=
    {p | circleEquation h k r (p 0) (p 1)}

/-- General form `x² + y² + d x + e y + f = 0`. -/
def generalCircle {F : Type u} [Zero F] [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (d e f : F) : Set (Vector F 2) :=
    {p | (p 0) ^ 2 + (p 1) ^ 2 + d * p 0 + e * p 1 + f = 0}

theorem mem_standardCircle_iff {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (Vector F 2)] (h k r : F) (p : Vector F 2) :
    p ∈ standardCircle h k r ↔ (p 0 - h) ^ 2 + (p 1 - k) ^ 2 = r ^ 2 := by
    sorry

theorem mem_generalCircle_iff {F : Type u} [Zero F] [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (d e f : F) (p : Vector F 2) :
    p ∈ generalCircle d e f ↔ (p 0) ^ 2 + (p 1) ^ 2 + d * p 0 + e * p 1 + f = 0 := by
    sorry

-- ## The definition and the equations agree

theorem planeGraph_circleGraph {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] [SetModel (Vector F 2)] (h k r : F) :
    planeGraph (circleGraph h k r) = standardCircle h k r := by
    sorry

theorem circle_eq_planeGraph {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] (c : R2 R) (r : R) (r_nonneg : 0 ≤ r) :
    circle c r = planeGraph (circleGraph (c 0) (c 1) r) := by
    sorry

theorem Graph.isCircle_iff_planeGraph {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] (G : Graph R R) :
    G.IsCircle ↔ Aim.IsCircle (planeGraph G) := by
    sorry

/-- For `0 ≤ r` the points at distance `r` from `c` are the points that satisfy the
standard equation. -/
theorem circle_eq_standardCircle {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (c : R2 R) (r : R) (r_nonneg : 0 ≤ r) :
    circle c r = standardCircle (c 0) (c 1) r := by
    sorry

/-- The standard equation with a positive radius is the equation of a circle. -/
theorem isCircle_standardCircle {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] (h k r : R) (r_pos : 0 < r) :
    IsCircle (standardCircle h k r) := by
    sorry

/-- Multiplying out the standard equation gives the general form. -/
theorem standardCircle_eq_generalCircle {F : Type u} [CommRing F]
    [SetModel (Vector F 2)] (h k r : F) :
    standardCircle h k r = generalCircle (-(2 * h)) (-(2 * k)) (h ^ 2 + k ^ 2 - r ^ 2) := by
    sorry

/-- A circle is a second-degree equation with `a = c = 1` and `b = 0`. -/
theorem generalCircle_eq_generalConic {F : Type u} [Zero F] [One F] [Add F] [Mul F]
    [IsOneMul F] [IsZeroMul F] [IsAddZero F]
    [SetModel (Vector F 2)] (d e f : F) :
    generalCircle d e f = generalConic 1 0 1 d e f := by
    sorry

/-- The equation of a circle is of the type of an ellipse. -/
theorem isEllipticType_circle {F : Type u} [CommRing F] [PartialOrder F] [IsStrictOrderedRing F] :
    IsEllipticType (1 : F) 0 1 := by
    sorry

theorem circleGraph_eq_generalConicGraph {F : Type u} [CommRing F]
    [SetModel (F × F)] (h k r : F) :
    circleGraph h k r =
        generalConicGraph 1 0 1 (-(2 * h)) (-(2 * k)) (h ^ 2 + k ^ 2 - r ^ 2) := by
    sorry

-- ## The coordinates swapped

theorem inverse_circleGraph {F : Type u} [One F] [Add F] [Mul F] [Sub F] [IsAddComm F]
    [SetModel (F × F)] (h k r : F) :
    (circleGraph h k r).inverse = circleGraph k h r := by
    sorry

/-- Swapping the coordinates swaps the coordinates of the center. -/
theorem swapCoordinates_standardCircle {F : Type u} [One F] [Add F] [Mul F] [Sub F] [IsAddComm F]
    [SetModel (Vector F 2)] (h k r : F) :
    swapCoordinates (standardCircle h k r) = standardCircle k h r := by
    sorry

-- ## Projections and the vertical line test

theorem circleGraph_zero {F : Type u} [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel (F × F)] (h k : F) :
    circleGraph h k 0 = {(h, k)} := by
    sorry

/-- At the center's first coordinate the two outputs are `k + r` and `k - r`. -/
theorem not_singleValued_circleGraph {F : Type u} [CommRing F] [PartialOrder F]
    [IsOrderedAddMonoid F] [SetModel (F × F)] (h k r : F) (r_pos : 0 < r) :
    ¬ (circleGraph h k r).SingleValued := by
    sorry

theorem domain_circleGraph {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    (circleGraph h k r).domain = Set.Icc (h - r) (h + r) := by
    sorry

theorem range_circleGraph {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    (circleGraph h k r).range = Set.Icc (k - r) (k + r) := by
    sorry

-- ## The two semicircles as functions

theorem circle_radicand_nonneg {F : Type u} [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel F] (h r x : F) (x_mem : x ∈ Set.Icc (h - r) (h + r)) :
    0 ≤ r ^ 2 - (x - h) ^ 2 := by
    sorry

/-- Uniqueness on this half does not require existence of square roots. -/
theorem singleValued_upperSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel (F × F)] (h k r : F) :
    ((circleGraph h k r).onOrAbove k).SingleValued := by
    sorry

theorem singleValued_lowerSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel (F × F)] (h k r : F) :
    ((circleGraph h k r).onOrBelow k).SingleValued := by
    sorry

theorem isFunctionGraph_upperSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    ((circleGraph h k r).onOrAbove k).IsFunctionGraph
        (Set.Icc (h - r) (h + r)) (Set.Icc k (k + r)) := by
    sorry

/-- The upper semicircle, including both endpoints of the horizontal diameter. -/
noncomputable def upperSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    Function (Set.Icc (h - r) (h + r)) (Set.Icc k (k + r)) :=
    Function.ofGraph ((circleGraph h k r).onOrAbove k)
        (isFunctionGraph_upperSemicircle h k r r_nonneg)

theorem upperSemicircle_apply {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r)
    (x : {x : F // x ∈ Set.Icc (h - r) (h + r)}) :
    ((upperSemicircle h k r r_nonneg).toFun x).val =
        k + sqrtNonneg (r ^ 2 - (x.val - h) ^ 2) (circle_radicand_nonneg h r x.val x.property) := by
    sorry

theorem range_upperSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    (upperSemicircle h k r r_nonneg).range = Set.Icc k (k + r) := by
    sorry

theorem isFunctionGraph_lowerSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    ((circleGraph h k r).onOrBelow k).IsFunctionGraph
        (Set.Icc (h - r) (h + r)) (Set.Icc (k - r) k) := by
    sorry

/-- The lower semicircle, including both endpoints of the horizontal diameter. -/
noncomputable def lowerSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    Function (Set.Icc (h - r) (h + r)) (Set.Icc (k - r) k) :=
    Function.ofGraph ((circleGraph h k r).onOrBelow k)
        (isFunctionGraph_lowerSemicircle h k r r_nonneg)

theorem lowerSemicircle_apply {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r)
    (x : {x : F // x ∈ Set.Icc (h - r) (h + r)}) :
    ((lowerSemicircle h k r r_nonneg).toFun x).val =
        k - sqrtNonneg (r ^ 2 - (x.val - h) ^ 2) (circle_radicand_nonneg h r x.val x.property) := by
    sorry

theorem range_lowerSemicircle {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    (lowerSemicircle h k r r_nonneg).range = Set.Icc (k - r) k := by
    sorry

/-- The two function graphs together give the entire circle. -/
theorem circleGraph_eq_union {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)]
    (h k r : F) (r_nonneg : 0 ≤ r) :
    circleGraph h k r =
        (upperSemicircle h k r r_nonneg).graph ∪ (lowerSemicircle h k r r_nonneg).graph := by
    sorry

end Aim
