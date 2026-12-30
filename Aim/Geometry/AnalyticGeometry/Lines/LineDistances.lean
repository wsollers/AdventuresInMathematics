/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.Lines.LineGraphs
import Aim.Analysis.Euclidean.Euclidean
import Aim.MetricSpaces.Spaces.MetricSubsets
import Aim.Algebra.Numerals
import Aim.Borrowed.Power

/-!
# Euclidean distance between lines and the perpendicular bisector

The distance between two sets is the infimum of the distances between their
points. For two straight lines in the plane this infimum is attained.
The Euclidean metric is chosen locally so other metrics on the plane remain
available.
-/

namespace Aim

universe u

open scoped R2

-- ## Graphs in the Euclidean plane

/-- The squared distance between graph points is the sum of the squares
of the horizontal and vertical changes. -/
theorem Function.dist_graphPoint_sq {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] [SetModel (Set (R2 R))]
    {A B : Set R} (f : Function A B) (a b : {x : R // x ∈ A}) :
    dist (f.graphPoint a) (f.graphPoint b) ^ 2 =
        (b.val - a.val) ^ 2 + ((f.toFun b).val - (f.toFun a).val) ^ 2 := by
  sorry

/-- A straight line is closed in the Euclidean topology. -/
theorem Graph.isClosed_planeGraph_of_isLine {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] [SetModel (Set (R2 R))]
    (G : Graph R R) (G_isLine : G.IsLine) : TopologicalSpace.IsClosed (planeGraph G) := by
  sorry

variable {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]

section
variable [SetModel (Set (R2 R))]

-- ## Minimum distance between two lines

/-- The Euclidean distance between the lines `L` and `M`. -/
noncomputable def lineDistance (L M : Set (R2 R)) (hL : IsStraightLine L)
    (hM : IsStraightLine M) : R :=
  MetricSpace.setDistance L M hL.nonempty hM.nonempty

/-- Some pair of points realizes the distance, and no pair is closer. -/
theorem lineDistance_isMinimum (L M : Set (R2 R)) (hL : IsStraightLine L)
    (hM : IsStraightLine M) :
    IsMinimum (MetricSpace.pairDistances L M) (lineDistance L M hL hM) := by
  sorry

/-- Intersecting and coincident lines have distance zero. -/
theorem lineDistance_eq_zero_iff (L M : Set (R2 R)) (hL : IsStraightLine L)
    (hM : IsStraightLine M) :
    lineDistance L M hL hM = 0 ↔ L.Overlaps M := by
  sorry

/-- With the same normal `(a, b)`, the distance is `|c - f| / √(a² + b²)`. -/
theorem lineDistance_generalLine (a b c f : R) (hab : a ≠ 0 ∨ b ≠ 0) :
    lineDistance (generalLine a b c) (generalLine a b f)
      (isStraightLine_generalLine a b c hab) (isStraightLine_generalLine a b f hab) =
      abs (c - f) / Vector.euclideanNorm (R2.mk a b) := by
  sorry

theorem lineDistance_verticalLine (a b : R) :
    lineDistance (verticalLine a) (verticalLine b)
      (isStraightLine_verticalLine a) (isStraightLine_verticalLine b) = abs (a - b) := by
  sorry

-- ## Distance from a point to a line

/-- The Euclidean distance from the point `p` to the line `L`: the least
distance from `p` to a point of `L`. -/
noncomputable def pointLineDistance (p : R2 R) (L : Set (R2 R)) (hL : IsStraightLine L) : R :=
  MetricSpace.pointDistance p L hL.nonempty

/-- The distance is zero exactly for the points of the line. -/
theorem pointLineDistance_eq_zero_iff (p : R2 R) (L : Set (R2 R)) (hL : IsStraightLine L) :
    pointLineDistance p L hL = 0 ↔ p ∈ L := by
  sorry

/-- The distance from `(x, y)` to `a x + b y + c = 0` is
`|a x + b y + c| / √(a² + b²)`. -/
theorem pointLineDistance_generalLine (p : R2 R) (a b c : R) (hab : a ≠ 0 ∨ b ≠ 0) :
    pointLineDistance p (generalLine a b c) (isStraightLine_generalLine a b c hab) =
      abs (a * p 0 + b * p 1 + c) / Vector.euclideanNorm (R2.mk a b) := by
  sorry

theorem pointLineDistance_verticalLine (p : R2 R) (c : R) :
    pointLineDistance p (verticalLine c) (isStraightLine_verticalLine c) = abs (p 0 - c) := by
  sorry

theorem pointLineDistance_horizontalLine (p : R2 R) (c : R) :
    pointLineDistance p (horizontalLine c) (isStraightLine_horizontalLine c) = abs (p 1 - c) := by
  sorry

end

-- ## The line of points equidistant from two points

/-- The point halfway from `p` to `q`. -/
def midpoint (p q : R2 R) : R2 R :=
  R2.mk ((p 0 + q 0) / 2) ((p 1 + q 1) / 2)

/-- The perpendicular bisector of the segment from `p` to `q` consists of
the points equally far from its two endpoints. It is a line when `p ≠ q`. -/
def perpendicularBisector (p q : R2 R) : Set (R2 R) :=
  {r | (euclideanSpace R 2).dist r p = (euclideanSpace R 2).dist r q}

theorem mem_perpendicularBisector_iff (p q r : R2 R) :
    r ∈ perpendicularBisector p q ↔
      (euclideanSpace R 2).dist r p = (euclideanSpace R 2).dist r q := by
  sorry

/-- The segment gives a normal vector to the bisector at its midpoint. -/
theorem mem_perpendicularBisector_iff_dot_eq_zero (p q r : R2 R) :
    r ∈ perpendicularBisector p q ↔ Vector.dot (r - midpoint p q) (q - p) = 0 := by
  sorry

theorem midpoint_mem_perpendicularBisector (p q : R2 R) :
    midpoint p q ∈ perpendicularBisector p q := by
  sorry

theorem isStraightLine_perpendicularBisector (p q : R2 R) (hpq : p ≠ q) :
    IsStraightLine (perpendicularBisector p q) := by
  sorry

theorem arePerpendicularLines_perpendicularBisector_twoPointLine (p q : R2 R) (hpq : p ≠ q) :
    ArePerpendicularLines (perpendicularBisector p q) (twoPointLine p q) := by
  sorry

end Aim
