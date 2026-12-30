/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.VectorOperations
import Aim.SetTheory.Predicates
import Aim.Geometry.AnalyticGeometry.Translations

/-!
# Straight lines in the coordinate plane

A point `p` has coordinates `x = p 0` and `y = p 1`. Write `Vector.mk2 x y`
to form a point. Over a complete ordered field, the same plane is `R2 F`.

Each equation defines a set of points. Two equations describe the same
line when their sets are equal. The general form covers vertical lines too.
Euclidean distances and the perpendicular bisector are in `LineDistances.lean`.
-/

namespace Aim

universe u

variable {F : Type u} [Field F] [SetModel (Vector F 2)]

-- ## General form

/-- The set of points with `a x + b y + c = 0`. It is a line when at least
one of `a` and `b` is nonzero. -/
def generalLine (a b c : F) : Set (Vector F 2) :=
  {p | a * p 0 + b * p 1 + c = 0}

/-- A set of points is a straight line if it has an equation in general
form in which `a` and `b` are not both zero. -/
def IsStraightLine (L : Set (Vector F 2)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ L = generalLine a b c

-- ## Other forms

/-- Slope-intercept form `y = m x + b`, with slope `m` and y-intercept `b`. -/
def slopeInterceptLine {X : Type u} [Mul X] [Add X] [SetModel (Vector X 2)]
    (m b : X) : Set (Vector X 2) :=
  {p | p 1 = m * p 0 + b}

/-- Point-slope form `y - y₁ = m (x - x₁)` through `p = (x₁, y₁)`. -/
def pointSlopeLine (p : Vector F 2) (m : F) : Set (Vector F 2) :=
  {q | q 1 - p 1 = m * (q 0 - p 0)}

/-- Two-point form through `p` and `q`. It is a line when `p ≠ q`. The
equation `(y - y₁)(x₂ - x₁) = (x - x₁)(y₂ - y₁)` also works when `x₁ = x₂`. -/
def twoPointLine (p q : Vector F 2) : Set (Vector F 2) :=
  {r | (r 1 - p 1) * (q 0 - p 0) = (r 0 - p 0) * (q 1 - p 1)}

/-- Intercept form `x / a + y / b = 1` through `(a, 0)` and `(0, b)`, for
nonzero `a` and `b`. -/
def interceptLine (a b : F) : Set (Vector F 2) :=
  {p | p 0 / a + p 1 / b = 1}

/-- The vertical line `x = c`. -/
def verticalLine {X : Type u} [SetModel (Vector X 2)] (c : X) : Set (Vector X 2) :=
  {p | p 0 = c}

/-- The horizontal line `y = c`. -/
def horizontalLine (c : F) : Set (Vector F 2) :=
  {p | p 1 = c}

/-- Parametric form `(x, y) = p + t • d` through `p` with direction `d`. It
is a line when `d ≠ 0`. -/
def parametricLine (p d : Vector F 2) : Set (Vector F 2) :=
  {q | ∃ t : F, q = p + t • d}

-- ## Slope and parallelism

/-- Rise divided by run. It is the slope of the line through `p` and `q`
when their first coordinates differ. -/
def slope (p q : Vector F 2) : F :=
  (q 1 - p 1) / (q 0 - p 0)

/-- The line `L` has slope `m` if its equation is `y = m x + b` for some `b`. -/
def HasSlope {X : Type u} [Mul X] [Add X] [SetModel (Vector X 2)]
    (L : Set (Vector X 2)) (m : X) : Prop :=
  ∃ b : X, L = slopeInterceptLine m b

/-- Parallel lines in the plane have no point in common. Coincident lines
are excluded. -/
def AreParallelLines (L M : Set (Vector F 2)) : Prop :=
  IsStraightLine L ∧ IsStraightLine M ∧ L.Disjoint M

-- ## Membership

theorem mem_generalLine_iff (a b c : F) (p : Vector F 2) :
    p ∈ generalLine a b c ↔ a * p 0 + b * p 1 + c = 0 := by
  unfold generalLine
  exact Set.mem_setOf_iff

theorem mem_slopeInterceptLine_iff {X : Type u} [Mul X] [Add X] [SetModel (Vector X 2)]
    (m b : X) (p : Vector X 2) :
    p ∈ slopeInterceptLine m b ↔ p 1 = m * p 0 + b := by
  constructor
  . --
    intro hLine
    rw [slopeInterceptLine] at hLine

    sorry
  . --

    sorry

theorem mem_pointSlopeLine_iff (p : Vector F 2) (m : F) (q : Vector F 2) :
    q ∈ pointSlopeLine p m ↔ q 1 - p 1 = m * (q 0 - p 0) := by
  sorry

theorem mem_twoPointLine_iff (p q r : Vector F 2) :
    r ∈ twoPointLine p q ↔
      (r 1 - p 1) * (q 0 - p 0) = (r 0 - p 0) * (q 1 - p 1) := by
  sorry

theorem mem_interceptLine_iff (a b : F) (p : Vector F 2) :
    p ∈ interceptLine a b ↔ p 0 / a + p 1 / b = 1 := by
  sorry

theorem mem_verticalLine_iff {X : Type u} [SetModel (Vector X 2)] (c : X) (p : Vector X 2) :
    p ∈ verticalLine c ↔ p 0 = c := by
  sorry

theorem mem_horizontalLine_iff (c : F) (p : Vector F 2) :
    p ∈ horizontalLine c ↔ p 1 = c := by
  sorry

theorem mem_parametricLine_iff (p d q : Vector F 2) :
    q ∈ parametricLine p d ↔ ∃ t : F, q = p + t • d := by
  sorry

-- ## Changing the form of a line

theorem isStraightLine_generalLine (a b c : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsStraightLine (generalLine a b c) := by
  sorry

theorem isStraightLine_twoPointLine (p q : Vector F 2) (hpq : p ≠ q) :
    IsStraightLine (twoPointLine p q) := by
  sorry

theorem IsStraightLine.nonempty {L : Set (Vector F 2)} (hL : IsStraightLine L) :
    L.Nonempty := by
  sorry

theorem isStraightLine_slopeInterceptLine (m b : F) :
    IsStraightLine (slopeInterceptLine m b) := by
  sorry

theorem isStraightLine_verticalLine (c : F) : IsStraightLine (verticalLine c) := by
  sorry

theorem isStraightLine_horizontalLine (c : F) : IsStraightLine (horizontalLine c) := by
  sorry

theorem generalLine_eq_slopeInterceptLine (a b c : F) (hb : b ≠ 0) :
    generalLine a b c = slopeInterceptLine (-a / b) (-c / b) := by
  sorry

theorem generalLine_eq_verticalLine (a c : F) (ha : a ≠ 0) :
    generalLine a 0 c = verticalLine (-c / a) := by
  sorry

theorem horizontalLine_eq_slopeInterceptLine (c : F) :
    horizontalLine c = slopeInterceptLine 0 c := by
  sorry

theorem pointSlopeLine_eq_slopeInterceptLine (p : Vector F 2) (m : F) :
    pointSlopeLine p m = slopeInterceptLine m (p 1 - m * p 0) := by
  sorry

theorem interceptLine_eq_slopeInterceptLine (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    interceptLine a b = slopeInterceptLine (-b / a) b := by
  sorry

theorem twoPointLine_eq_pointSlopeLine (p q : Vector F 2) (hx : p 0 ≠ q 0) :
    twoPointLine p q = pointSlopeLine p (slope p q) := by
  sorry

theorem twoPointLine_eq_verticalLine (p q : Vector F 2) (hpq : p ≠ q) (hx : p 0 = q 0) :
    twoPointLine p q = verticalLine (p 0) := by
  sorry

theorem parametricLine_eq_pointSlopeLine (p d : Vector F 2) (hx : d 0 ≠ 0) :
    parametricLine p d = pointSlopeLine p (d 1 / d 0) := by
  sorry

theorem parametricLine_eq_verticalLine (p d : Vector F 2) (hd : d ≠ 0) (hx : d 0 = 0) :
    parametricLine p d = verticalLine (p 0) := by
  sorry

-- ## Finding and comparing slopes

theorem hasSlope_twoPointLine (p q : Vector F 2) (hx : p 0 ≠ q 0) :
    HasSlope (twoPointLine p q) (slope p q) := by
  sorry

theorem hasSlope_generalLine_iff (a b c m : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    HasSlope (generalLine a b c) m ↔ b ≠ 0 ∧ m = -a / b := by
  sorry

theorem hasSlope_horizontalLine (c : F) : HasSlope (horizontalLine c) 0 := by
  sorry

theorem not_hasSlope_verticalLine (c m : F) : ¬ HasSlope (verticalLine c) m := by
  sorry

theorem areParallelLines_slopeInterceptLine_iff (m b n c : F) :
    AreParallelLines (slopeInterceptLine m b) (slopeInterceptLine n c) ↔
      m = n ∧ b ≠ c := by
  sorry

theorem areParallelLines_verticalLine_iff (a b : F) :
    AreParallelLines (verticalLine a) (verticalLine b) ↔ a ≠ b := by
  sorry

theorem areParallelLines_generalLine_iff (a b c d e f : F)
    (hab : a ≠ 0 ∨ b ≠ 0) (hde : d ≠ 0 ∨ e ≠ 0) :
    AreParallelLines (generalLine a b c) (generalLine d e f) ↔
      a * e = b * d ∧ (a * f ≠ c * d ∨ b * f ≠ c * e) := by
  sorry

-- ## Translations of lines

section
variable [SetModel (Vector F 2 × Vector F 2)]

theorem horizontalTranslation_generalLine (a b c h : F) :
    horizontalTranslation h (generalLine a b c) = generalLine a b (c - a * h) := by
  sorry

theorem verticalTranslation_generalLine (a b c k : F) :
    verticalTranslation k (generalLine a b c) = generalLine a b (c - b * k) := by
  sorry

theorem horizontalTranslation_slopeInterceptLine (m b h : F) :
    horizontalTranslation h (slopeInterceptLine m b) = slopeInterceptLine m (b - m * h) := by
  sorry

theorem verticalTranslation_slopeInterceptLine (m b k : F) :
    verticalTranslation k (slopeInterceptLine m b) = slopeInterceptLine m (b + k) := by
  sorry

end

-- ## Perpendicular lines

variable {R : Type u} [OrderedField R] [SetModel (Vector R 2)]

/-- Perpendicular lines meet at a point and have orthogonal directions. -/
def ArePerpendicularLines (L M : Set (Vector R 2)) : Prop :=
  ∃ p d e : Vector R 2, d ≠ 0 ∧ e ≠ 0 ∧
    L = parametricLine p d ∧ M = parametricLine p e ∧ Vector.dot d e = 0

theorem arePerpendicularLines_generalLine_iff (a b c d e f : R)
    (hab : a ≠ 0 ∨ b ≠ 0) (hde : d ≠ 0 ∨ e ≠ 0) :
    ArePerpendicularLines (generalLine a b c) (generalLine d e f) ↔
      a * d + b * e = 0 := by
  sorry

theorem arePerpendicularLines_slopeInterceptLine_iff (m b n c : R) :
    ArePerpendicularLines (slopeInterceptLine m b) (slopeInterceptLine n c) ↔
      m * n = -1 := by
  sorry

theorem arePerpendicularLines_verticalLine_horizontalLine (a b : R) :
    ArePerpendicularLines (verticalLine a) (horizontalLine b) := by
  sorry

end Aim
