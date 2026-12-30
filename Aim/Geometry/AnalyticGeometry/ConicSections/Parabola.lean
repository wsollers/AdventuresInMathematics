/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.ConicGraphs
import Aim.Geometry.AnalyticGeometry.Lines.LineDistances

/-!
# Parabolas

A parabola is the set of all points of the plane equidistant from a fixed
point, the focus, and a fixed line, the directrix. The focus is not on the
directrix. `parabola focus L` is the set of points equidistant from `focus`
and `L`, with the Euclidean distance, and `IsParabola S` says that `S` is
such a set for some line and some point not on it.

Its standard equation has the vertex at the origin. With the focus `(0, p)`
and the directrix `y = -p` it is `x² = 4 p y`: `verticalParabola p`, whose
axis is the `y`-axis. With the coordinates swapped, the focus is `(p, 0)`,
the directrix is `x = -p` and the equation is `y² = 4 p x`:
`horizontalParabola p`, whose axis is the `x`-axis.

The definition by distance needs the square root, so it is stated over a
complete ordered field `R`. The standard graphs need only the operations
in the equation. The horizontal graph is the inverse of the vertical one.

Throughout, `focus` is the focus, `L` is the directrix, `p` is the distance
from the vertex to the focus, taken with its sign, and `q` is a point of the
plane.
-/

namespace Aim

universe u

-- ## The definition by distance

/-- The set of all points equidistant from the point `focus` and the line
`L`. It is the parabola with focus `focus` and directrix `L` when `focus` is
not on `L`. -/
def parabola {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (focus : R2 R) (L : Set (R2 R))
    (L_isStraightLine : IsStraightLine L) : Set (R2 R) :=
    {q | (euclideanSpace R 2).dist q focus = pointLineDistance q L L_isStraightLine}

/-- A set of points is a parabola if it is the set of points equidistant
from some line and some point not on that line. -/
def IsParabola {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (S : Set (R2 R)) : Prop :=
    ∃ (focus : R2 R) (L : Set (R2 R)) (L_isStraightLine : IsStraightLine L),
        focus ∉ L ∧ S = parabola focus L L_isStraightLine

theorem mem_parabola_iff {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (focus : R2 R) (L : Set (R2 R))
    (L_isStraightLine : IsStraightLine L) (q : R2 R) :
    q ∈ parabola focus L L_isStraightLine ↔
        (euclideanSpace R 2).dist q focus = pointLineDistance q L L_isStraightLine := by
    sorry

-- ## An arbitrary focus and directrix

/-- The focus is `(h, k)` and the directrix has equation `ax + by + c = 0`.
Squaring the distances and clearing the denominator gives this equation
without choosing a square root or dividing. -/
def focusDirectrixGraph {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] (h k a b c : F) : Graph F F :=
    Graph.ofPredicate fun q =>
        (a ^ 2 + b ^ 2) * ((q.1 - h) ^ 2 + (q.2 - k) ^ 2) = (a * q.1 + b * q.2 + c) ^ 2

theorem mem_focusDirectrixGraph_iff {F : Type u} [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] (h k a b c x y : F) :
    (x, y) ∈ focusDirectrixGraph h k a b c ↔
        (a ^ 2 + b ^ 2) * ((x - h) ^ 2 + (y - k) ^ 2) = (a * x + b * y + c) ^ 2 := by
    sorry

/-- The directrix may be tilted. Its normal has nonzero squared length
and the focus lies off the line. -/
def Graph.IsParabola {F : Type u} [Zero F] [One F] [Add F] [Mul F] [Sub F]
    [SetModel (F × F)] (G : Graph F F) : Prop :=
    ∃ h k a b c : F, a ^ 2 + b ^ 2 ≠ 0 ∧ a * h + b * k + c ≠ 0 ∧
        G = focusDirectrixGraph h k a b c

theorem parabola_eq_planeGraph_focusDirectrixGraph {R : Type u}
    [SetModel R] [CompleteOrderedField R] [SetModel (R × R)] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (h k a b c : R) (normal_ne_zero : a ≠ 0 ∨ b ≠ 0) :
    parabola (R2.mk h k) (generalLine a b c) (isStraightLine_generalLine a b c normal_ne_zero) =
        planeGraph (focusDirectrixGraph h k a b c) := by
    sorry

theorem Graph.isParabola_iff_planeGraph {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] [SetModel (Set (R2 R))] (G : Graph R R) :
    G.IsParabola ↔ Aim.IsParabola (planeGraph G) := by
    sorry

-- ## The standard graphs and their equations

/-- The vertical equation. Exchanging its arguments gives the horizontal one. -/
def parabolaEquation {F : Type u} [One F] [Add F] [Mul F] (p x y : F) : Prop :=
    x ^ 2 = 4 * p * y

def verticalParabolaGraph {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] (p : F) : Graph F F :=
    Graph.ofPredicate fun q => parabolaEquation p q.1 q.2

def horizontalParabolaGraph {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] (p : F) : Graph F F :=
    (verticalParabolaGraph p).inverse

theorem mem_verticalParabolaGraph_iff {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] (p x y : F) :
    (x, y) ∈ verticalParabolaGraph p ↔ x ^ 2 = 4 * p * y := by
    sorry

theorem mem_horizontalParabolaGraph_iff {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] (p x y : F) :
    (x, y) ∈ horizontalParabolaGraph p ↔ y ^ 2 = 4 * p * x := by
    sorry

theorem focusDirectrixGraph_eq_verticalParabolaGraph {F : Type u} [CommRing F]
    [SetModel (F × F)] (p : F) :
    focusDirectrixGraph 0 p 0 1 p = verticalParabolaGraph p := by
    sorry

theorem focusDirectrixGraph_eq_horizontalParabolaGraph {F : Type u} [CommRing F]
    [SetModel (F × F)] (p : F) :
    focusDirectrixGraph p 0 1 0 p = horizontalParabolaGraph p := by
    sorry

/-- Standard equation `x² = 4 p y`: vertex at the origin, focus `(0, p)`,
directrix `y = -p`. The axis is the `y`-axis. Over the reals this is a
parabola when `p ≠ 0`. -/
def verticalParabola {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (p : F) : Set (Vector F 2) :=
    {q | parabolaEquation p (q 0) (q 1)}

/-- Standard equation `y² = 4 p x`: vertex at the origin, focus `(p, 0)`,
directrix `x = -p`. The axis is the `x`-axis. Over the reals this is a
parabola when `p ≠ 0`. -/
def horizontalParabola {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (p : F) : Set (Vector F 2) :=
    {q | parabolaEquation p (q 1) (q 0)}

theorem mem_verticalParabola_iff {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (p : F) (q : Vector F 2) :
    q ∈ verticalParabola p ↔ (q 0) ^ 2 = 4 * p * q 1 := by
    sorry

theorem mem_horizontalParabola_iff {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (p : F) (q : Vector F 2) :
    q ∈ horizontalParabola p ↔ (q 1) ^ 2 = 4 * p * q 0 := by
    sorry

/-- The vertex, the origin, is on the parabola. -/
theorem zero_mem_verticalParabola {F : Type u} [Zero F] [One F] [Add F] [Mul F] [IsMulZero F]
    [SetModel (Vector F 2)] (p : F) :
    Vector.mk2 0 0 ∈ verticalParabola p := by
    sorry

-- ## The definition and the equations agree

theorem planeGraph_verticalParabolaGraph {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] [SetModel (Vector F 2)] (p : F) :
    planeGraph (verticalParabolaGraph p) = verticalParabola p := by
    sorry

theorem parabola_eq_planeGraph_verticalParabolaGraph {R : Type u}
    [SetModel R] [CompleteOrderedField R] [SetModel (R × R)] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (p : R) :
    parabola (R2.mk 0 p) (horizontalLine (-p)) (isStraightLine_horizontalLine (-p)) =
        planeGraph (verticalParabolaGraph p) := by
    sorry

theorem planeGraph_horizontalParabolaGraph {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] [SetModel (Vector F 2)] (p : F) :
    planeGraph (horizontalParabolaGraph p) = horizontalParabola p := by
    sorry

theorem parabola_eq_planeGraph_horizontalParabolaGraph {R : Type u}
    [SetModel R] [CompleteOrderedField R] [SetModel (R × R)] [SetModel (R2 R)]
    [SetModel (Set (R2 R))] (p : R) :
    parabola (R2.mk p 0) (verticalLine (-p)) (isStraightLine_verticalLine (-p)) =
        planeGraph (horizontalParabolaGraph p) := by
    sorry

/-- The points equidistant from `(0, p)` and the line `y = -p` are the
points with `x² = 4 p y`. -/
theorem parabola_eq_verticalParabola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] [SetModel (Set (R2 R))] (p : R) :
    parabola (R2.mk 0 p) (horizontalLine (-p)) (isStraightLine_horizontalLine (-p)) =
        verticalParabola p := by
    sorry

/-- The points equidistant from `(p, 0)` and the line `x = -p` are the
points with `y² = 4 p x`. -/
theorem parabola_eq_horizontalParabola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] [SetModel (Set (R2 R))] (p : R) :
    parabola (R2.mk p 0) (verticalLine (-p)) (isStraightLine_verticalLine (-p)) =
        horizontalParabola p := by
    sorry

/-- The standard equation with `p ≠ 0` is the equation of a parabola. -/
theorem isParabola_verticalParabola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] [SetModel (Set (R2 R))] (p : R) (p_ne_zero : p ≠ 0) :
    IsParabola (verticalParabola p) := by
    sorry

theorem isParabola_horizontalParabola {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R2 R)] [SetModel (Set (R2 R))] (p : R) (p_ne_zero : p ≠ 0) :
    IsParabola (horizontalParabola p) := by
    sorry

-- ## The coordinates swapped

theorem inverse_horizontalParabolaGraph {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (F × F)] (p : F) :
    (horizontalParabolaGraph p).inverse = verticalParabolaGraph p := by
    sorry

/-- Swapping the coordinates of `x² = 4 p y` gives `y² = 4 p x`. -/
theorem swapCoordinates_verticalParabola {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (p : F) :
    swapCoordinates (verticalParabola p) = horizontalParabola p := by
    sorry

theorem swapCoordinates_horizontalParabola {F : Type u} [One F] [Add F] [Mul F]
    [SetModel (Vector F 2)] (p : F) :
    swapCoordinates (horizontalParabola p) = verticalParabola p := by
    sorry

-- ## As second-degree equations

/-- `x² = 4 p y` is the second-degree equation `x² - 4 p y = 0`. -/
theorem verticalParabola_eq_generalConic {F : Type u}
    [AddGroup F] [One F] [Mul F] [IsOneMul F] [IsAddMul F]
    [SetModel (Vector F 2)] (p : F) :
    verticalParabola p = generalConic 1 0 0 0 (-(4 * p)) 0 := by
    sorry

/-- `y² = 4 p x` is the second-degree equation `y² - 4 p x = 0`. -/
theorem horizontalParabola_eq_generalConic {F : Type u}
    [AddGroup F] [One F] [Mul F] [IsOneMul F] [IsAddMul F]
    [SetModel (Vector F 2)] (p : F) :
    horizontalParabola p = generalConic 0 0 1 (-(4 * p)) 0 0 := by
    sorry

/-- The equation of a parabola has discriminant zero. -/
theorem isParabolicType_parabola {F : Type u} [AddGroup F] [One F] [Mul F] [IsMulZero F] :
    IsParabolicType (1 : F) 0 0 := by
    sorry

theorem verticalParabolaGraph_eq_generalConicGraph {F : Type u}
    [AddGroup F] [One F] [Mul F] [IsOneMul F] [IsAddMul F]
    [SetModel (F × F)] (p : F) :
    verticalParabolaGraph p = generalConicGraph 1 0 0 0 (-(4 * p)) 0 := by
    sorry

theorem horizontalParabolaGraph_eq_generalConicGraph {F : Type u}
    [AddGroup F] [One F] [Mul F] [IsOneMul F] [IsAddMul F]
    [SetModel (F × F)] (p : F) :
    horizontalParabolaGraph p = generalConicGraph 0 0 1 (-(4 * p)) 0 0 := by
    sorry

-- ## The vertical parabola as a function

/-- The rule `x ↦ x² / (4p)` represents the vertical graph when `4p ≠ 0`.
Over a field of characteristic two even a nonzero `p` has `4p = 0`. -/
def verticalParabolaFunction {F : Type u} [One F] [Add F] [Mul F] [Div F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    Function (Set.univ : Set F) (Set.univ : Set F) :=
    Function.ofLean fun x => x ^ 2 / (4 * p)

theorem verticalParabolaFunction_apply {F : Type u} [One F] [Add F] [Mul F] [Div F]
    [SetModel F] [SetModel (F × F)] (p : F) (x : {x : F // x ∈ Set.univ}) :
    ((verticalParabolaFunction p).toFun x).val = x.val ^ 2 / (4 * p) := by
    sorry

theorem verticalParabolaGraph_eq_graph {F : Type u} [CommGroupWithZero F] [Add F]
    [SetModel F] [SetModel (F × F)] (p : F) (four_mul_p_ne_zero : 4 * p ≠ 0) :
    verticalParabolaGraph p = (verticalParabolaFunction p).graph := by
    sorry

theorem isFunctionGraph_verticalParabolaGraph_iff {F : Type u} [CommGroupWithZero F] [Add F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    (verticalParabolaGraph p).IsFunctionGraph Set.univ Set.univ ↔ 4 * p ≠ 0 := by
    sorry

theorem domain_verticalParabolaGraph {F : Type u} [CommGroupWithZero F] [Add F]
    [SetModel F] [SetModel (F × F)] (p : F) (four_mul_p_ne_zero : 4 * p ≠ 0) :
    (verticalParabolaGraph p).domain = Set.univ := by
    sorry

theorem range_horizontalParabolaGraph {F : Type u} [CommGroupWithZero F] [Add F]
    [SetModel F] [SetModel (F × F)] (p : F) (four_mul_p_ne_zero : 4 * p ≠ 0) :
    (horizontalParabolaGraph p).range = Set.univ := by
    sorry

-- ## The horizontal domain and the vertical range

/-- The inputs for which the horizontal equation has a nonnegative radicand. -/
def horizontalParabolaDomain {F : Type u} [Zero F] [One F] [Add F] [Mul F] [LE F]
    [SetModel F] (p : F) : Set F :=
    {x | 0 ≤ 4 * p * x}

theorem mem_horizontalParabolaDomain_iff {F : Type u} [Zero F] [One F] [Add F] [Mul F] [LE F]
    [SetModel F] (p x : F) :
    x ∈ horizontalParabolaDomain p ↔ 0 ≤ 4 * p * x := by
    sorry

theorem horizontalParabolaDomain_of_pos {F : Type u}
    [CommSemiring F] [TotalOrder F] [IsStrictOrderedRing F] [SetModel F]
    (p : F) (p_pos : 0 < p) :
    horizontalParabolaDomain p = Set.Ici 0 := by
    sorry

theorem horizontalParabolaDomain_of_neg {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [SetModel F] (p : F) (p_neg : p < 0) :
    horizontalParabolaDomain p = Set.Iic 0 := by
    sorry

theorem domain_horizontalParabolaGraph {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    (horizontalParabolaGraph p).domain = horizontalParabolaDomain p := by
    sorry

theorem range_verticalParabolaGraph {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    (verticalParabolaGraph p).range = horizontalParabolaDomain p := by
    sorry

/-- At `x = 4p` the horizontal graph has the distinct outputs `4p` and `-4p`. -/
theorem not_singleValued_horizontalParabolaGraph {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel (F × F)] (p : F) (p_ne_zero : p ≠ 0) :
    ¬ (horizontalParabolaGraph p).SingleValued := by
    sorry

-- ## The two branches of the horizontal parabola

/-- Uniqueness on this half does not require existence of square roots. -/
theorem singleValued_upperHorizontalParabola {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel (F × F)] (p : F) :
    ((horizontalParabolaGraph p).onOrAbove 0).SingleValued := by
    sorry

theorem singleValued_lowerHorizontalParabola {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F]
    [SetModel (F × F)] (p : F) :
    ((horizontalParabolaGraph p).onOrBelow 0).SingleValued := by
    sorry

theorem isFunctionGraph_upperHorizontalParabola {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    ((horizontalParabolaGraph p).onOrAbove 0).IsFunctionGraph
        (horizontalParabolaDomain p) (Set.Ici 0) := by
    sorry

/-- The upper branch of `y² = 4px`, including the vertex. -/
noncomputable def upperHorizontalParabola {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    Function (horizontalParabolaDomain p) (Set.Ici (0 : F)) :=
    Function.ofGraph ((horizontalParabolaGraph p).onOrAbove 0)
        (isFunctionGraph_upperHorizontalParabola p)

theorem upperHorizontalParabola_apply {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F)
    (x : {x : F // x ∈ horizontalParabolaDomain p}) :
    ((upperHorizontalParabola p).toFun x).val =
        sqrtNonneg (4 * p * x.val) ((mem_horizontalParabolaDomain_iff p x.val).mp x.property) := by
    sorry

theorem range_upperHorizontalParabola {F : Type u}
    [Field F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) (p_ne_zero : p ≠ 0) :
    (upperHorizontalParabola p).range = Set.Ici 0 := by
    sorry

theorem isFunctionGraph_lowerHorizontalParabola {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    ((horizontalParabolaGraph p).onOrBelow 0).IsFunctionGraph
        (horizontalParabolaDomain p) (Set.Iic 0) := by
    sorry

/-- The lower branch of `y² = 4px`, including the vertex. -/
noncomputable def lowerHorizontalParabola {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    Function (horizontalParabolaDomain p) (Set.Iic (0 : F)) :=
    Function.ofGraph ((horizontalParabolaGraph p).onOrBelow 0)
        (isFunctionGraph_lowerHorizontalParabola p)

theorem lowerHorizontalParabola_apply {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F)
    (x : {x : F // x ∈ horizontalParabolaDomain p}) :
    ((lowerHorizontalParabola p).toFun x).val =
        -sqrtNonneg (4 * p * x.val) ((mem_horizontalParabolaDomain_iff p x.val).mp x.property) := by
    sorry

theorem range_lowerHorizontalParabola {F : Type u}
    [Field F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) (p_ne_zero : p ≠ 0) :
    (lowerHorizontalParabola p).range = Set.Iic 0 := by
    sorry

theorem horizontalParabolaGraph_eq_union {F : Type u}
    [CommRing F] [TotalOrder F] [IsStrictOrderedRing F] [HasNonnegSquareRoots F]
    [SetModel F] [SetModel (F × F)] (p : F) :
    horizontalParabolaGraph p =
        (upperHorizontalParabola p).graph ∪ (lowerHorizontalParabola p).graph := by
    sorry

-- ## When the coefficient vanishes, the equations describe axes

theorem verticalParabolaGraph_zero {F : Type u} [CommGroupWithZero F] [Add F]
    [SetModel (F × F)] :
    verticalParabolaGraph (0 : F) = {q | q.1 = 0} := by
    sorry

theorem horizontalParabolaGraph_zero {F : Type u} [CommGroupWithZero F] [Add F]
    [SetModel (F × F)] :
    horizontalParabolaGraph (0 : F) = {q | q.2 = 0} := by
    sorry

end Aim
