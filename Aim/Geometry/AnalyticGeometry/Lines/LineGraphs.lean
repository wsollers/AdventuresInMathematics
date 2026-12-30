/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.PlaneGraph
import Aim.Geometry.AnalyticGeometry.Lines.StraightLines

/-!
# Lines as graphs of ordered pairs

A nonvertical line gives one value at every input. Its range can be smaller
than its target, as for a horizontal line. A vertical line has just one
first coordinate and every second coordinate.

Over a field, `planeGraph` identifies these graphs with the straight lines
defined by coordinate equations in `StraightLines.lean`.
-/

namespace Aim

universe u

/-- The function with rule `x ↦ m * x + c` on the whole source. -/
def lineFunction {X : Type u} [SetModel X] [SetModel (X × X)] [Mul X] [Add X]
    (m c : X) : Function (Set.univ : Set X) (Set.univ : Set X) :=
    Function.ofLean fun x => m * x + c

theorem mem_lineFunction_graph_iff {X : Type u} [SetModel X] [SetModel (X × X)]
    [Mul X] [Add X] (m c x y : X) :
    (x, y) ∈ (lineFunction m c).graph ↔ y = m * x + c := by
    sorry

theorem domain_lineFunction {X : Type u} [SetModel X] [SetModel (X × X)]
    [Mul X] [Add X] (m c : X) :
    (lineFunction m c).domain = Set.univ := by
    sorry

/-- A horizontal line takes just one value. -/
theorem range_lineFunction_zero {X : Type u} [SetModel X] [SetModel (X × X)]
    [Zero X] [Mul X] [Add X] [IsZeroMul X] [IsZeroAdd X] (c : X) :
    (lineFunction 0 c).range = {c} := by
    sorry

/-- A nonzero slope allows every output by solving `m * x = y - c`. -/
theorem range_lineFunction_of_ne_zero {X : Type u} [SetModel X] [SetModel (X × X)]
    [AddGroup X] [Mul X] [One X] [Inv X] [IsMulAssoc X] [IsOneMul X] [IsMulInvCancel X]
    (m c : X) (m_ne_zero : m ≠ 0) :
    (lineFunction m c).range = Set.univ := by
    sorry

namespace Graph

/-- All pairs satisfy one equation `y = m * x + c`, with one output at every input. -/
def IsLineWithSlope {X : Type u} [SetModel X] [SetModel (X × X)] [Mul X] [Add X]
    (G : Graph X X) (m : X) : Prop :=
    G.IsFunctionGraph Set.univ G.range ∧
        ∃ c : X, ∀ x y : X, (x, y) ∈ G → y = m * x + c

/-- The first projection is a singleton and the second is the whole target. -/
def IsVerticalLine {X : Type u} [SetModel X] [SetModel (X × X)] (G : Graph X X) : Prop :=
    ∃ c : X, G.domain = {c} ∧ G.range = Set.univ

/-- A line has a slope or is vertical. -/
def IsLine {X : Type u} [SetModel X] [SetModel (X × X)] [Mul X] [Add X]
    (G : Graph X X) : Prop :=
    (∃ m : X, G.IsLineWithSlope m) ∨ G.IsVerticalLine

theorem isLineWithSlope_iff {X : Type u} [SetModel X] [SetModel (X × X)]
    [Mul X] [Add X] (G : Graph X X) (m : X) :
    G.IsLineWithSlope m ↔ ∃ c : X, G = (lineFunction m c).graph := by
    sorry

theorem isVerticalLine_iff {X : Type u} [SetModel X] [SetModel (X × X)] (G : Graph X X) :
    G.IsVerticalLine ↔ ∃ c : X, ∀ x y : X, (x, y) ∈ G ↔ x = c := by
    sorry

/-- A secant shares at least two distinct pairs with the graph. -/
def IsSecantOf {X : Type u} [SetModel X] [SetModel (X × X)] [Mul X] [Add X]
    (L G : Graph X X) : Prop :=
    L.IsLine ∧ ∃ p q : X × X, p ≠ q ∧ p ∈ G ∧ q ∈ G ∧ p ∈ L ∧ q ∈ L

end Graph

-- ## The same lines in the coordinate plane

theorem planeGraph_lineFunction_eq_slopeInterceptLine {X : Type u}
    [SetModel X] [SetModel (X × X)] [SetModel (Vector X 2)] [Mul X] [Add X] (m c : X) :
    planeGraph (lineFunction m c).graph = slopeInterceptLine m c := by
    sorry

theorem Graph.isLineWithSlope_iff_hasSlope {X : Type u}
    [SetModel X] [SetModel (X × X)] [SetModel (Vector X 2)] [Mul X] [Add X]
    (G : Graph X X) (m : X) :
    G.IsLineWithSlope m ↔ HasSlope (planeGraph G) m := by
    sorry

theorem Graph.isVerticalLine_iff_planeGraph_eq_verticalLine {X : Type u}
    [SetModel X] [SetModel (X × X)] [SetModel (Vector X 2)] (G : Graph X X) :
    G.IsVerticalLine ↔ ∃ c : X, planeGraph G = verticalLine c := by
    sorry

/-- The two graph forms together describe exactly the general straight lines. -/
theorem Graph.isLine_iff_isStraightLine {F : Type u} [Field F]
    [SetModel F] [SetModel (F × F)] [SetModel (Vector F 2)] (G : Graph F F) :
    G.IsLine ↔ IsStraightLine (planeGraph G) := by
    sorry

/-- Two distinct pairs in common give two distinct points in common and conversely. -/
theorem Graph.isSecantOf_iff_planeGraph {F : Type u} [Field F]
    [SetModel F] [SetModel (F × F)] [SetModel (Vector F 2)] (L G : Graph F F) :
    L.IsSecantOf G ↔ IsStraightLine (planeGraph L) ∧
        ∃ p q : Vector F 2, p ≠ q ∧ p ∈ planeGraph G ∧ q ∈ planeGraph G ∧
            p ∈ planeGraph L ∧ q ∈ planeGraph L := by
    sorry

end Aim
