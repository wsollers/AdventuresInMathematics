/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.ConicSections.ConicSections
import Aim.Geometry.AnalyticGeometry.PlaneGraph
import Aim.OrderTheory.Intervals

/-!
# Conics as graphs

An equation in two variables gives a graph of ordered pairs. In the plane,
taking the inverse graph interchanges the coordinates. A horizontal cut
separates the two branches of a circle or a horizontal parabola. Both
branches include points on the cut.
-/

namespace Aim

universe u v

/-- The ordered pairs satisfying the general second-degree equation. -/
def generalConicGraph {F : Type u} [Zero F] [One F] [Add F] [Mul F]
    [SetModel (F × F)] (a b c d e f : F) : Graph F F :=
    Graph.ofPredicate fun q => secondDegree a b c d e f q.1 q.2 = 0

theorem mem_generalConicGraph_iff {F : Type u} [Zero F] [One F] [Add F] [Mul F]
    [SetModel (F × F)] (a b c d e f x y : F) :
    (x, y) ∈ generalConicGraph a b c d e f ↔ secondDegree a b c d e f x y = 0 := by
    sorry

theorem planeGraph_generalConicGraph {F : Type u} [Zero F] [One F] [Add F] [Mul F]
    [SetModel (F × F)] [SetModel (Vector F 2)] (a b c d e f : F) :
    planeGraph (generalConicGraph a b c d e f) = generalConic a b c d e f := by
    sorry

theorem planeGraph_inverse {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    (G : Graph F F) :
    planeGraph G.inverse = swapCoordinates (planeGraph G) := by
    sorry

/-- The part of the graph on or above the line `y = k`. -/
def Graph.onOrAbove {X : Type u} {Y : Type v} [SetModel (X × Y)] [LE Y]
    (G : Graph X Y) (k : Y) : Graph X Y :=
    {q | q ∈ G ∧ k ≤ q.2}

/-- The part of the graph on or below the line `y = k`. -/
def Graph.onOrBelow {X : Type u} {Y : Type v} [SetModel (X × Y)] [LE Y]
    (G : Graph X Y) (k : Y) : Graph X Y :=
    {q | q ∈ G ∧ q.2 ≤ k}

theorem Graph.mem_onOrAbove_iff {X : Type u} {Y : Type v} [SetModel (X × Y)] [LE Y]
    (G : Graph X Y) (k : Y) (q : X × Y) :
    q ∈ G.onOrAbove k ↔ q ∈ G ∧ k ≤ q.2 := by
    sorry

theorem Graph.mem_onOrBelow_iff {X : Type u} {Y : Type v} [SetModel (X × Y)] [LE Y]
    (G : Graph X Y) (k : Y) (q : X × Y) :
    q ∈ G.onOrBelow k ↔ q ∈ G ∧ q.2 ≤ k := by
    sorry

theorem Graph.onOrAbove_union_onOrBelow {X : Type u} {Y : Type v}
    [SetModel (X × Y)] [LE Y] [IsLETotal Y] (G : Graph X Y) (k : Y) :
    G.onOrAbove k ∪ G.onOrBelow k = G := by
    sorry

end Aim
