/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.CoordinateSpace
import Aim.Relations.Functions.Interface.Function

/-!
# A graph as a set of points of the plane

A graph `G` in `Aim/Relations` is a set of pairs `(x, y)`, an element of
`F × F`. A figure in analytic geometry is a set of points of the coordinate
plane, an element of `Vector F 2` with coordinates `p 0` and `p 1`. They are
two types, and this file joins them.

`planeGraph G` is the set of points `p` of the plane with `(p 0, p 1)` in
`G`. For a function `f`, `planeGraph (graph f)` is the curve `y = f x`: the
points `p` with `p 1 = f (p 0)`.

With it a statement of analytic geometry can speak of the graph of a
function, and a statement about a function can speak of a line or a curve.

Throughout, `F` is a type, `G` is a graph between elements of `F`, `f` is a
function from `F` to `F`, `x` and `y` are elements of `F`, and `p` is a point
of the plane.
-/

namespace Aim

universe u

/-- The graph `G` as a set of points of the plane: the points `p` with
`(p 0, p 1)` in `G`. -/
def planeGraph {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    (G : Graph F F) : Set (Vector F 2) :=
    {p | (p 0, p 1) ∈ G}

theorem mem_planeGraph_iff {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    (G : Graph F F) (p : Vector F 2) :
    p ∈ planeGraph G ↔ (p 0, p 1) ∈ G := by
    sorry

/-- The point `(x, y)` is in the plane graph exactly when the pair `(x, y)`
is in the graph. -/
theorem mk2_mem_planeGraph_iff {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    (G : Graph F F) (x y : F) :
    Vector.mk2 x y ∈ planeGraph G ↔ (x, y) ∈ G := by
    sorry

/-- The plane graph of a function `f` is the curve `y = f x`. -/
theorem mem_planeGraph_graph_iff {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    (f : F → F) (p : Vector F 2) :
    p ∈ planeGraph (graph f) ↔ p 1 = f (p 0) := by
    sorry

/-- A larger graph has a larger plane graph. -/
theorem planeGraph_subset {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    {G H : Graph F F} (G_subset_H : G ⊆ H) :
    planeGraph G ⊆ planeGraph H := by
    sorry

-- ## Graph points in the real plane

/-- The point above an input in the domain of a real function. -/
def Function.graphPoint {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] {A B : Set R} (f : Function A B) (a : {x : R // x ∈ A}) : R2 R :=
    R2.mk a.val (f.toFun a).val

theorem Function.graphPoint_eq_mk {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] {A B : Set R} (f : Function A B) (a : {x : R // x ∈ A}) :
    f.graphPoint a = R2.mk a.val (f.toFun a).val := by
    sorry

theorem Function.graphPoint_eq_iff {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] {A B : Set R} (f : Function A B) (a b : {x : R // x ∈ A}) :
    f.graphPoint a = f.graphPoint b ↔ a = b := by
    sorry

theorem Function.graphPoint_mem_planeGraph {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] {A B : Set R} (f : Function A B)
    (a : {x : R // x ∈ A}) :
    f.graphPoint a ∈ planeGraph f.graph := by
    sorry

theorem Function.mem_planeGraph_graph_iff {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] {A B : Set R} (f : Function A B) (p : R2 R) :
    p ∈ planeGraph f.graph ↔ ∃ a : {x : R // x ∈ A}, p = f.graphPoint a := by
    sorry

/-- The graph point of a rule on the real line. -/
def graphPoint {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R × R)]
    (g : R → R) (a : R) : R2 R :=
    (Function.ofLean g).graphPoint ⟨a, Set.mem_univ⟩

theorem graphPoint_eq_mk {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] (g : R → R) (a : R) :
    graphPoint g a = R2.mk a (g a) := by
    sorry

end Aim
