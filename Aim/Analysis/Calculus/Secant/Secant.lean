/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.Lines.StraightLines
import Aim.Geometry.AnalyticGeometry.PlaneGraph
import Aim.Relations.Functions.Interface.Function
import Aim.Algebra.Numerals
import Aim.Borrowed.Power

/-!
# Secants

The secant to a function `f` through the points `(a, f a)` and `(b, f b)` of
its graph is the line passing through these points. Its slope is

`(f b - f a) / (b - a)`.

Herman, *Calculus Volume 1*, section 2.1, Definition and equation (2.1),
p. 126.

The file has the secant in three forms.

* `secantSlope f a b` is the slope, defined by the formula above. It is the
  difference quotient of `f` between `a` and `b`.
* `secantFunction f a b` is the secant as a function:
  `x ↦ f a + secantSlope f a b * (x - a)`.
* `secantLine f a b` is the secant as a set of points of the plane: the line
  through `graphPoint f a` with slope `secantSlope f a b`, in point-slope
  form. A point `p` is on it exactly when `p 1 = secantFunction f a b (p 0)`.

The book takes `a ≠ b`. The definitions do not ask for it, since division is
defined for every divisor. A statement that needs `a ≠ b` has it as a
hypothesis; a statement that holds for every `a` and `b` has none.

The file is in two parts.

* First `f` is a rule on the whole field, `f : F → F`. Its graph is
  `graph f`, a set of pairs, and `planeGraph (graph f)` is the same graph as
  a set of points of the plane. The graph points are in it, and the secant
  line is the plane graph of the secant function.
* Then `f` is a function on a domain, `f : Function A B` with `A` and `B`
  sets of elements of `F`, and the inputs are elements of `A`. Its graph is
  `f.graph`. The definitions have the same names after `Function.`:
  `f.secantSlope a b`. For `Function.ofLean g`, the function on the whole
  field with rule `g`, they are the definitions of the first part.

Throughout, `F` is a field, `f` is a function, `a` and `b` are the two
inputs, `x` is an element of `F`, and `p` is a point of the plane, with
coordinates `p 0` and `p 1`. In the second part `A` and `B` are sets of
elements of `F`, and `g` is a rule on the whole field.
-/

namespace Aim

universe u

-- ## The point of the graph over an input

/-- The point `(a, f a)` of the plane. -/
def graphPoint {F : Type u} (f : F → F) (a : F) : Vector F 2 :=
    Vector.mk2 a (f a)

theorem graphPoint_zero {F : Type u} (f : F → F) (a : F) :
    (graphPoint f a) 0 = a := by
    sorry

theorem graphPoint_one {F : Type u} (f : F → F) (a : F) :
    (graphPoint f a) 1 = f a := by
    sorry

/-- Two inputs give the same point of the graph only if they are equal. -/
theorem graphPoint_eq_iff {F : Type u} (f : F → F) (a b : F) :
    graphPoint f a = graphPoint f b ↔ a = b := by
    sorry

-- ## The slope of the secant

/-- The slope of the secant to `f` through `(a, f a)` and `(b, f b)`:
`(f b - f a) / (b - a)`. Herman, equation (2.1). -/
def secantSlope {F : Type u} [Field F] (f : F → F) (a b : F) : F :=
    (f b - f a) / (b - a)

/-- The secant slope is the slope between the two points of the graph. -/
theorem secantSlope_eq_slope {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) :
    secantSlope f a b = slope (graphPoint f a) (graphPoint f b) := by
    sorry

/-- The order of the two inputs does not matter. -/
theorem secantSlope_comm {F : Type u} [Field F] (f : F → F) (a b : F) (a_ne_b : a ≠ b) :
    secantSlope f a b = secantSlope f b a := by
    sorry

/-- The form with an increment `h`: the second input is `a + h`. -/
theorem secantSlope_add {F : Type u} [Field F] (f : F → F) (a h : F) :
    secantSlope f a (a + h) = (f (a + h) - f a) / h := by
    sorry

-- ## The secant as a function

/-- The secant to `f` through `(a, f a)` and `(b, f b)`, as a function:
`x ↦ f a + secantSlope f a b * (x - a)`. -/
def secantFunction {F : Type u} [Field F] (f : F → F) (a b : F) : F → F :=
    fun x => f a + secantSlope f a b * (x - a)

theorem secantFunction_apply {F : Type u} [Field F] (f : F → F) (a b x : F) :
    secantFunction f a b x = f a + secantSlope f a b * (x - a) := by
    sorry

/-- The secant agrees with `f` at `a`. -/
theorem secantFunction_left {F : Type u} [Field F] (f : F → F) (a b : F) :
    secantFunction f a b a = f a := by
    sorry

/-- The secant agrees with `f` at `b`. -/
theorem secantFunction_right {F : Type u} [Field F] (f : F → F) (a b : F) (a_ne_b : a ≠ b) :
    secantFunction f a b b = f b := by
    sorry

/-- The order of the two inputs does not matter. -/
theorem secantFunction_comm {F : Type u} [Field F] (f : F → F) (a b : F) (a_ne_b : a ≠ b) :
    secantFunction f a b = secantFunction f b a := by
    sorry

/-- The secant is the only function `x ↦ m x + c` that agrees with `f` at
`a` and at `b`. -/
theorem eq_secantFunction_of_agree {F : Type u} [Field F] (f : F → F) (a b m c : F)
    (a_ne_b : a ≠ b) (agree_at_a : m * a + c = f a) (agree_at_b : m * b + c = f b) :
    (fun x => m * x + c) = secantFunction f a b := by
    sorry

-- ## The secant as a set of points

/-- The secant to `f` through `(a, f a)` and `(b, f b)`, as a set of points:
the line through `(a, f a)` with slope `secantSlope f a b`. -/
def secantLine {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) : Set (Vector F 2) :=
    pointSlopeLine (graphPoint f a) (secantSlope f a b)

/-- A point is on the secant line when its second coordinate is the value of
the secant function at its first coordinate. -/
theorem mem_secantLine_iff {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) (p : Vector F 2) :
    p ∈ secantLine f a b ↔ p 1 = secantFunction f a b (p 0) := by
    sorry

theorem graphPoint_mem_secantLine_left {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) :
    graphPoint f a ∈ secantLine f a b := by
    sorry

theorem graphPoint_mem_secantLine_right {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) (a_ne_b : a ≠ b) :
    graphPoint f b ∈ secantLine f a b := by
    sorry

/-- The order of the two inputs does not matter. -/
theorem secantLine_comm {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) (a_ne_b : a ≠ b) :
    secantLine f a b = secantLine f b a := by
    sorry

/-- The secant is the line through the two points of the graph. -/
theorem secantLine_eq_twoPointLine {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) (a_ne_b : a ≠ b) :
    secantLine f a b = twoPointLine (graphPoint f a) (graphPoint f b) := by
    sorry

theorem isStraightLine_secantLine {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) :
    IsStraightLine (secantLine f a b) := by
    sorry

theorem hasSlope_secantLine {F : Type u} [Field F] [SetModel (Vector F 2)]
    (f : F → F) (a b : F) :
    HasSlope (secantLine f a b) (secantSlope f a b) := by
    sorry

-- ## The secant and the graph of the function

/-- The point `(a, f a)` is a point of the graph of `f`. -/
theorem graphPoint_mem_planeGraph {F : Type u} [SetModel (F × F)] [SetModel (Vector F 2)]
    (f : F → F) (a : F) :
    graphPoint f a ∈ planeGraph (graph f) := by
    sorry

/-- A point of the graph of `f` is the graph point over its first coordinate. -/
theorem mem_planeGraph_graph_iff_eq_graphPoint {F : Type u} [SetModel (F × F)]
    [SetModel (Vector F 2)] (f : F → F) (p : Vector F 2) :
    p ∈ planeGraph (graph f) ↔ p = graphPoint f (p 0) := by
    sorry

/-- The secant line is the graph of the secant function. -/
theorem secantLine_eq_planeGraph {F : Type u} [Field F] [SetModel (F × F)]
    [SetModel (Vector F 2)] (f : F → F) (a b : F) :
    secantLine f a b = planeGraph (graph (secantFunction f a b)) := by
    sorry

-- ## First computations

/-- A constant function has secant slope `0`. -/
theorem secantSlope_const {F : Type u} [Field F] (c a b : F) :
    secantSlope (fun _ => c) a b = 0 := by
    sorry

/-- The function `x ↦ m x + c` has secant slope `m`. -/
theorem secantSlope_linear {F : Type u} [Field F] (m c a b : F) (a_ne_b : a ≠ b) :
    secantSlope (fun x => m * x + c) a b = m := by
    sorry

/-- The function `x ↦ x²` has secant slope `a + b`. -/
theorem secantSlope_sq {F : Type u} [Field F] (a b : F) (a_ne_b : a ≠ b) :
    secantSlope (fun x => x ^ 2) a b = a + b := by
    sorry

/-- The function `x ↦ x²` with an increment `h`: the secant slope is `2 a + h`. -/
theorem secantSlope_sq_add {F : Type u} [Field F] (a h : F) (h_ne_zero : h ≠ 0) :
    secantSlope (fun x => x ^ 2) a (a + h) = 2 * a + h := by
    sorry

-- ## The secant of a function on a domain

/-- The point `(a, f a)` of the plane, for `a` in the domain of `f`. -/
def Function.graphPoint {F : Type u} [SetModel F] [SetModel (F × F)] {A B : Set F}
    (f : Function A B) (a : {x : F // x ∈ A}) : Vector F 2 :=
    Vector.mk2 a.val (f.toFun a).val

/-- The slope of the secant to `f` through the points over `a` and `b`:
`(f b - f a) / (b - a)`, for `a` and `b` in the domain of `f`. -/
def Function.secantSlope {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    {A B : Set F} (f : Function A B) (a b : {x : F // x ∈ A}) : F :=
    ((f.toFun b).val - (f.toFun a).val) / (b.val - a.val)

/-- The secant to `f` through the points over `a` and `b`, as a function. It
is defined on the whole field, also where `f` is not. -/
def Function.secantFunction {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    {A B : Set F} (f : Function A B) (a b : {x : F // x ∈ A}) : F → F :=
    fun x => (f.toFun a).val + f.secantSlope a b * (x - a.val)

/-- The secant to `f` through the points over `a` and `b`, as a set of points. -/
def Function.secantLine {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    [SetModel (Vector F 2)] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) : Set (Vector F 2) :=
    pointSlopeLine (f.graphPoint a) (f.secantSlope a b)

/-- The point over `a` is a point of the graph of `f`. -/
theorem Function.graphPoint_mem_planeGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [SetModel (Vector F 2)] {A B : Set F} (f : Function A B) (a : {x : F // x ∈ A}) :
    f.graphPoint a ∈ planeGraph f.graph := by
    sorry

/-- A point of the graph of `f` is the graph point over its first coordinate,
which is in the domain. -/
theorem Function.mem_planeGraph_graph_iff {F : Type u} [SetModel F] [SetModel (F × F)]
    [SetModel (Vector F 2)] {A B : Set F} (f : Function A B) (p : Vector F 2) :
    p ∈ planeGraph f.graph ↔ ∃ a : {x : F // x ∈ A}, p = f.graphPoint a := by
    sorry

/-- The secant line is the graph of the secant function. -/
theorem Function.secantLine_eq_planeGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] [SetModel (Vector F 2)] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    f.secantLine a b = planeGraph (Aim.graph (f.secantFunction a b)) := by
    sorry

/-- Both points of the graph are on the secant line. -/
theorem Function.graphPoint_mem_secantLine {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] [SetModel (Vector F 2)] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (a_ne_b : a.val ≠ b.val) :
    f.graphPoint a ∈ f.secantLine a b ∧ f.graphPoint b ∈ f.secantLine a b := by
    sorry

-- ## The rule on the whole field is the case of `Function.ofLean`
--
-- The graphs agree by `Function.graph_ofLean` in
-- `Aim/Relations/Functions/Theorems/Function.lean`:
-- `(Function.ofLean g).graph = graph g`.

theorem Function.graphPoint_ofLean {F : Type u} [SetModel F] [SetModel (F × F)]
    (g : F → F) (a : F) :
    (Function.ofLean g).graphPoint ⟨a, Set.mem_univ⟩ = Aim.graphPoint g a := by
    sorry

theorem Function.secantSlope_ofLean {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    (g : F → F) (a b : F) :
    (Function.ofLean g).secantSlope ⟨a, Set.mem_univ⟩ ⟨b, Set.mem_univ⟩ =
        Aim.secantSlope g a b := by
    sorry

theorem Function.secantFunction_ofLean {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] (g : F → F) (a b : F) :
    (Function.ofLean g).secantFunction ⟨a, Set.mem_univ⟩ ⟨b, Set.mem_univ⟩ =
        Aim.secantFunction g a b := by
    sorry

theorem Function.secantLine_ofLean {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    [SetModel (Vector F 2)] (g : F → F) (a b : F) :
    (Function.ofLean g).secantLine ⟨a, Set.mem_univ⟩ ⟨b, Set.mem_univ⟩ =
        Aim.secantLine g a b := by
    sorry

end Aim
