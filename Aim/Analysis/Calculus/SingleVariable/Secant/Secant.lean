/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.Lines.LineGraphs
import Aim.Algebra.Numerals
import Aim.Borrowed.Power

/-!
# Secants to a function of one variable

A secant shares two distinct points with a graph. For a function on a
subset of a field, the two inputs determine an affine function on the
whole field. Over the reals its slope is the average rate of change
(Herman, *Calculus Volume 1*, §2.1, equation (2.1)).

The formulas are total. At equal inputs the numerator is zero, so the
slope is zero and the interpolant is constant. The characterization of
secants uses two distinct inputs.
-/

namespace Aim

universe u

namespace Function

-- ## The difference quotient and the interpolant

/-- The difference quotient between inputs in the domain of `f`. -/
def secantSlope {F : Type u} [SetModel F] [SetModel (F × F)]
    [Sub F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) : F :=
    ((f.toFun b).val - (f.toFun a).val) / (b.val - a.val)

theorem secantSlope_eq_differenceQuotient {F : Type u} [SetModel F] [SetModel (F × F)]
    [Sub F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    f.secantSlope a b = ((f.toFun b).val - (f.toFun a).val) / (b.val - a.val) := by
    sorry

/-- The affine interpolant has the whole field as its source and target. -/
def secantFunction {F : Type u} [SetModel F] [SetModel (F × F)]
    [Add F] [Mul F] [Sub F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) : Function (Set.univ : Set F) (Set.univ : Set F) :=
    let m := f.secantSlope a b
    lineFunction m ((f.toFun a).val - m * a.val)

/-- The graph of the interpolating function. -/
abbrev secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Add F] [Mul F] [Sub F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) : Graph F F :=
    (f.secantFunction a b).graph

theorem secantFunction_apply {F : Type u} [SetModel F] [SetModel (F × F)]
    [AddCommGroup F] [Mul F] [Div F] [IsMulAdd F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (x : F) :
    f.secantFunction a b x = (f.toFun a).val + f.secantSlope a b * (x - a.val) := by
    sorry

theorem mem_secantGraph_iff {F : Type u} [SetModel F] [SetModel (F × F)]
    [AddCommGroup F] [Mul F] [Div F] [IsMulAdd F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (x y : F) :
    (x, y) ∈ f.secantGraph a b ↔
        y - (f.toFun a).val = f.secantSlope a b * (x - a.val) := by
    sorry

theorem isLineWithSlope_secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Add F] [Mul F] [Sub F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    (f.secantGraph a b).IsLineWithSlope (f.secantSlope a b) := by
    sorry

theorem domain_secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Add F] [Mul F] [Sub F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    (f.secantGraph a b).domain = Set.univ := by
    sorry

/-- Equal values give a horizontal line, even if the inputs coincide. -/
theorem range_secantGraph_of_eq {F : Type u} [SetModel F] [SetModel (F × F)]
    [AddGroup F] [Mul F] [Inv F] [Div F] [IsDivEqMulInv F] [IsZeroMul F]
    {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (values_eq : f.toFun a = f.toFun b) :
    (f.secantGraph a b).range = {(f.toFun a).val} := by
    sorry

theorem range_secantGraph_of_ne {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (values_ne : f.toFun a ≠ f.toFun b) :
    (f.secantGraph a b).range = Set.univ := by
    sorry

theorem secantSlope_comm {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    f.secantSlope a b = f.secantSlope b a := by
    sorry

theorem secantFunction_comm {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    f.secantFunction a b = f.secantFunction b a := by
    sorry

-- ## Secants characterized by pairs in the original graph

/-- The interpolant always passes through the pair over the first input. -/
theorem left_mem_secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [AddCommGroup F] [Mul F] [Div F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) :
    (a.val, (f.toFun a).val) ∈ f.secantGraph a b := by
    sorry

/-- The second pair also belongs to the graph, including when the inputs coincide. -/
theorem right_mem_secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B) (a b : {x : F // x ∈ A}) :
    (b.val, (f.toFun b).val) ∈ f.secantGraph a b := by
    sorry

theorem isSecantOf_secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (a_ne_b : a ≠ b) :
    (f.secantGraph a b).IsSecantOf f.graph := by
    sorry

/-- The two chosen pairs determine the line uniquely. -/
theorem eq_secantGraph_of_mem {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B)
    (a b : {x : F // x ∈ A}) (a_ne_b : a ≠ b) {L : Graph F F}
    (L_isLine : L.IsLine) (pair_a_mem_L : (a.val, (f.toFun a).val) ∈ L)
    (pair_b_mem_L : (b.val, (f.toFun b).val) ∈ L) :
    L = f.secantGraph a b := by
    sorry

/-- Every secant of a function graph arises from two distinct inputs, and conversely. -/
theorem isSecantOf_iff_exists_secantGraph {F : Type u} [SetModel F] [SetModel (F × F)]
    [Field F] {A B : Set F} (f : Function A B) (L : Graph F F) :
    L.IsSecantOf f.graph ↔
        ∃ a b : {x : F // x ∈ A}, a ≠ b ∧ L = f.secantGraph a b := by
    sorry

-- ## The secant in the real plane

/-- The points of the secant graph in the real plane. -/
def secantLine {R : Type u} [SetModel R] [SetModel (R × R)]
    [CompleteOrderedField R] [SetModel (R2 R)] {A B : Set R} (f : Function A B)
    (a b : {x : R // x ∈ A}) : Set (R2 R) :=
    planeGraph (f.secantGraph a b)

theorem mem_secantLine_iff {R : Type u} [SetModel R] [SetModel (R × R)]
    [CompleteOrderedField R] [SetModel (R2 R)] {A B : Set R} (f : Function A B)
    (a b : {x : R // x ∈ A}) (p : R2 R) :
    p ∈ f.secantLine a b ↔ p 1 = f.secantFunction a b (p 0) := by
    sorry

theorem graphPoint_mem_secantLine_left {R : Type u} [SetModel R] [SetModel (R × R)]
    [CompleteOrderedField R] [SetModel (R2 R)] {A B : Set R} (f : Function A B)
    (a b : {x : R // x ∈ A}) :
    f.graphPoint a ∈ f.secantLine a b := by
    sorry

theorem graphPoint_mem_secantLine_right {R : Type u} [SetModel R] [SetModel (R × R)]
    [CompleteOrderedField R] [SetModel (R2 R)] {A B : Set R} (f : Function A B)
    (a b : {x : R // x ∈ A}) :
    f.graphPoint b ∈ f.secantLine a b := by
    sorry

theorem secantLine_eq_twoPointLine {R : Type u} [SetModel R] [SetModel (R × R)]
    [CompleteOrderedField R] [SetModel (R2 R)] {A B : Set R} (f : Function A B)
    (a b : {x : R // x ∈ A}) (a_ne_b : a ≠ b) :
    f.secantLine a b = twoPointLine (f.graphPoint a) (f.graphPoint b) := by
    sorry

end Function

-- ## Whole-field rules and first calculations

/-- The difference quotient of a rule on the whole field. -/
def secantSlope {F : Type u} [SetModel F] [SetModel (F × F)] [Sub F] [Div F]
    (g : F → F) (a b : F) : F :=
    (Function.ofLean g).secantSlope ⟨a, Set.mem_univ⟩ ⟨b, Set.mem_univ⟩

/-- Herman, equation (2.1). -/
theorem secantSlope_eq_differenceQuotient {F : Type u} [SetModel F] [SetModel (F × F)]
    [Sub F] [Div F] (g : F → F) (a b : F) :
    secantSlope g a b = (g b - g a) / (b - a) := by
    sorry

/-- The interpolant as a rule on the whole field. -/
def secantFunction {F : Type u} [SetModel F] [SetModel (F × F)]
    [Add F] [Mul F] [Sub F] [Div F] (g : F → F) (a b : F) : F → F :=
    ((Function.ofLean g).secantFunction ⟨a, Set.mem_univ⟩ ⟨b, Set.mem_univ⟩).toLean

/-- The corresponding line in the real plane. -/
def secantLine {R : Type u} [SetModel R] [CompleteOrderedField R]
    [SetModel (R × R)] [SetModel (R2 R)] (g : R → R) (a b : R) : Set (R2 R) :=
    (Function.ofLean g).secantLine ⟨a, Set.mem_univ⟩ ⟨b, Set.mem_univ⟩

theorem secantSlope_add {F : Type u} [SetModel F] [SetModel (F × F)]
    [AddCommGroup F] [Div F] (g : F → F) (a h : F) :
    secantSlope g a (a + h) = (g (a + h) - g a) / h := by
    sorry

theorem secantSlope_linear {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    (m c a b : F) (a_ne_b : a ≠ b) :
    secantSlope (fun x => m * x + c) a b = m := by
    sorry

theorem secantSlope_sq {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    (a b : F) (a_ne_b : a ≠ b) :
    secantSlope (fun x => x ^ 2) a b = a + b := by
    sorry

theorem secantSlope_sq_add {F : Type u} [SetModel F] [SetModel (F × F)] [Field F]
    (a h : F) (h_ne_zero : h ≠ 0) :
    secantSlope (fun x => x ^ 2) a (a + h) = 2 * a + h := by
    sorry

end Aim
