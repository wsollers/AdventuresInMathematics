/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue

/-!
# Metrics

What a metric on a set is, the theorems that hold for every metric, and
examples of metrics, including positivity of distance and the absolute-value metric.

A metric space is a set together with a metric on it. Metric spaces are not
defined here; they are in `Aim/MetricSpaces/Spaces`.

This file is stated with a distance and needs no topological space, so it
does not import `Aim/Topology`, which holds the notions that depend only on
the open sets. The two are joined in `Aim/MetricSpaces/Spaces`: a metric
space carries its topology, and the theorem that the sets open by balls form
a topology is stated there (`TopologicalSpace.ofDist`).

The order of the material is to follow Sutherland, *Introduction to Metric and
Topological Spaces*, chapters 5 and 6. The design is in
`architecture/spaces-and-euclidean-notes.md`.
-/

namespace Aim

universe u v

structure SemiMetric (X : Type u) (R : Type v) [OrderedField R] where
  dist : X → X → R
  dist_self : ∀ x : X, dist x x = 0
  dist_nonneg : ∀ x y : X, dist x y ≥ 0
  eq_of_dist_eq_zero : ∀ x y : X, dist x y = 0 → x = y
  dist_comm : ∀ x y : X, dist x y = dist y x

structure PseudoMetric (X : Type u) (R : Type v) [OrderedField R] where
  dist : X → X → R
  dist_self : ∀ x : X, dist x x = 0
  dist_comm : ∀ x y : X, dist x y = dist y x
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z

/-- A metric on `X` with values in `R`: a distance function `dist` on pairs of
elements of `X`, together with the axioms a metric has to satisfy.

Sources: Sutherland, Definition 5.2 with (M1) to (M3); Ó Searcóid, *Metric
Spaces*, Definition 1.1.1.

`X` and `R` may live in different universes. -/
structure Metric (X : Type u) (R : Type v) [OrderedField R] where
  /-- The distance function: `dist x y` is the distance from `x` to `y`. -/
  dist : X → X → R

  /-- The distance from an element to itself is zero. Sutherland (M1), the
  "if" half of "`d(x, y) = 0` if and only if `x = y`". -/
  dist_self : ∀ x : X, dist x x = 0

  /-- A distance is never negative. Sutherland (M1), first half; Ó Searcóid,
  the positive property. -/
  dist_nonneg : ∀ x y : X, dist x y >= 0

  /-- Points are separate: two elements at distance zero are equal.
  Sutherland (M1), the "only if" half. The name is Mathlib's: the conclusion
  `eq`, then `of`, then the hypothesis `dist_eq_zero`. -/
  eq_of_dist_eq_zero : ∀ x y : X, dist x y = 0 → x = y

  /-- The triangle inequality: the distance from `x` to `z` is at most the
  distance from `x` to `y` plus the distance from `y` to `z`. Sutherland
  (M3). -/
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z

  /-- Symmetry: the distance from `x` to `y` equals the distance from `y` to
  `x`. Sutherland (M2); Ó Searcóid, the symmetric property. The name is
  Mathlib's: `comm` because the two arguments of `dist` are swapped. -/
  dist_comm : ∀ x y : X, dist x y = dist y x

/-- Distinct points have strictly positive distance. -/
lemma Metric.dist_pos_of_ne {X : Type u} {R : Type v} [OrderedField R]
    (m : Metric X R) {x y : X} (h : x ≠ y) : 0 < m.dist x y := by
  apply lt_of_le_of_ne 0 (m.dist x y)
  . exact m.dist_nonneg x y
  . intro hzero
    have hxy : x = y := m.eq_of_dist_eq_zero x y hzero.symm
    exact h hxy

/-- Distance is strictly positive if and only if the points are distinct. -/
lemma Metric.dist_pos {X : Type u} {R : Type v} [OrderedField R]
    (m : Metric X R) {x y : X} : 0 < m.dist x y ↔ x ≠ y := by
  constructor
  . intro hpos hxy
    have hzero : m.dist x y = 0 := by
      rw [hxy]
      exact m.dist_self y
    exact (ne_of_gt hpos) hzero
  . intro hxy
    exact m.dist_pos_of_ne hxy

/-- Distance on an ordered field, given by |x - y|. -/
def absolute_distance {F : Type v} [OrderedField F]
    (x y : F) : F :=
  abs (x - y)

/-- The absolute-value metric on an ordered field. -/
def absolute_value_metric {F : Type v} [OrderedField F] :
    Metric F F where
  dist := absolute_distance
  dist_self := by
    intro x

    sorry

  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry


end Aim
