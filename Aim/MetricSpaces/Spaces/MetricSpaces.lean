/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Metric.Metric
import Aim.Topology.TopologicalSpaces.TopologicalSpace
import Aim.SetTheory.Theorems.Membership
import Aim.OrderTheory.MinMaxComparisons
import Aim.OrderTheory.Intervals
/-!
# Metric Spaces

A metric space: a set `X` for which a metric has been specified. The class
`MetricSpace X R` holds the distance, the five axioms of a metric, and the
topology of the space.

The five axioms are the five fields of the structure `Metric X R` in
`Aim/MetricSpaces/Metric/Metric.lean`, with the same names.

A metric space carries its topology. The topology is filled in from the
distance (`TopologicalSpace.ofDist`) unless it is given. Whichever it is, the
field `isOpen_iff_ballOpen` says that the open sets of the stored topology
are the sets open by balls.

The file ends with the real line, `MetricSpaces.RealLine`: the distance is
`abs (x - y)` and the topology is `TopologicalSpaces.RealLine`.

The design is in `architecture/spaces-and-euclidean-notes.md`, under
"Decisions of 7 December 2026".
-/

namespace Aim

universe u v

-- ## The topology of a distance function

/-- `U` is open by balls for the distance function `d`: for every element
`x` of `U` there is a radius `r > 0` such that every `y` with `d x y < r` is
in `U`.

It is stated for a bare distance function, with no metric space, so that the
class `MetricSpace` below can use it in its own fields. -/
def TopologicalSpace.BallOpen {X : Type u} {R : Type v} [SetModel X] [OrderedField R]
    (d : X → X → R) (U : Set X) : Prop :=
  ∀ x : X, x ∈ U → ∃ r : R, 0 < r ∧ {y | d x y < r} ⊆ U

/-- The topology of a distance function: the open sets are the sets open by
balls.

The field `isTopology` is a theorem: the sets open by balls of a metric form
a topology. It is open. -/
@[reducible] def TopologicalSpace.ofDist {X : Type u} {R : Type v} [SetModel X] [SetModel (Set X)] [OrderedField R]
    (d : X → X → R) : TopologicalSpace X where
  opens := {U | TopologicalSpace.BallOpen d U}
  isTopology := by
    sorry

-- ## The metric space

/-- A metric space: a set `X` for which a metric with values in `R` has been
specified.

"Let `(X, d)` be a metric space" is written `{X : Type u} [MetricSpace X R]`,
and the distance from `x` to `y` is `dist x y`.

`R` is an `outParam`: the set `X` fixes the field of values. Without it
`dist x y = 0` does not say where `0` lives. -/
class MetricSpace (X : Type u) (R : outParam (Type v))
    [SetModel X] [SetModel (Set X)] [OrderedField R] where
  /-- The distance function: `dist x y` is the distance from `x` to `y`. -/
  dist : X → X → R
  /-- The distance from an element to itself is zero. -/
  dist_self : ∀ x : X, dist x x = 0
  /-- A distance is never negative. -/
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y
  /-- Two elements at distance zero are equal. -/
  eq_of_dist_eq_zero : ∀ x y : X, dist x y = 0 → x = y
  /-- The triangle inequality. -/
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z
  /-- Symmetry. -/
  dist_comm : ∀ x y : X, dist x y = dist y x
  /-- The topology of the space. Filled in from `dist` unless it is given. -/
  toTopologicalSpace : TopologicalSpace X := TopologicalSpace.ofDist dist
  /-- The stored topology is the one the distance gives: a set is open in it
  if and only if it is open by balls. When the topology is the default, this
  is filled in automatically. When the topology is given, it has to be
  proved. -/
  isOpen_iff_ballOpen : ∀ U : Set X,
      toTopologicalSpace.IsOpen U ↔ TopologicalSpace.BallOpen dist U := by
    intro U
    exact Set.mem_setOf_iff

-- `dist x y` can be written without the prefix `MetricSpace.`.
export MetricSpace (dist)

-- A metric space is a topological space: Lean finds the stored topology
-- whenever a `TopologicalSpace X` is needed and a `MetricSpace X R` is at hand.
attribute [reducible] MetricSpace.toTopologicalSpace
attribute [instance] MetricSpace.toTopologicalSpace

-- ## The real line

/-- The real line as a metric space: an ordered field `R` with the distance
`dist x y = abs (x - y)`.

The distance and its five axioms are taken from `absolute_value_metric`, so
the five proofs are owed there and not here.

The topology is given: it is `TopologicalSpaces.RealLine`, the sets that
contain an open interval about each of their elements. Because it is given,
`isOpen_iff_ballOpen` has to be proved: a set contains an open interval about
each of its elements if and only if it contains a ball about each of its
elements. -/
instance MetricSpaces.RealLine {R : Type u} [SetModel R] [SetModel (Set R)] [OrderedField R] : MetricSpace R R where
  dist := absolute_value_metric.dist
  dist_self := absolute_value_metric.dist_self
  dist_nonneg := absolute_value_metric.dist_nonneg
  eq_of_dist_eq_zero := absolute_value_metric.eq_of_dist_eq_zero
  dist_triangle := absolute_value_metric.dist_triangle
  dist_comm := absolute_value_metric.dist_comm
  toTopologicalSpace := TopologicalSpaces.RealLine
  isOpen_iff_ballOpen := by
    intro U
    change U ∈ {V : Set R | ∀ x, x ∈ V →
      ∃ a b : R, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ V} ↔ _
    rw [Set.mem_setOf_iff]
    constructor
    · -- An interval about x contains a ball of the smaller endpoint distance.
      intro hU x hx
      obtain ⟨a, b, ⟨hax, hxb⟩, hI⟩ := hU x hx
      refine ⟨min (x - a) (b - x), lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb), ?_⟩
      intro y hy
      rw [Set.mem_setOf_iff] at hy
      have hdist : abs (x - y) < min (x - a) (b - x) := hy
      rw [abs_sub_comm x y, lt_min_iff] at hdist
      apply hI
      apply Set.mem_Ioo_iff.mpr
      have hleft := (abs_lt.mp hdist.1).1
      rw [neg_sub] at hleft
      have hay := lt_sub_iff_add_lt.mp hleft
      rw [sub_add_cancel] at hay
      have hyb := (abs_sub_lt_iff.mp hdist.2).2
      rw [add_sub_cancel] at hyb
      exact ⟨hay, hyb⟩
    · -- The ball of radius r about x is the interval (x - r, x + r).
      intro hU x hx
      obtain ⟨r, hr, hball⟩ := hU x hx
      have hxr := lt_add_of_pos_right x hr
      refine ⟨x - r, x + r, ⟨sub_lt_iff_lt_add.mpr hxr, hxr⟩, ?_⟩
      intro y hy
      apply hball
      apply Set.mem_setOf_iff.mpr
      change abs (x - y) < r
      rw [abs_sub_comm x y]
      exact abs_sub_lt_iff.mpr (Set.mem_Ioo_iff.mp hy)

end Aim
