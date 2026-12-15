/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.CoordinateSpace
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue
import Aim.MetricSpaces.Metric.Metric

/-!
# Distances on vectors: the taxicab distance and the maximum distance

Two examples of metrics on the vectors with `n` entries in an ordered field
`F`. Each is the size of the displacement from one vector to the other:

* the taxicab distance adds the absolute values of the entries;
* the maximum distance takes the largest absolute value of an entry.

The Euclidean distance needs a square root, so a complete ordered field. It
is in `Aim/Analysis/Euclidean/Euclidean.lean`.

Like the rest of `Aim/MetricSpaces/Metric`, this file needs no topological
space and does not import `Aim/Topology`. The metric spaces made from these
metrics are in `Aim/MetricSpaces/Spaces/MetricCoordinateSpaces.lean`.

The five axioms of each metric are open.

Throughout, `F` is an ordered field, `n` is the number of entries, and `v`
and `w` are vectors with `n` entries in `F`.
-/

namespace Aim

universe u

/-- The displacement from `v` to `w`: entry by entry, `w i - v i`. -/
def Vector.displacement {F : Type u} [Field F] {n : Nat} (v w : Vector F n) : Vector F n :=
  fun i => w i - v i

/-- The taxicab norm: the sum of the absolute values of the entries. -/
def Vector.taxicabNorm {F : Type u} [OrderedField F] {n : Nat} (v : Vector F n) : F :=
  finSum fun i => abs (v i)

/-- The maximum norm: the largest absolute value of an entry. The starting
value `0` is also the norm of the vector with no entries. -/
def Vector.maxNorm {F : Type u} [OrderedField F] {n : Nat} (v : Vector F n) : F :=
  Fin.foldr n (fun i acc => max (abs (v i)) acc) 0

/-- The maximum distance on vectors with `n` entries. -/
def Vector.maxMetric {F : Type u} [OrderedField F] (n : Nat) : Metric (Vector F n) F where
  dist v w := maxNorm (displacement v w)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

/-- The taxicab distance on vectors with `n` entries. -/
def Vector.taxicabMetric {F : Type u} [OrderedField F] (n : Nat) : Metric (Vector F n) F where
  dist v w := taxicabNorm (displacement v w)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

end Aim
