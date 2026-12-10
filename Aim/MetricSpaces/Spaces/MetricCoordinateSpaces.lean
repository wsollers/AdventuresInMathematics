/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Metric.CoordinateDistances
import Aim.MetricSpaces.Spaces.BundledMetricSpace

/-!
# Vectors as metric spaces

The same vectors carry several distances. Each named space below is the
vectors with `n` entries together with one of them, as a pair
(`BundledMetricSpace`). A point of `maxSpace F n` is
`v : (maxSpace F n).carrier`, and a vector is accepted where a point is
wanted. The metrics are in
`Aim/MetricSpaces/Metric/CoordinateDistances.lean`; the Euclidean one is in
`Aim/Analysis/Euclidean/Euclidean.lean`.
-/

namespace Aim

universe u

/-- The vectors with `n` entries, with the maximum distance. -/
def maxSpace (F : Type u) [OrderedField F] (n : Nat) : BundledMetricSpace F :=
  ⟨Vector F n, Vector.maxMetric n⟩

/-- The vectors with `n` entries, with the taxicab distance. -/
def taxicabSpace (F : Type u) [OrderedField F] (n : Nat) : BundledMetricSpace F :=
  ⟨Vector F n, Vector.taxicabMetric n⟩

end Aim
