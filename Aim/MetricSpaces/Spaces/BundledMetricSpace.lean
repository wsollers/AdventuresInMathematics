/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# A metric space as a pair

`BundledMetricSpace F` is the pair `(X, d)` of the books: a set `carrier`
and a metric on it with values in `F`. A space is then one object that can
be written down, and two distances on the same set are two pairs.

"Let `M` be a metric space" is `(M : BundledMetricSpace F)`, and a point of
it is `x : M.carrier`. The carrier of a pair is a metric space in the sense
of the class `MetricSpace` (the instance below), so balls and every theorem
stated for the class apply to it.

A named space is a `def`, not an `abbrev`. Lean looks inside an `abbrev`
before it searches for an instance, so the points of `abbrev S := ⟨X, d⟩`
would have the type `X` and the pair they came from would be forgotten. With
`def`, the type of a point stays `S.carrier` and the instance is found.

Decided by the user on 10 December 2026; the tests are Q99 of
`Aim/Topology/Topology/NOTES.md`.
-/

namespace Aim

universe u v

/-- The pair `(X, d)` with the metric laws stored in `d`. -/
structure BundledMetricSpace (F : Type v) [OrderedField F] where
  carrier : Type u
  metric : Metric carrier F

namespace BundledMetricSpace

variable {F : Type v} [OrderedField F] (M : BundledMetricSpace.{u} F)

abbrev dist := M.metric.dist

/-- The pair as a metric space in the sense of the class. Its topology is
the one the distance gives. -/
@[reducible] def toMetricSpace : MetricSpace M.carrier F where
  dist := M.dist
  dist_self := M.metric.dist_self
  dist_nonneg := M.metric.dist_nonneg
  eq_of_dist_eq_zero := M.metric.eq_of_dist_eq_zero
  dist_triangle := M.metric.dist_triangle
  dist_comm := M.metric.dist_comm

/-- The carrier of a pair is a metric space. -/
instance instMetricSpace : MetricSpace M.carrier F := M.toMetricSpace

/-- The line as a pair: an ordered field with the distance `abs (x - y)`. -/
def realLine (F : Type v) [OrderedField F] : BundledMetricSpace F :=
  ⟨F, absolute_value_metric⟩

end BundledMetricSpace
end Aim
