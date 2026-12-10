/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-! # A carrier together with a chosen metric -/

namespace Aim

universe u v

/-- The pair `(X, d)` with the metric laws stored in `d`. -/
structure BundledMetricSpace (F : Type v) [OrderedField F] where
  carrier : Type u
  metric : Metric carrier F

namespace BundledMetricSpace

variable {F : Type v} [OrderedField F] (M : BundledMetricSpace.{u} F)

abbrev dist := M.metric.dist

/-- Install locally to use the typeclass-based metric space API. -/
def toMetricSpace : MetricSpace M.carrier F where
  dist := M.dist
  dist_self := M.metric.dist_self
  dist_nonneg := M.metric.dist_nonneg
  eq_of_dist_eq_zero := M.metric.eq_of_dist_eq_zero
  dist_triangle := M.metric.dist_triangle
  dist_comm := M.metric.dist_comm

abbrev realLine (F : Type v) [OrderedField F] : BundledMetricSpace F :=
  ⟨F, absolute_value_metric⟩

end BundledMetricSpace
end Aim
