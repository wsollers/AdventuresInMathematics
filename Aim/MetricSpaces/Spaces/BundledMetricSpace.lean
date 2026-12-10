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

def ConvergesTo (a : Nat → M.carrier) (x : M.carrier) : Prop :=
  ∀ ε : F, 0 < ε → ∃ k : Nat, ∀ j, k ≤ j → M.dist (a j) x < ε

/-- Two limits of the same sequence in the same metric space coincide. -/
theorem convergesTo_unique {F : Type v} [OrderedField F] (M : BundledMetricSpace.{u} F)
    {a : Nat → M.carrier} {x y : M.carrier}
    (hx : M.ConvergesTo a x) (hy : M.ConvergesTo a y) : x = y := by
  sorry

def IsCauchy (a : Nat → M.carrier) : Prop :=
  ∀ ε : F, 0 < ε → ∃ k : Nat, ∀ i j, k ≤ i → k ≤ j → M.dist (a i) (a j) < ε

theorem isCauchy_of_convergesTo {a : Nat → M.carrier} {x : M.carrier}
    (h : M.ConvergesTo a x) : M.IsCauchy a := by
  sorry

abbrev realLine (F : Type v) [OrderedField F] : BundledMetricSpace F :=
  ⟨F, absolute_value_metric⟩

end BundledMetricSpace
end Aim
