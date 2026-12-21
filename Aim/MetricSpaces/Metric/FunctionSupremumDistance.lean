import Aim.Algebra.Structures.Field
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue
import Aim.OrderTheory.Intervals
import Aim.OrderTheory.Bounds.Bounds
import Aim.OrderTheory.Bounds.Completeness
import Aim.SetTheory.Set
import Aim.MetricSpaces.Metric.Metric

/-!
# Supremum distance on bounded functions

Functions have domain `[0, 1]` itself, so values outside the interval do not
affect equality. Completeness supplies the supremum of their pointwise
absolute differences. The existence proof and the five metric axiom proofs
remain learner exercises.
-/

namespace Aim

universe v

/--
The closed unit interval [0,1] as a type of inputs.
-/
def UnitInterval (F : Type v) [SetModel F] [OrderedField F] : Type v :=
  {x : F // x ∈ Set.Icc (0 : F) 1}

/--
Functions on the closed unit interval whose set of absolute values is
bounded above.
-/
def BoundedUnitIntervalFunction (F : Type v) [SetModel F] [OrderedField F] : Type v :=
  {f : UnitInterval F → F //
    BddAbove {d | ∃ x : UnitInterval F, d = abs (f x)}}

/--
The set of pointwise absolute differences of two bounded functions.
-/
def function_distance_values {F : Type v} [SetModel F] [OrderedField F]
    (f g : BoundedUnitIntervalFunction F) : Set F :=
  {d | ∃ x : UnitInterval F, d = abs (f.val x - g.val x)}

/--
The pointwise absolute differences have a least upper bound.
-/
theorem function_distance_values_has_lub {F : Type v} [SetModel F] [CompleteOrderedField F]
    (f g : BoundedUnitIntervalFunction F) :
    ∃ d : F, IsLUB (function_distance_values f g) d := by
  /-
  rw [function_distance_values]
  -/
  unfold function_distance_values
  sorry

/--
Distance between bounded functions on `[0, 1]`, given by the supremum
of their pointwise absolute differences.
-/
noncomputable def function_supremum_distance {F : Type v} [SetModel F] [CompleteOrderedField F]
    (f g : BoundedUnitIntervalFunction F) : F :=
  Classical.choose (function_distance_values_has_lub f g)

/--
The chosen distance is the least upper bound of the absolute differences.
-/
theorem function_supremum_distance_isLUB {F : Type v} [SetModel F] [CompleteOrderedField F]
    (f g : BoundedUnitIntervalFunction F) :
    IsLUB (function_distance_values f g) (function_supremum_distance f g) :=
  Classical.choose_spec (function_distance_values_has_lub f g)

/--
The supremum metric on bounded functions on the closed unit interval.
-/
noncomputable def function_supremum_distance_metric
    {F : Type v} [SetModel F] [CompleteOrderedField F] :
    Metric (BoundedUnitIntervalFunction F) F where
  dist := function_supremum_distance
  dist_self := by
    sorry
  dist_nonneg := by
    sorry
  eq_of_dist_eq_zero := by
    sorry
  dist_triangle := by
      sorry
  dist_comm := by
    sorry

end Aim
