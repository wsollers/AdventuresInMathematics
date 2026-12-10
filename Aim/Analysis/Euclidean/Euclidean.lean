/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.Tuples

/-! # Euclidean norm and metric over a complete ordered field -/
namespace Aim

universe u
variable {F : Type u} {n : Nat}

namespace Tuple

theorem dot_self_nonneg [OrderedField F] (v : Tuple F n) : 0 ≤ dot v v := by
  sorry

end Tuple

/-- Existence of the principal square root in a complete ordered field. -/
theorem exists_nonneg_square_root [CompleteOrderedField F] (a : F) (ha : 0 ≤ a) :
    ∃ r : F, 0 ≤ r ∧ r * r = a := by
  sorry

/-- The principal root of a nonnegative scalar. -/
noncomputable def sqrtNonneg [CompleteOrderedField F] (a : F) (ha : 0 ≤ a) : F :=
  Classical.choose (exists_nonneg_square_root a ha)

noncomputable def Tuple.euclideanNorm [CompleteOrderedField F] (v : Tuple F n) : F :=
  sqrtNonneg (Tuple.dot v v) (Tuple.dot_self_nonneg v)

/-- The two properties that specify the principal root used in calculations. -/
theorem Tuple.euclideanNorm_spec [CompleteOrderedField F] (v : Tuple F n) :
    0 ≤ euclideanNorm v ∧ euclideanNorm v * euclideanNorm v = dot v v := by
  exact Classical.choose_spec (exists_nonneg_square_root (dot v v) (dot_self_nonneg v))

noncomputable def Tuple.euclideanMetric [CompleteOrderedField F] (n : Nat) : Metric (Tuple F n) F where
  dist v w := euclideanNorm (displacement v w)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

/-- Real coordinate space equipped with the Euclidean distance. -/
noncomputable abbrev euclideanSpace (F : Type u) [CompleteOrderedField F] (n : Nat) :
    BundledMetricSpace F := ⟨Rn F n, Tuple.euclideanMetric n⟩

theorem euclideanNorm_three_four [CompleteOrderedField F] :
    Tuple.euclideanNorm (R2.mk (3 : F) 4) = 5 := by sorry

theorem realLine_dist_eq_euclidean_one [CompleteOrderedField F] (x y : F) :
    (BundledMetricSpace.realLine F).dist x y =
      (euclideanSpace F 1).dist (R1.mk x) (R1.mk y) := by sorry

theorem euclidean_isOpen_iff_product [CompleteOrderedField F] (U : Set (Rn F n)) :
    (euclideanSpace F n).toMetricSpace.toTopologicalSpace.IsOpen U ↔
      TopologicalSpace.IsOpen U := by sorry

end Aim
