/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricCoordinateSpaces
import Aim.Borrowed.SquareRoot

/-! # Euclidean norm and metric over a complete ordered field

The square root is borrowed: `sqrtNonneg` is in `Aim/Borrowed/SquareRoot.lean`. -/
namespace Aim

universe u

namespace Vector

theorem dot_self_nonneg {F : Type u} [OrderedField F] {n : Nat} (v : Vector F n) : 0 ≤ dot v v := by
  sorry

end Vector

noncomputable def Vector.euclideanNorm {F : Type u} [SetModel F] [CompleteOrderedField F] {n : Nat}
    (v : Vector F n) : F :=
  sqrtNonneg (Vector.dot v v) (Vector.dot_self_nonneg v)

/-- The two properties that specify the principal root used in calculations. -/
theorem Vector.euclideanNorm_spec {F : Type u} [SetModel F] [CompleteOrderedField F] {n : Nat}
    (v : Vector F n) :
    0 ≤ euclideanNorm v ∧ euclideanNorm v * euclideanNorm v = dot v v := by
  exact sqrtNonneg_spec (dot v v) (dot_self_nonneg v)

noncomputable def Vector.euclideanMetric {F : Type u} [SetModel F] [CompleteOrderedField F] (n : Nat) :
    Metric (Vector F n) F where
  dist v w := euclideanNorm (displacement v w)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

/-- Real coordinate space equipped with the Euclidean distance. -/
noncomputable def euclideanSpace (F : Type u) [SetModel F] [CompleteOrderedField F] (n : Nat) :
    BundledMetricSpace F := ⟨Rn F n, Vector.euclideanMetric n⟩

namespace R2

/-- Select Euclidean distance and its open-ball topology with `open scoped Aim.R2`. -/
noncomputable scoped instance euclideanMetricSpace {R : Type u} [SetModel R]
    [CompleteOrderedField R] [SetModel (R2 R)] [SetModel (Set (R2 R))] :
    MetricSpace (R2 R) R :=
  Metric.toMetricSpace (X := R2 R) (euclideanSpace R 2).metric

end R2

theorem euclideanNorm_three_four {F : Type u} [SetModel F] [CompleteOrderedField F] :
    Vector.euclideanNorm (R2.mk (3 : F) 4) = 5 := by sorry

theorem realLine_dist_eq_euclidean_one {F : Type u} [SetModel F] [CompleteOrderedField F] (x y : F) :
    (BundledMetricSpace.realLine F).dist x y =
      (euclideanSpace F 1).dist (R1.mk x) (R1.mk y) := by sorry

end Aim
