/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.CoordinateSpace
import Aim.MetricSpaces.Spaces.BundledMetricSpace
import Aim.Topology.TopologicalSpaces.Product

/-! # Coordinate norms and distances

The same coordinate vectors carry several distances. Select one by passing
its metric bundle; both use the pointwise vector operations. -/

namespace Aim

universe u

variable {F : Type u} {n : Nat}

namespace Tuple

def taxicabNorm [OrderedField F] (v : Tuple F n) : F :=
  finSum fun i => abs (v i)

/-- The initial zero also gives the norm in dimension zero. -/
def maxNorm [OrderedField F] (v : Tuple F n) : F :=
  Fin.foldr n (fun i acc => max (abs (v i)) acc) 0

end Tuple

def Tuple.displacement [Field F] (v w : Tuple F n) : Tuple F n :=
  fun i => w i - v i

def Tuple.maxMetric [OrderedField F] (n : Nat) : Metric (Tuple F n) F where
  dist v w := maxNorm (displacement v w)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

def Tuple.taxicabMetric [OrderedField F] (n : Nat) : Metric (Tuple F n) F where
  dist v w := taxicabNorm (displacement v w)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

abbrev maxSpace (F : Type u) [OrderedField F] (n : Nat) : BundledMetricSpace F :=
  ⟨Tuple F n, Tuple.maxMetric n⟩

abbrev taxicabSpace (F : Type u) [OrderedField F] (n : Nat) : BundledMetricSpace F :=
  ⟨Tuple F n, Tuple.taxicabMetric n⟩

end Aim
