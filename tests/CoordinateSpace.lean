import Aim.Analysis.Euclidean.Euclidean
import Aim.Algebra.CoordinateSpace.CoordinateSpaceAggregator
import Aim.MetricSpaces.Spaces.MetricBalls

open Aim

variable {F : Type} [CompleteOrderedField F]

example (a : F) (v w : R3 F) (i : Fin 3) :
    (a • v + w) i = a * v i + w i := by rfl

example (v : Rn F 0) : Vector.maxNorm v = 0 := by rfl

example (a b c : F) : Vector.mk3 a b c 2 = c := by rfl

example (x y : R2 F) :
    letI : MetricSpace (R2 F) F := (euclideanSpace F 2).toMetricSpace
    dist x y = Vector.euclideanNorm (Vector.displacement x y) := by rfl

example (x : F) : (R3.i + x • R3.j : R3 F) 2 = R3.i 2 + x * R3.j 2 := by rfl

-- `R2` is a vector space, and the theorems of an abelian group apply to it
example : VectorSpace F (R2 F) := by infer_instance
example (c : F) (v w : R2 F) : c • (v + w) = c • v + c • w := by exact VectorSpace.smul_add c v w
example (v : R2 F) : v + 0 = v := by exact add_zero v
example (v : R2 F) : v - v = 0 := by exact sub_self v
example (a b c d : F) (i : Fin 2) : (R2.mk a b + R2.mk c d) i = R2.mk a b i + R2.mk c d i := by rfl

-- a pair is a metric space: balls and their theorems apply to its points
example (r : F) (h : 0 < r) (x : (maxSpace F 2).carrier) : x ∈ openBall x r := by
  exact center_mem_openBall.mpr h
example (v w : (maxSpace F 2).carrier) :
    dist v w = Vector.maxNorm (Vector.displacement v w) := by rfl
example (v w : (taxicabSpace F 2).carrier) :
    dist v w = Vector.taxicabNorm (Vector.displacement v w) := by rfl
example (v w : (euclideanSpace F 2).carrier) :
    dist v w = Vector.euclideanNorm (Vector.displacement v w) := by rfl
example (v : R2 F) : (euclideanSpace F 2).carrier := by exact v
