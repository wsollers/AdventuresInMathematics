import Aim.Analysis.Euclidean.Euclidean

open Aim

variable {F : Type} [CompleteOrderedField F]

example (a : F) (v w : R3 F) (i : Fin 3) :
    (a • v + w) i = a * v i + w i := by rfl

example (v : Rn F 0) : Tuple.maxNorm v = 0 := by rfl

example (a b c : F) : Tuple.mk3 a b c 2 = c := by rfl

example (s : Nat → R2 F) (x : R2 F) :
    Prop := (euclideanSpace F 2).ConvergesTo s x ∧ (maxSpace F 2).IsCauchy s

example (x y : R2 F) :
    letI : MetricSpace (R2 F) F := (euclideanSpace F 2).toMetricSpace
    dist x y = Tuple.euclideanNorm (Tuple.displacement x y) := by rfl

example : TopologicalSpace (R2 F) := by infer_instance
example {I V : Type} [Add V] (f g : I → V) : I → V := by exact f + g
example (x : F) : (R3.i + x • R3.j : R3 F) 2 = R3.i 2 + x * R3.j 2 := by rfl
