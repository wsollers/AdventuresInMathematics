/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Multiplication.Multiplication
import Aim.Algebra.Structures.PointedMagmaData

/-!
# The pointed magma (X, 1, *)

For any type `X` with a `1` and a `*`, the tuple
`(X, 1, multiplication X)`: the carrier, the distinguished element and the
law. Nothing is asked of `1` or of `*`, so this is a pointed magma and no
more. It is the twin of `Aim/Algebra/Arithmetic/Addition/PointedMagma.lean`.

The laws are certificates on the tuple (`IsUnital`, `IsMonoid`,
`IsCommutative`), each a law of `multiplication X`.

The tuple `(N, 1, *)` of the natural numbers is
`multiplicativePointedMagma N`
(`Aim/NumberSystems/NaturalNumbers/Satisfies/CommMonoid.lean`).
-/

namespace Aim

universe u

/-- The pointed magma `(X, 1, *)`: the carrier `X`, the distinguished
element `1` and the law `multiplication X`. -/
def multiplicativePointedMagma (X : Type u) [One X] [Mul X] : PointedMagmaData :=
    PointedMagmaData.ofTuple ⟨X, 1, multiplication X⟩

end Aim
