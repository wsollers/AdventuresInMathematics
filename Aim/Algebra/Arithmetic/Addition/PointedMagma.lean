/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Addition.Addition
import Aim.Algebra.Structures.PointedMagmaData

/-!
# The pointed magma (X, 0, +)

For any type `X` with a `0` and a `+`, the tuple `(X, 0, addition X)`: the
carrier, the distinguished element and the law. Nothing is asked of `0` or
of `+`, so this is a pointed magma and no more.

The laws are certificates on the tuple, stated in
`Aim/Algebra/Structures/PointedMagmaData.lean`:

| Certificate | It says, of this tuple |
|---|---|
| `(additivePointedMagma X).IsUnital` | `(addition X).IsIdentity 0` |
| `(additivePointedMagma X).IsMonoid` | `(addition X).Associative`, and the line above |
| `(additivePointedMagma X).IsCommutative` | `(addition X).Commutative` |

Each right-hand side is a law of `addition X`, and `Properties.lean` beside
this file says which class of `+` it is.

A number system defines no tuple of its own. The tuple `(N, 0, +)` of the
natural numbers is `additivePointedMagma N`
(`Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean`).
-/

namespace Aim

universe u

/-- The pointed magma `(X, 0, +)`: the carrier `X`, the distinguished
element `0` and the law `addition X`. -/
def additivePointedMagma (X : Type u) [Zero X] [Add X] : PointedMagmaData :=
    PointedMagmaData.ofTuple ⟨X, 0, addition X⟩

end Aim
