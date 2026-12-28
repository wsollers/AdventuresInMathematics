/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# Multiplication

The multiplication of a type `X` is the binary operation that `X` writes
`*`. It is generic: `X` is any type with a `Mul X`, and nothing is asked of
`*`.

To say a law of `*`, say it of `multiplication X`:
`(multiplication X).Associative`, `(multiplication X).IsIdentity 1`.
`Properties.lean` proves that each class of
`Aim/Algebra/Laws/Operation.lean` is such a statement.

The derived lemmas of multiplication are still in
`Aim/Algebra/Theorems/Operation.lean`, `Aim/Algebra/Theorems/Field.lean` and
`Aim/Algebra/Theorems/OrderedField/Multiplication/`.
-/

namespace Aim

universe u

/-- The multiplication of `X`: the binary operation written `*`. -/
def multiplication (X : Type u) [Mul X] : BinaryOperation X :=
    fun a b => a * b

end Aim
