/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# Addition

The addition of a type `X` is the binary operation that `X` writes `+`. It
is generic: `X` is any type with an `Add X`, and nothing is asked of `+`.

A law of composition is stated once, for any operation `op`, in
`Aim/Algebra/Operations/` and `Aim/Algebra/Elements/`. To say a law of `+`,
say it of `addition X`: `(addition X).Associative`,
`(addition X).IsIdentity 0`. `Properties.lean` proves that each class of
`Aim/Algebra/Laws/Operation.lean` is such a statement.

A number system does not define `addition`. It supplies `+`, and its
certificate proves which laws `addition N` has. For the natural numbers that
is `Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean`.
-/

namespace Aim

universe u

/-- The addition of `X`: the binary operation written `+`.

An addition on `X` is a binary operation on `X` that is written `+`. Lean's
class `Add X` supplies it; this names it, so that a general law can be said
of it: `(addition X).Associative`. -/
def addition (X : Type u) [Add X] : BinaryOperation X :=
    fun a b => a + b

end Aim
