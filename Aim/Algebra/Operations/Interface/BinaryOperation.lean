/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Binary operations

The operation itself, before any law is asked of it. The laws are in
`Aim/Algebra/Laws/Operation.lean`, and Bourbaki's name for the same object,
law of composition, is in `LawOfComposition.lean` beside this file.

This file imports nothing. The laws, the relations and the number systems
can all import it without depending on each other.
-/

namespace Aim

universe u

/-- A binary operation on `X`: a function that takes two elements of `X`
and gives an element of `X`.

It is an abbreviation, so nothing is wrapped: `fun a b => a + b` already is
a binary operation. -/
abbrev BinaryOperation (X : Type u) : Type u := X → X → X

/-- The addition of `X`: the binary operation written `+`.

An addition on `X` is a binary operation on `X` that is written `+`. Lean's
class `Add X` supplies it; this names it, so that a general law can be said
of it: `(addition X).Associative`. -/
def addition (X : Type u) [Add X] : BinaryOperation X :=
    fun a b => a + b

/-- The multiplication of `X`: the binary operation written `*`. -/
def multiplication (X : Type u) [Mul X] : BinaryOperation X :=
    fun a b => a * b

end Aim
