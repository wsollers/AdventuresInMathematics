/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Binary operations

The operation itself, before any law is asked of it. The laws of one
operation are in `Properties.lean` beside this file, and Bourbaki's name for
the same object, law of composition, is in `LawOfComposition.lean`.

No particular operation is defined here. `addition X` and `multiplication X`
are in `Aim/Algebra/Arithmetic/`.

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

end Aim
