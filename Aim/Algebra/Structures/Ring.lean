/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Structures.Group

/-!
# Commutative rings

The noun the integers will certify against. A commutative ring is

* a commutative semiring, `Aim/Algebra/Structures/Semiring.lean`;
* an abelian group under `+`, `Aim/Algebra/Structures/Group.lean`.

It has no law of its own: a commutative semiring with a negation that is an
inverse for `+`. Its `+` and `0` are reached through the semiring and
through the group, and the two are the same.

The name is Mathlib's. A field is a commutative ring; the instance is in
`Aim/Algebra/Theorems/Field.lean`, after the laws a field is not given.

`a - b` in a ring is `a + -b`, the subtraction of its group. Division is
not defined: a ring has no `a⁻¹`.

The ring that is not commutative is not written: no number system in the
project certifies against it.
-/

namespace Aim

universe u

/-- A commutative ring: a commutative semiring that is an abelian group
under `+`. -/
class CommRing (X : Type u)
    extends CommSemiring X, AddCommGroup X

end Aim
