/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Monoid

/-!
# Groups and abelian groups

The nouns for one operation that has inverses. Each is a bundle built on
the bundles of `Aim/Algebra/Structures/Monoid.lean`.

| Noun | Operation and laws |
|---|---|
| group | a monoid in which every element has an inverse, on both sides |
| abelian group | a group whose operation is commutative |

Each noun is written twice, as the monoids are. `AddGroup` is the group
written with `+`, identity `0` and inverse `-a`. `Group` is the group
written with `*`, identity `1` and inverse `a⁻¹`.

| Written with `+` | Written with `*` |
|---|---|
| `AddGroup` | `Group` |
| `AddCommGroup` | `CommGroup` |

A group has the inverse law on both sides as two parents: `IsAddNeg`
(`a + -a = 0`) and `IsNegAdd` (`-a + a = 0`) for `+`, and `IsMulInv`
(`a * a⁻¹ = 1`) and `IsInvMul` (`a⁻¹ * a = 1`) for `*`. In an abelian group
one side follows from the other, and `Aim/Algebra/Theorems/Operation.lean`
gives the instance, so a certificate may prove one side only.

An abelian group extends the group and the commutative monoid. So an
instance of `AddCommGroup X` gives `AddGroup X`, `AddCommMonoid X`,
`AddMonoid X` and `AddSemigroup X` with nothing more stated.

The inverse of a group is asked of every element. This is not the inverse
of a field, `IsMulInvCancel`, which is asked of the nonzero elements only.

Not here:

* Subtraction and division. `a - b` is `a + -b` and is defined for a field
  in `Aim/Algebra/Structures/Field.lean`; no `Sub` or `Div` is defined for a
  group yet.
* An instance that gives a group cancellation. An abelian group has every
  law of `AddCancelCommMonoid`, and `tests/Algebra.lean` builds it with no
  law filled in, but the instance is not declared.

A field is an abelian group under `+`. `Field` is not built from these
classes, so this is an instance, declared in
`Aim/Algebra/Theorems/Field.lean`, where the two laws a field is not given
are proved.

Throughout, `X` is a type with the operations named.
-/

namespace Aim

universe u

-- ## Written with `+`

/-- A group written with `+`: a monoid with a negation that is an inverse on
the right and on the left. -/
class AddGroup (X : Type u)
    extends AddMonoid X, Neg X, IsAddNeg X, IsNegAdd X

/-- An abelian group written with `+`: a group whose addition is
commutative. -/
class AddCommGroup (X : Type u)
    extends AddGroup X, AddCommMonoid X

-- ## Written with `*`

/-- A group written with `*`: a monoid with an inverse on the right and on
the left, for every element. -/
class Group (X : Type u)
    extends Monoid X, Inv X, IsMulInv X, IsInvMul X

/-- An abelian group written with `*`: a group whose multiplication is
commutative. -/
class CommGroup (X : Type u)
    extends Group X, CommMonoid X

end Aim
