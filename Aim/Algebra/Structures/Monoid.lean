/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation

/-!
# Semigroups and monoids

The nouns for one operation. Each is a bundle of the law classes in
`Aim/Algebra/Laws/Operation.lean`: the operation, then its adjectives.

| Noun | Operation and laws |
|---|---|
| semigroup | an associative operation |
| monoid | a semigroup with an identity element, on both sides |
| commutative monoid | a monoid whose operation is commutative |
| commutative monoid with cancellation | a commutative monoid in which a summand can be cancelled, on both sides |

Each noun is written twice, once for an operation written `+` with identity
`0` and once for an operation written `*` with identity `1`. The laws are
stated at a notation, so the bundles are too. `AddMonoid` is the monoid
written with `+`, and `Monoid` is the monoid written with `*`.

A magma is a type with one operation and no laws. It needs no class here:
`Add X` and `Mul X` are already that.

These are the nouns the natural numbers certify against. The nouns with an
inverse, group and abelian group, are in `Aim/Algebra/Structures/Group.lean`. The natural numbers are a commutative monoid with cancellation
under `+` and a commutative monoid under `*`. The natural-number contract
does not extend these classes. Each is a certificate proved from the
contract, as planned in `architecture/natural-numbers.md`.

A monoid has the identity law on both sides as two parents, `IsZeroAdd` and
`IsAddZero`. In a commutative monoid one side follows from the other, and a
certificate may prove it that way.

`Field` in `Aim/Algebra/Structures/Field.lean` is not built from these
classes. It lists its own laws.
-/

namespace Aim

universe u

-- ## Written with `+`

/-- A semigroup written with `+`: addition is associative. -/
class AddSemigroup (X : Type u)
    extends Add X, IsAddAssoc X

/-- A monoid written with `+`: a semigroup with a zero that is an identity
on the left and on the right. -/
class AddMonoid (X : Type u)
    extends AddSemigroup X, Zero X, IsZeroAdd X, IsAddZero X

/-- A commutative monoid written with `+`. -/
class AddCommMonoid (X : Type u)
    extends AddMonoid X, IsAddComm X

/-- A commutative monoid written with `+` in which a summand can be
cancelled on the left and on the right. No negation is assumed. -/
class AddCancelCommMonoid (X : Type u)
    extends AddCommMonoid X, IsAddLeftCancel X, IsAddRightCancel X

-- ## Written with `*`

/-- A semigroup written with `*`: multiplication is associative. -/
class Semigroup (X : Type u)
    extends Mul X, IsMulAssoc X

/-- A monoid written with `*`: a semigroup with a one that is an identity
on the left and on the right. -/
class Monoid (X : Type u)
    extends Semigroup X, One X, IsOneMul X, IsMulOne X

/-- A commutative monoid written with `*`. -/
class CommMonoid (X : Type u)
    extends Monoid X, IsMulComm X

end Aim
