/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Magma

/-!
# Monoids

A monoid is an associative unital magma (Bourbaki, Algebra I, Chapter I,
§2, no. 1, Definition 2, p. 12). The magmas it is built from are in
`Aim/Algebra/Structures/Magma.lean`.

| Bourbaki | Written `+` | Written `*` | Built from |
|---|---|---|---|
| monoid | `AddMonoid` | `Monoid` | associative magma, unital magma |
| commutative monoid | `AddCommMonoid` | `CommMonoid` | monoid, commutative associative magma |
| commutative monoid with cancellation | `AddCancelCommMonoid` | | commutative monoid, `IsCancellable` |

These names are Bourbaki's and Mathlib's alike, so no `abbrev` is needed.

Each structure extends the ones it is built from. An instance of
`AddCommMonoid X` therefore gives `AddMonoid X`, `AddUnitalMagma X`,
`AddCommAssocMagma X`, `AddAssocMagma X` and `AddCommMagma X` with nothing
more stated, and a lemma stated for any of them applies.

Cancellation is a property beside the ladder, not a rung of it. A lemma
that needs it asks for it next to the structure, for example
`[Add R] [IsAddRightCancel R]`. `AddCancelCommMonoid` is the one bundle
that includes it, because the natural numbers certify against it.

These are the structures the natural numbers certify against. Group and
commutative group are in `Aim/Algebra/Structures/Group.lean`. The natural
numbers are a commutative monoid with cancellation under `+` and a
commutative monoid under `*`. The natural-number contract does not extend
these classes. Each is a certificate proved from the contract, as planned
in `architecture/natural-numbers.md`.

A structure names the two-sided law. `AddMonoid` gets `IsAddIdentity`
through `AddUnitalMagma`, which is `IsZeroAdd` and `IsAddZero` together;
`AddCancelCommMonoid` extends `IsCancellable`, which is `IsAddLeftCancel`
and `IsAddRightCancel` together. A two-sided law has no field of its own,
so a certificate still gives the two sides. In a commutative monoid one
side follows from the other, and a certificate may prove it that way.

`Field` in `Aim/Algebra/Structures/Field.lean` is built from these classes,
through the commutative ring and the commutative group with zero.
-/

namespace Aim

universe u

-- ## Written with `+`

/-- A monoid written with `+`: an associative unital magma. Addition is
associative and `0` is an identity on the left and on the right. -/
class AddMonoid (X : Type u)
    extends AddAssocMagma X, AddUnitalMagma X

/-- A commutative monoid written with `+`. -/
class AddCommMonoid (X : Type u)
    extends AddMonoid X, AddCommAssocMagma X

/-- A commutative monoid written with `+` that is cancellative: a summand
can be cancelled on the left and on the right (`IsCancellable`). No
negation is assumed. -/
class AddCancelCommMonoid (X : Type u)
    extends AddCommMonoid X, IsCancellable X

-- ## Written with `*`

/-- A monoid written with `*`: an associative unital magma. Multiplication
is associative and `1` is an identity on the left and on the right. -/
class Monoid (X : Type u)
    extends AssocMagma X, UnitalMagma X

/-- A commutative monoid written with `*`. -/
class CommMonoid (X : Type u)
    extends Monoid X, CommAssocMagma X

end Aim
