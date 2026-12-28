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
| commutative group with zero | a commutative monoid with an absorbing zero in which every element other than `0` has an inverse |

Each noun is written twice, as the monoids are. `AddGroup` is the group
written with `+`, identity `0` and inverse `-a`. `Group` is the group
written with `*`, identity `1` and inverse `a⁻¹`.

| Written with `+` | Written with `*` |
|---|---|
| `AddGroup` | `Group` |
| `AddCommGroup` | `CommGroup` |
| | `CommGroupWithZero` |

A group names the two-sided inverse law. `AddGroup` extends `IsAddInverse`,
which is `IsNegAddCancel` (`-a + a = 0`) and `IsAddNegCancel`
(`a + -a = 0`) together. `Group` extends `IsMulInverse`, which is `IsInvMul`
(`a⁻¹ * a = 1`) and `IsMulInv` (`a * a⁻¹ = 1`) together. A two-sided law has
no field of its own, so a certificate still gives the two sides. In an
abelian group one side follows from the other, and
`Aim/Algebra/Theorems/Operation.lean` gives the instance, so a certificate
may prove one side only.

An abelian group extends the group and the commutative monoid. So an
instance of `AddCommGroup X` gives `AddGroup X`, `AddCommMonoid X`,
`AddMonoid X` and `AddSemigroup X` with nothing more stated.

The inverse of a group is asked of every element. This is not the inverse
of a field, `IsMulInvCancel`, which is asked of the nonzero elements only.

Subtraction is defined here, once, for every group written with `+`:
`a - b` is `a + -b`. An abelian group, a ring and a field have no `Sub` of
their own; each has this one through the group it is. A construction of a
number system supplies `-x` and never its own `Sub`.

Not here:

* Division. No `Div` is defined for a group written with `*`; `a / b` is
  defined for a field in `Aim/Algebra/Structures/Field.lean`.
* That an abelian group has cancellation. The instance needs the two
  cancellation laws proved from negation, so it is in
  `Aim/Algebra/Theorems/Group.lean`.

A field is an abelian group under `+`. `Field` is not built from these
classes, so this is an instance, declared with the class in
`Aim/Algebra/Structures/Field.lean`. The two laws a field is not given are
instances proved in `Aim/Algebra/Theorems/Operation.lean`.

Throughout, `X` is a type with the operations named.
-/

namespace Aim

universe u

-- ## Written with `+`

/-- A group written with `+`: a monoid with a negation that is an inverse on
the right and on the left. -/
class AddGroup (X : Type u)
    extends AddMonoid X, Neg X, IsAddInverse X

/-- An abelian group written with `+`: a group whose addition is
commutative. -/
class AddCommGroup (X : Type u)
    extends AddGroup X, AddCommMonoid X

-- ## Subtraction, the derived operation

/-- Subtraction in a group written with `+`, defined as addition of the
negation. -/
instance {X : Type u} [AddGroup X] : Sub X :=
  ⟨fun a b => a + -b⟩

/-- `a - b = a + -b` in a group, by definition. -/
instance {X : Type u} [AddGroup X] : IsSubEqAddNeg X := ⟨fun _ _ => rfl⟩

-- ## Written with `*`

/-- A group written with `*`: a monoid with an inverse on the right and on
the left, for every element. -/
class Group (X : Type u)
    extends Monoid X, Inv X, IsMulInverse X

/-- An abelian group written with `*`: a group whose multiplication is
commutative. -/
class CommGroup (X : Type u)
    extends Group X, CommMonoid X

-- ## Written with `*`, with a zero

/-- A commutative group with zero: a commutative monoid written with `*`,
with a zero that absorbs on both sides, in which every element other than
`0` has an inverse: `a ≠ 0 → a * a⁻¹ = 1`. The elements other than `0` of a
field are the example.

The name is Mathlib's; Bourbaki has no name for it. Mathlib's class asks for
three things more: `0⁻¹ = 0`, `0 ≠ 1`, and a division of its own. None is
asked here. `Field` has no law for `0⁻¹`, and no lemma stated for this
class uses `0 ≠ 1`. A lemma about `a / b` asks for
`[Div X] [IsDivEqMulInv X]` beside this class. -/
class CommGroupWithZero (X : Type u)
    extends CommMonoid X, MagmaWithZero X, Inv X, IsMulInvCancel X

end Aim
