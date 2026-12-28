/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation

/-!
# Magmas

A magma is a set with one law of composition. The structures here are the
magmas with one or two of the laws: commutative, associative, an identity
element. Each is a bundle of the law classes in
`Aim/Algebra/Laws/Operation.lean`. The monoids are built from them in
`Aim/Algebra/Structures/Monoid.lean`.

The names are Bourbaki's (Algebra I, Chapter I). Where Mathlib's name
differs, an `abbrev` carries it, so both spellings name one class.

| Bourbaki | Where | Written `+` | Written `*` | Mathlib's names |
|---|---|---|---|---|
| magma | §1, no. 1, Definition 1, p. 1 | `Add X` | `Mul X` | the same |
| commutative magma | §1, no. 5, Definition 8, p. 7 | `AddCommMagma` | `CommMagma` | the same |
| associative magma | §1, no. 3, p. 4 | `AddAssocMagma` | `AssocMagma` | `AddSemigroup`, `Semigroup` |
| commutative associative magma | the two together | `AddCommAssocMagma` | `CommAssocMagma` | `AddCommSemigroup`, `CommSemigroup` |
| unital magma | §2, no. 1, Definition 2, p. 12 | `AddUnitalMagma` | `UnitalMagma` | `AddZeroClass`, `MulOneClass` |
| magma with zero | not named there | | `MagmaWithZero` | `MulZeroClass` |

A magma with no law needs no class: `Add X` and `Mul X` are already that.

Each structure extends the ones below it, so a lemma stated for a weak
structure applies to every stronger one with nothing more written. A lemma
asks for the weakest structure that proves it.

A magma with zero is a magma written `*` with an element `0` that absorbs
on both sides: `0 * a = 0` and `a * 0 = 0`. Bourbaki has no name for it; in
Algebra I, Chapter I, `x.0 = 0.x = 0` is formula (10) of the section on
rings, p. 97, derived from the ring axioms. The name here follows
`MonoidWithZero`, Mathlib's name for a monoid with such a zero. It is
written with `*` only: no structure in the project has an absorbing element
for `+`.

A unital magma has an identity element on both sides, as in Bourbaki's
definition. `AddUnitalMagma` extends `IsAddIdentity`, which is `IsZeroAdd`
and `IsAddZero` together.

Everything is declared in `namespace Aim`. `Aim.AddSemigroup` and Mathlib's
`AddSemigroup` are different names, so a file that imports both has no
clash.
-/

namespace Aim

universe u

-- ## Written with `+`

/-- A commutative magma written with `+`: addition is commutative. The
name is Bourbaki's and Mathlib's. -/
class AddCommMagma (X : Type u)
    extends Add X, IsAddComm X

/-- An associative magma written with `+`: addition is associative. -/
class AddAssocMagma (X : Type u)
    extends Add X, IsAddAssoc X

/-- Mathlib's name for `AddAssocMagma`. -/
abbrev AddSemigroup (X : Type u) : Type u :=
    AddAssocMagma X

/-- A commutative associative magma written with `+`. No zero is assumed.
It is the structure of the lemmas that rearrange a sum (`add_left_comm`,
`add_add_add_comm`). -/
class AddCommAssocMagma (X : Type u)
    extends AddAssocMagma X, AddCommMagma X

/-- Mathlib's name for `AddCommAssocMagma`. -/
abbrev AddCommSemigroup (X : Type u) : Type u :=
    AddCommAssocMagma X

/-- A unital magma written with `+`: `0` is an identity element, on the
left and on the right. Addition need not be associative. -/
class AddUnitalMagma (X : Type u)
    extends Add X, Zero X, IsAddIdentity X

/-- Mathlib's name for `AddUnitalMagma`. -/
abbrev AddZeroClass (X : Type u) : Type u :=
    AddUnitalMagma X

-- ## Written with `*`

/-- A commutative magma written with `*`: multiplication is commutative.
The name is Bourbaki's and Mathlib's. -/
class CommMagma (X : Type u)
    extends Mul X, IsMulComm X

/-- An associative magma written with `*`: multiplication is associative. -/
class AssocMagma (X : Type u)
    extends Mul X, IsMulAssoc X

/-- Mathlib's name for `AssocMagma`. -/
abbrev Semigroup (X : Type u) : Type u :=
    AssocMagma X

/-- A commutative associative magma written with `*`. No one is assumed. -/
class CommAssocMagma (X : Type u)
    extends AssocMagma X, CommMagma X

/-- Mathlib's name for `CommAssocMagma`. -/
abbrev CommSemigroup (X : Type u) : Type u :=
    CommAssocMagma X

/-- A unital magma written with `*`: `1` is an identity element, on the
left and on the right. Multiplication need not be associative. -/
class UnitalMagma (X : Type u)
    extends Mul X, One X, IsMulIdentity X

/-- Mathlib's name for `UnitalMagma`. -/
abbrev MulOneClass (X : Type u) : Type u :=
    UnitalMagma X

/-- A magma with zero, written with `*`: `0` is an absorbing element, on
the left and on the right. Multiplication need not be associative, and no
`1` is assumed. -/
class MagmaWithZero (X : Type u)
    extends Mul X, Zero X, IsMulAbsorbing X

/-- Mathlib's name for `MagmaWithZero`. -/
abbrev MulZeroClass (X : Type u) : Type u :=
    MagmaWithZero X

end Aim
