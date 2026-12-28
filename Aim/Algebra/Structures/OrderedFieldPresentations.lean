/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.Field
import Aim.Algebra.Structures.PositiveCone
import Aim.OrderTheory.OrderRelations

/-!
# Three presentations of an ordered field

A book that defines an ordered field adds one primitive to the field and
states its laws for that primitive. The books do not agree on the primitive,
so there are three tuples.

| Class | Tuple | Laws | Book |
|---|---|---|---|
| `OrderedFieldLT` | `(F, +, *, 0, 1, <)` | exactly one of `a < b`, `a = b`, `b < a`; transitivity; `a < b → a + c < b + c`; `0 < a → 0 < b → 0 < a * b` | Rudin, *Principles of Mathematical Analysis*, 1.5 and 1.17 |
| `OrderedFieldLE` | `(F, +, *, 0, 1, ≤)` | a total order; `a ≤ b → a + c ≤ b + c`; `0 ≤ a → 0 ≤ b → 0 ≤ a * b` | Bourbaki, *Algebra* VI §1 no. 1 and §2 no. 1, 2 |
| `OrderedFieldCone` | `(F, +, *, 0, 1, P)` | `P` is closed under `+` and `*`; exactly one of `a ∈ P`, `a = 0`, `-a ∈ P` | Lang, *Algebra* XI §1; Olmsted, *The Real Number System* §202 |

`OrderedField` (`Aim/Algebra/Structures/Field.lean`) is none of the three.
Its order has both `≤` and `<`, with the law that joins them, as Lean's
order classes do. It is the contract the lemmas of the project ask for.

Each presentation defines the relations it does not have, and a certificate
states that the result is an `OrderedField`:

| Presentation | Defines | Certificate |
|---|---|---|
| by `<` | `LEOfLT a b`: `a < b ∨ a = b` | `Aim/Algebra/Theorems/OrderedFieldLT.lean` |
| by `≤` | `LTOfLE a b`: `a ≤ b ∧ a ≠ b` | `Aim/Algebra/Theorems/OrderedFieldLE.lean` |
| by `P` | `ConeLT P a b`: `b - a ∈ P`, and `ConeLE P a b` | `Aim/Algebra/Theorems/PositiveCone.lean`, part 5 |

A type is given one presentation, not two: each certificate declares an
order on the type, and two of them would declare two.
-/

namespace Aim

universe u

-- ## The relation each presentation lacks

/-- The order `≤` defined by a strict order: `a` is at most `b` when `a` is
less than `b` or equal to it.

  LEOfLT a b  :⟺  a < b ∨ a = b -/
def LEOfLT {X : Type u} [LT X] (a b : X) : Prop :=
    a < b ∨ a = b

/-- The strict order `<` defined by an order: `a` is less than `b` when `a`
is at most `b` and not equal to it.

  LTOfLE a b  :⟺  a ≤ b ∧ a ≠ b -/
def LTOfLE {X : Type u} [LE X] (a b : X) : Prop :=
    a ≤ b ∧ a ≠ b

-- ## The three tuples

/-- An ordered field given by `<`: a field with a strict order that is
transitive and trichotomous, in which adding an element preserves `<` and a
product of positive elements is positive.

Rudin states the law for `+` with the element added on the left,
`y < z → x + y < x + z`. Here it is added on the right, as in
`IsAddLEAddLeft`. -/
class OrderedFieldLT (F : Type u)
    extends Field F, LT F, IsLTTrichotomy F, IsLTTrans F,
        IsAddLTAddLeft F, IsMulPos F

/-- An ordered field given by `≤`: a field with a total order in which
adding an element preserves `≤` and a product of elements `≥ 0` is `≥ 0`.

Bourbaki's ordered ring has the same two laws and an order that need not be
total; his ordered field is the totally ordered case. -/
class OrderedFieldLE (F : Type u)
    extends Field F, LE F, IsLERefl F, IsLETrans F, IsLEAntisymm F, IsLETotal F,
        IsAddLEAddLeft F, IsMulNonneg F

/-- An ordered field given by its positive elements: a field with a set `P`
that is a positive cone. Neither `<` nor `≤` is given. -/
class OrderedFieldCone (F : Type u) [SetModel F]
    extends Field F where
    /-- The set of positive elements. -/
    cone : Set F
    /-- The set of positive elements is a positive cone. -/
    isPositiveCone : IsPositiveCone cone

end Aim
