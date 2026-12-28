/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The laws that make a structure ordered

"Ordered" is an adjective: an algebraic structure with an order is ordered
when the order is compatible with its operations. These are the two
compatibility laws, stated on bare `+`, `*`, `≤` and `<`, so they apply to an
ordered semiring, ring or field alike.

Each law is stated twice, once with `≤` and once with `<`, because a book
takes one relation as its primitive (`Aim/Algebra/Structures/OrderedFieldPresentations.lean`):

| | with `≤` | with `<` |
|---|---|---|
| `+` | `IsAddLEAddLeft`: `a ≤ b → a + c ≤ b + c` | `IsAddLTAddLeft`: `a < b → a + c < b + c` |
| `*` | `IsMulNonneg`: `0 ≤ a → 0 ≤ b → 0 ≤ a * b` | `IsMulPos`: `0 < a → 0 < b → 0 < a * b` |

The two laws for `+` say the same in a group. The two for `*` say the same
where there are no zero divisors, and not otherwise.

The laws of the order itself (reflexive, transitive, antisymmetric, total)
are in `Aim/OrderTheory/OrderRelations.lean`.

These two classes ask for nothing but the symbols, so a contract can state
them before any structure is certified. The same compatibility stated over
a structure, with Mathlib's names (`IsOrderedAddMonoid`,
`IsOrderedCancelAddMonoid`, `IsStrictOrderedRing`), is in
`Aim/Algebra/Structures/Ordered.lean`; a derived lemma asks for those.

`IsAddLEAddLeft` holds the law `add_le_add_left`: `a ≤ b → a + c ≤ b + c`.
The name is Mathlib's, in which `left` says which summand changes, not the
side the element is added on. Until 15 December 2026 the class was
`IsAddLEAddRight` and its law `add_le_add_right`.
-/

namespace Aim

universe u

/-- Adding the same element on the right preserves `≤`. The law is
Mathlib's `add_le_add_left`. -/
class IsAddLEAddLeft (X : Type u) [Add X] [LE X] : Prop where
  add_le_add_left : ∀ a b : X, a ≤ b → ∀ c : X, a + c ≤ b + c

/-- Adding the same element on the right preserves `<`. The law of
`IsAddLEAddLeft`, stated with `<`. -/
class IsAddLTAddLeft (X : Type u) [Add X] [LT X] : Prop where
    add_lt_add_left : ∀ a b : X, a < b → ∀ c : X, a + c < b + c

/-- The product of two elements `≥ 0` is `≥ 0`. Bourbaki's axiom (OR),
*Algebra* VI §2 no. 1. -/
class IsMulNonneg (X : Type u) [Zero X] [Mul X] [LE X] : Prop where
    mul_nonneg : ∀ a b : X, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

/-- The product of two positive elements is positive. -/
class IsMulPos (X : Type u) [Zero X] [Mul X] [LT X] : Prop where
  mul_pos : ∀ a b : X, 0 < a → 0 < b → 0 < a * b

end Aim
