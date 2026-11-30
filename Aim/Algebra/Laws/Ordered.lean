/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The laws that make a structure ordered

"Ordered" is an adjective: an algebraic structure with an order is ordered
when the order is compatible with its operations. These are the two
compatibility laws, stated on bare `+`, `*`, `≤` and `<`, so they apply to an
ordered semiring, ring or field alike.

The laws of the order itself (reflexive, transitive, antisymmetric, total)
are in `Aim/OrderTheory/OrderRelations.lean`.
-/

namespace Aim

universe u

/-- Addition on the right preserves non-strict order. -/
class IsAddLEAddRight (X : Type u) [Add X] [LE X] : Prop where
  add_le_add_right : ∀ a b : X, a ≤ b → ∀ c : X, a + c ≤ b + c

/-- The product of two positive elements is positive. -/
class IsMulPos (X : Type u) [Zero X] [Mul X] [LT X] : Prop where
  mul_pos : ∀ a b : X, 0 < a → 0 < b → 0 < a * b

end Aim
