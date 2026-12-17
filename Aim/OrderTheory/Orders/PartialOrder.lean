/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.Preorder

/-!
# Partial Orders

A partial order extends a preorder with antisymmetry. Strict comparison is
inherited from Preorder. It requires neither totality, decidability, nor
existence of bounds. Named lemmas use only the individual laws they need.
-/

namespace Aim

universe u

/-- A reflexive, transitive, antisymmetric non-strict order. -/
class PartialOrder (X : Type u)
    extends Preorder X, IsLEAntisymm X

/-- Equality is equivalent to non-strict comparison in both directions. -/
lemma le_antisymm_iff {F : Type u} [LE F] [IsLERefl F] [IsLEAntisymm F] (a b : F) :
    a = b ↔ a ≤ b ∧ b ≤ a := by
  constructor
  . -- (⇒) equal elements are at most each other
    intro he
    rw [he]
    constructor
    . exact le_refl b
    . exact le_refl b
  . -- (⇐) antisymmetry
    intro h
    exact le_antisymm h.1 h.2

-- Strict comparison and inequality of elements

/-- A non-strict inequality between unequal elements is strict. -/
lemma lt_of_le_of_ne {F : Type u} [PartialOrder F] (a b : F) :
  a ≤ b → a ≠ b → a < b := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  intro hab
  intro hne
  constructor
  . -- a ≤ b is the first hypothesis
    exact hab
  . -- ¬ b ≤ a: otherwise antisymmetry gives a = b
    intro hba
    have heq := le_antisymm hab hba
    exact hne heq

/-- Non-strict order is strict order or equality. -/
lemma le_iff_lt_or_eq {F : Type u} [PartialOrder F] (a b : F) :
    a ≤ b ↔ a < b ∨ a = b := by
  classical
  constructor
  · intro h
    by_cases heq : a = b
    · right
      exact heq
    · left
      exact lt_of_le_of_ne a b h heq
  · intro h
    cases h with
    | inl hlt =>
      exact le_of_lt hlt
    | inr heq =>
      rw [heq]
      exact le_refl b

/-- A non-strict inequality is either strict or equality. -/
corollary lt_or_eq_of_le {F : Type u} [PartialOrder F] {a b : F}
    (h : a ≤ b) : a < b ∨ a = b := by
  exact (le_iff_lt_or_eq a b).mp h

/-- The same split with the equality named first. Statement to prove.

  ∀ a b : F,  a ≤ b → a = b ∨ a < b -/
lemma eq_or_lt_of_le {F : Type u} [PartialOrder F] {a b : F}
    (h : a ≤ b) : a = b ∨ a < b := by
  exact Or.symm (lt_or_eq_of_le h)

/-- Strict order is non-strict order between unequal elements. -/
lemma lt_iff_le_and_ne {F : Type u} [PartialOrder F] (a b : F) :
    a < b ↔ a ≤ b ∧ a ≠ b := by
  constructor
  . -- (⇒) a < b gives a ≤ b and a ≠ b
    intro h
    constructor
    . exact le_of_lt h
    . exact ne_of_lt h
  . -- (⇐) a ≤ b and a ≠ b give a < b
    intro h
    exact lt_of_le_of_ne a b h.1 h.2

end Aim
