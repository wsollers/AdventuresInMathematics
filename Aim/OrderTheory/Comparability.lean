/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.PartialOrder

/-!
# Comparable and Incomparable Elements

Two elements are comparable when one is at most the other, and incomparable
when neither is. In a total order every two elements are comparable; in a
partial order they need not be.

Both notions need only a relation `≤` on the type `X`. A theorem that needs a
law of order says which one. Nothing here needs the general theory of
relations: `≤` is used as it is stated in `OrderRelations.lean`.

Comparability is reflexive and symmetric. It is not transitive: under
inclusion `{a}` and `{a, b}` are comparable, `{a, b}` and `{b}` are
comparable, and `{a}` and `{b}` are not when `a ≠ b`.

Statements are exercises for the learner, ordered by dependency. Those marked
classical need the law of the excluded middle.

Source: Davey and Priestley, *Introduction to Lattices and Order*, 1.2
(p. 2), where non-comparability is written `x ∥ y`, and 1.3 (p. 3).
-/

namespace Aim

universe u

-- # Part 1. Definitions

/-- `a` and `b` are comparable: one of them is at most the other.

  Comparable a b  :⟺  a ≤ b ∨ b ≤ a -/
def Comparable {X : Type u} [LE X] (a b : X) : Prop :=
  a ≤ b ∨ b ≤ a

/-- `a` and `b` are incomparable: neither is at most the other.

  Incomparable a b  :⟺  ¬ a ≤ b ∧ ¬ b ≤ a -/
def Incomparable {X : Type u} [LE X] (a b : X) : Prop :=
  ¬ a ≤ b ∧ ¬ b ≤ a

/-- `a ∥ b` says that `a` and `b` are incomparable. -/
scoped infix:50 " ∥ " => Incomparable

-- # Part 2. Theorems

-- ## 1. The definitions, by name

/-- Two elements are comparable if and only if one is at most the other.

  ∀ a b : X,  Comparable a b ↔ a ≤ b ∨ b ≤ a -/
lemma comparable_iff {X : Type u} [LE X]
  {a b : X} : Comparable a b ↔ a ≤ b ∨ b ≤ a := by
  rfl

/-- Two elements are incomparable if and only if neither is at most the other.

  ∀ a b : X,  a ∥ b ↔ ¬ a ≤ b ∧ ¬ b ≤ a -/
lemma incomparable_iff {X : Type u} [LE X]
  {a b : X} : a ∥ b ↔ ¬ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  . --
    intro hinc
    exact hinc
  . --
    intro hinc
    exact hinc

-- ## 2. Comparable elements

/-- If `a ≤ b` then `a` and `b` are comparable.

  ∀ a b : X,  a ≤ b → Comparable a b -/
lemma comparable_of_le {X : Type u} [LE X]
  {a b : X} (h : a ≤ b) : Comparable a b := by
  rw [Comparable]
  left
  exact h

/-- If `b ≤ a` then `a` and `b` are comparable.

  ∀ a b : X,  b ≤ a → Comparable a b -/
lemma comparable_of_ge {X : Type u} [LE X]
  {a b : X} (h : b ≤ a) : Comparable a b := by
  rw [Comparable]
  right
  exact h

/-- If `a < b` then `a` and `b` are comparable.

  ∀ a b : X,  a < b → Comparable a b -/
lemma comparable_of_lt {X : Type u} [Preorder X]
  {a b : X} (h : a < b) : Comparable a b := by
  rw [Comparable]
  left
  have hlt := le_of_lt h
  exact hlt

/-- Every element is comparable with itself.

  ∀ a : X,  Comparable a a -/
lemma comparable_refl {X : Type u} [LE X] [IsLERefl X]
  (a : X) : Comparable a a := by
  sorry

/-- Comparability is symmetric.

  ∀ a b : X,  Comparable a b → Comparable b a -/
lemma comparable_symm {X : Type u} [LE X]
  {a b : X} (h : Comparable a b) : Comparable b a := by
  sorry

/-- The two orders of writing a comparability are equivalent.

  ∀ a b : X,  Comparable a b ↔ Comparable b a -/
lemma comparable_comm_iff {X : Type u} [LE X]
  {a b : X} : Comparable a b ↔ Comparable b a := by
  sorry

/-- In a partial order, two elements are comparable exactly when one of the
three cases of trichotomy holds.

  ∀ a b : X,  Comparable a b ↔ a < b ∨ a = b ∨ b < a -/
proposition comparable_iff_lt_or_eq_or_gt {X : Type u} [PartialOrder X]
  {a b : X} : Comparable a b ↔ a < b ∨ a = b ∨ b < a := by
  sorry

-- ## 3. Incomparable elements

/-- Two elements are incomparable if and only if they are not comparable.

  ∀ a b : X,  a ∥ b ↔ ¬ Comparable a b -/
lemma incomparable_iff_not_comparable {X : Type u} [LE X]
  {a b : X} : a ∥ b ↔ ¬ Comparable a b := by
  sorry

/-- Two elements are comparable if and only if they are not incomparable
(classical).

  ∀ a b : X,  Comparable a b ↔ ¬ a ∥ b -/
lemma comparable_iff_not_incomparable {X : Type u} [LE X]
  {a b : X} : Comparable a b ↔ ¬ a ∥ b := by
  sorry

/-- Any two elements are comparable or incomparable (classical).

  ∀ a b : X,  Comparable a b ∨ a ∥ b -/
lemma comparable_or_incomparable {X : Type u} [LE X]
  (a b : X) : Comparable a b ∨ a ∥ b := by
  sorry

/-- No element is incomparable with itself.

  ∀ a : X,  ¬ a ∥ a -/
lemma incomparable_irrefl {X : Type u} [LE X] [IsLERefl X]
  (a : X) : ¬ a ∥ a := by
  sorry

/-- Incomparability is symmetric.

  ∀ a b : X,  a ∥ b → b ∥ a -/
lemma incomparable_symm {X : Type u} [LE X]
  {a b : X} (h : a ∥ b) : b ∥ a := by
  sorry

/-- Incomparable elements are different.

  ∀ a b : X,  a ∥ b → a ≠ b -/
lemma Incomparable.ne {X : Type u} [LE X] [IsLERefl X]
  {a b : X} (h : a ∥ b) : a ≠ b := by
  sorry

-- ## 4. Total orders
--
-- Totality is the statement that every two elements are comparable.

/-- The order is total if and only if every two elements are comparable.

  IsLETotal X ↔ ∀ a b : X, Comparable a b -/
theorem isLETotal_iff_forall_comparable {X : Type u} [LE X] :
  IsLETotal X ↔ ∀ a b : X, Comparable a b := by
  sorry

/-- In a total order, every two elements are comparable.

  ∀ a b : X,  Comparable a b -/
corollary comparable_of_total {X : Type u} [LE X] [IsLETotal X]
  (a b : X) : Comparable a b := by
  sorry

/-- In a total order, no two elements are incomparable.

  ∀ a b : X,  ¬ a ∥ b -/
corollary not_incomparable_of_total {X : Type u} [LE X] [IsLETotal X]
  (a b : X) : ¬ a ∥ b := by
  sorry

end Aim
