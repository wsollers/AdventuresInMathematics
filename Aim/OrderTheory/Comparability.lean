/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.PartialOrder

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
  . -- (⇒) incomparable means neither is at most the other
    intro hinc
    exact hinc
  . -- (⇐) neither is at most the other, so they are incomparable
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
  rw [Comparable]
  have h_le := le_refl a
  left
  exact h_le

/-- Comparability is symmetric.

  ∀ a b : X,  Comparable a b → Comparable b a -/
lemma comparable_symm {X : Type u} [LE X]
  {a b : X} (h : Comparable a b) : Comparable b a := by
  rw [Comparable]
  rw [Comparable] at h
  have hsymm := Or.symm h
  exact hsymm

/-- The two orders of writing a comparability are equivalent.

  ∀ a b : X,  Comparable a b ↔ Comparable b a -/
lemma comparable_comm_iff {X : Type u} [LE X]
  {a b : X} : Comparable a b ↔ Comparable b a := by
  rw [Comparable, Comparable]
  exact Or.comm

/-- In a partial order, two elements are comparable exactly when one of the
three cases of trichotomy holds.

  ∀ a b : X,  Comparable a b ↔ a < b ∨ a = b ∨ b < a -/
proposition comparable_iff_lt_or_eq_or_gt {X : Type u} [PartialOrder X]
  {a b : X} : Comparable a b ↔ a < b ∨ a = b ∨ b < a := by
  --rw [le_of_lt_or_eq]
  constructor
  . -- (⇒) suppose a and b are comparable
    intro h
    rw [Comparable] at h
    rcases h with hab | hba
    . -- case a ≤ b: then a < b or a = b
      have hcases := lt_or_eq_of_le hab
      rw [← or_assoc]
      left
      exact hcases
    . -- case b ≤ a: then b < a or b = a
      have hcases := lt_or_eq_of_le hba
      rcases hcases with hgt | heq
      . -- case b < a: the third alternative
        rw [Or.comm]
        rw [or_assoc]
        right
        left
        exact hgt
      . -- case b = a: the second alternative, turned round
        right
        left
        exact (heq.symm)
  . -- (⇐) suppose a < b or a = b or b < a
    intro h
    rcases h with hlt | hrest
    . -- case a < b: then a ≤ b
      have hab := le_of_lt hlt
      left -- Do a rw [Comparable]
      exact hab
    . -- case a = b or b < a
      rw [Comparable]
      rcases hrest with heq | hgt
      . -- case a = b: then a ≤ b
        have hab := le_of_eq heq
        left
        exact hab
      . -- case b < a: then b ≤ a
        have hba := le_of_lt hgt
        right
        exact hba

-- ## 3. Incomparable elements

/-- Two elements are incomparable if and only if they are not comparable.

  ∀ a b : X,  a ∥ b ↔ ¬ Comparable a b -/
lemma incomparable_iff_not_comparable {X : Type u} [LE X]
  {a b : X} : a ∥ b ↔ ¬ Comparable a b := by
  constructor
  . -- (⇒) incomparable elements are not comparable
    intro h
    rw [Comparable]
    push_neg
    exact h
  . -- (⇐) elements that are not comparable are incomparable
    rw [Comparable]
    intro h
    push_neg at h
    exact h

/-- Two elements are comparable if and only if they are not incomparable
(classical).

  ∀ a b : X,  Comparable a b ↔ ¬ a ∥ b -/
lemma comparable_iff_not_incomparable {X : Type u} [LE X]
  {a b : X} : Comparable a b ↔ ¬ a ∥ b := by

  constructor
  . -- (⇒) a comparable pair is not incomparable
    intro h
    intro hinc
    rw [incomparable_iff_not_comparable] at hinc
    contradiction
  . -- (⇐) by double negation
    rw [incomparable_iff_not_comparable]
    intro h
    exact Classical.not_not.mp h

/-- Any two elements are comparable or incomparable (classical).

  ∀ a b : X,  Comparable a b ∨ a ∥ b -/
lemma comparable_or_incomparable {X : Type u} [LE X]
  (a b : X) : Comparable a b ∨ a ∥ b := by
  rw [incomparable_iff_not_comparable]
  exact Classical.em (Comparable a b)

/-- No element is incomparable with itself.

  ∀ a : X,  ¬ a ∥ a -/
lemma incomparable_irrefl {X : Type u} [LE X] [IsLERefl X]
  (a : X) : ¬ a ∥ a := by
  intro h
  rw [Incomparable] at h
  exact h.1 (IsLERefl.le_refl a)

/-- Incomparability is symmetric.

  ∀ a b : X,  a ∥ b → b ∥ a -/
lemma incomparable_symm {X : Type u} [LE X]
  {a b : X} (h : a ∥ b) : b ∥ a := by
  rw [Incomparable]
  rw [Incomparable] at h
  exact ⟨h.2, h.1⟩

/-- Incomparable elements are different.

  ∀ a b : X,  a ∥ b → a ≠ b -/
lemma Incomparable.ne {X : Type u} [LE X] [IsLERefl X]
  {a b : X} (h : a ∥ b) : a ≠ b := by
  rw [Incomparable] at h
  intro hab
  have hnab := h.1
  have hnba := h.2
  rw [hab] at hnab
  have hbb := le_refl b
  contradiction

-- ## 4. Total orders
--
-- Totality is the statement that every two elements are comparable.

/-- The order is total if and only if every two elements are comparable.

  IsLETotal X ↔ ∀ a b : X, Comparable a b -/
theorem isLETotal_iff_forall_comparable {X : Type u} [LE X] :
  IsLETotal X ↔ ∀ a b : X, Comparable a b := by
  constructor
  . -- (⇒) totality gives one of the two comparisons
    intro htot
    intro a b
    rw [Comparable]
    exact htot.le_total a b
  . -- (⇐) comparability of every pair is totality
    intro h
    exact { le_total := h }

/-- In a total order, every two elements are comparable.

  ∀ a b : X,  Comparable a b -/
corollary comparable_of_total {X : Type u} [LE X] [IsLETotal X]
  (a b : X) : Comparable a b := by
  rw [Comparable]
  exact le_total a b

/-- In a total order, no two elements are incomparable.

  ∀ a b : X,  ¬ a ∥ b -/
corollary not_incomparable_of_total {X : Type u} [LE X] [IsLETotal X]
  (a b : X) : ¬ a ∥ b := by
  intro hc
  rw [Incomparable] at hc
  have hd := le_total a b
  rcases IsLETotal.le_total a b with hab | hba
  · exact hc.1 hab
  · exact hc.2 hba

end Aim
