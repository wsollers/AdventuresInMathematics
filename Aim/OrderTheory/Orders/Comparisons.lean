/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.TotalOrder

/-!
# Comparisons: the Order Lemmas in One Place

`≤` is a relation on a type. `a ≤ b` is a comparison: a statement about two
elements. This file collects what the comparisons of elements say of each
other, in two tables. No operation is used.

Each line of a table is a lemma that is stated and proved in its own file.
A table adds no mathematics: it puts the lemmas side by side, each under
the name it already has. In a proof, cite the lemma; read the table to find
it.

## Two elements: `Comparisons a b`, in a total order

| Line | Statement |
|---|---|
| `gt_iff_lt` | `a > b ↔ b < a` |
| `ge_iff_le` | `a ≥ b ↔ b ≤ a` |
| `lt_iff_le_and_ne` | `a < b ↔ a ≤ b ∧ a ≠ b` |
| `le_iff_lt_or_eq` | `a ≤ b ↔ a < b ∨ a = b` |
| `le_antisymm_iff` | `a = b ↔ a ≤ b ∧ b ≤ a` |
| `ne_iff_lt_or_gt` | `a ≠ b ↔ a < b ∨ b < a` |
| `not_lt` | `¬ a < b ↔ b ≤ a` |
| `not_le` | `¬ a ≤ b ↔ b < a` |
| `lt_trichotomy` | `a < b ∨ a = b ∨ b < a` |
| `ne_of_lt` | `a < b → a ≠ b` |
| `lt_asymm` | `a < b → ¬ b < a` |
| `ne_of_gt` | `b < a → a ≠ b` |

The first two lines hold by definition. The last four say that exactly one
of `a < b`, `a = b`, `b < a` holds.

## Three elements: `ComparisonChains a b c`, in a preorder

| First link | Second link | Result | Line |
|---|---|---|---|
| `a ≤ b` | `b ≤ c` | `a ≤ c` | `le_trans` |
| `a < b` | `b < c` | `a < c` | `lt_trans` |
| `a < b` | `b ≤ c` | `a < c` | `lt_of_lt_of_le` |
| `a ≤ b` | `b < c` | `a < c` | `lt_of_le_of_lt` |
| `a = b` | `b ≤ c` | `a ≤ c` | `le_of_eq_of_le` |
| `a ≤ b` | `b = c` | `a ≤ c` | `le_of_le_of_eq` |
| `a = b` | `b < c` | `a < c` | `lt_of_eq_of_lt` |
| `a < b` | `b = c` | `a < c` | `lt_of_lt_of_eq` |

The rule: the result is strict if one link is strict, and a link of
equality changes nothing. `calc` follows the same rule.

Throughout, `F` is a type with an order and `a`, `b`, `c` are elements of
`F`.
-/

namespace Aim

universe u

-- ## Two elements

/-- What the six comparisons of two elements `a` and `b` say of each other.
Each field has the name of the lemma that proves it. -/
structure Comparisons {F : Type u} [LE F] [LT F] (a b : F) : Prop where
  /-- `>` is `<` read from the right. -/
  gt_iff_lt : a > b ↔ b < a
  /-- `≥` is `≤` read from the right. -/
  ge_iff_le : a ≥ b ↔ b ≤ a
  /-- Strictly less is: at most, and not equal. -/
  lt_iff_le_and_ne : a < b ↔ a ≤ b ∧ a ≠ b
  /-- At most is: strictly less, or equal. -/
  le_iff_lt_or_eq : a ≤ b ↔ a < b ∨ a = b
  /-- Equal is: at most, in both directions. -/
  le_antisymm_iff : a = b ↔ a ≤ b ∧ b ≤ a
  /-- Not equal is: strictly less, in one direction or the other. -/
  ne_iff_lt_or_gt : a ≠ b ↔ a < b ∨ b < a
  /-- Not strictly less is: at least. -/
  not_lt : ¬ a < b ↔ b ≤ a
  /-- Not at most is: strictly greater. -/
  not_le : ¬ a ≤ b ↔ b < a
  /-- One of the three holds. -/
  lt_trichotomy : a < b ∨ a = b ∨ b < a
  /-- Strictly less and equal do not hold together. -/
  ne_of_lt : a < b → a ≠ b
  /-- Strictly less and strictly greater do not hold together. -/
  lt_asymm : a < b → ¬ b < a
  /-- Strictly greater and equal do not hold together. -/
  ne_of_gt : b < a → a ≠ b

/-- In a total order the comparisons of two elements are tied as
`Comparisons` says.

  ∀ a b : F,  Comparisons a b -/
theorem comparisons {F : Type u} [TotalOrder F] (a b : F) : Comparisons a b where
  gt_iff_lt := by
    exact Iff.rfl
  ge_iff_le := by
    exact Iff.rfl
  lt_iff_le_and_ne := by
    exact Aim.lt_iff_le_and_ne a b
  le_iff_lt_or_eq := by
    exact Aim.le_iff_lt_or_eq a b
  le_antisymm_iff := by
    exact Aim.le_antisymm_iff a b
  ne_iff_lt_or_gt := by
    exact Aim.ne_iff_lt_or_gt
  not_lt := by
    exact Aim.not_lt a b
  not_le := by
    exact Aim.not_le a b
  lt_trichotomy := by
    exact Aim.lt_trichotomy a b
  ne_of_lt := by
    intro hab
    exact Aim.ne_of_lt hab
  lt_asymm := by
    intro hab
    exact Aim.lt_asymm hab
  ne_of_gt := by
    intro hba
    exact Aim.ne_of_gt hba

-- ## Three elements

/-- How two comparisons join into one. The result is strict if one link is
strict. Each field has the name of the lemma that proves it. -/
structure ComparisonChains {F : Type u} [LE F] [LT F] (a b c : F) : Prop where
  /-- At most, then at most: at most. -/
  le_trans : a ≤ b → b ≤ c → a ≤ c
  /-- Strict, then strict: strict. -/
  lt_trans : a < b → b < c → a < c
  /-- Strict, then at most: strict. -/
  lt_of_lt_of_le : a < b → b ≤ c → a < c
  /-- At most, then strict: strict. -/
  lt_of_le_of_lt : a ≤ b → b < c → a < c
  /-- Equal, then at most: at most. -/
  le_of_eq_of_le : a = b → b ≤ c → a ≤ c
  /-- At most, then equal: at most. -/
  le_of_le_of_eq : a ≤ b → b = c → a ≤ c
  /-- Equal, then strict: strict. -/
  lt_of_eq_of_lt : a = b → b < c → a < c
  /-- Strict, then equal: strict. -/
  lt_of_lt_of_eq : a < b → b = c → a < c

/-- In a preorder two comparisons join as `ComparisonChains` says.

  ∀ a b c : F,  ComparisonChains a b c -/
theorem comparisonChains {F : Type u} [Preorder F] (a b c : F) :
    ComparisonChains a b c where
  le_trans := by
    intro hab hbc
    exact Aim.le_trans hab hbc
  lt_trans := by
    intro hab hbc
    exact Aim.lt_trans hab hbc
  lt_of_lt_of_le := by
    intro hab hbc
    exact Aim.lt_of_lt_of_le hab hbc
  lt_of_le_of_lt := by
    intro hab hbc
    exact Aim.lt_of_le_of_lt hab hbc
  le_of_eq_of_le := by
    intro hab hbc
    rw [hab]
    exact hbc
  le_of_le_of_eq := by
    intro hab hbc
    rw [← hbc]
    exact hab
  lt_of_eq_of_lt := by
    intro hab hbc
    exact Aim.lt_of_eq_of_lt hab hbc
  lt_of_lt_of_eq := by
    intro hab hbc
    exact Aim.lt_of_lt_of_eq hab hbc

end Aim
