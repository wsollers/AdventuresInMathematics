/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.MinMax

/-!
# Comparing an Element with a Maximum or a Minimum

When is a maximum or a minimum below, or above, a given element? Each answer
is a statement about the two elements separately, joined by "and" or by "or".

|            | below `c`            | above `c`            |
|------------|----------------------|----------------------|
| `max a b`  | both are below `c`   | one is above `c`     |
| `min a b`  | one is below `c`     | both are above `c`   |

The table holds for `≤` and for `<`. The definitions of `max` and `min` and
their basic laws are in `MinMax.lean`.

Statements to prove. Throughout, `X` is a total order with decidable
comparison and `a`, `b`, `c` are elements of `X`.
-/

namespace Aim

universe u

-- ## Non-strict comparison

/-- A maximum is at most `c` exactly when both elements are.

  ∀ a b c : X,  max a b ≤ c ↔ a ≤ c ∧ b ≤ c -/
lemma max_le_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  sorry

/-- An element is at most a maximum exactly when it is at most one of the two.

  ∀ a b c : X,  a ≤ max b c ↔ a ≤ b ∨ a ≤ c -/
lemma le_max_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    a ≤ max b c ↔ a ≤ b ∨ a ≤ c := by
  sorry

/-- An element is at most a minimum exactly when it is at most both.

  ∀ a b c : X,  c ≤ min a b ↔ c ≤ a ∧ c ≤ b -/
lemma le_min_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    c ≤ min a b ↔ c ≤ a ∧ c ≤ b := by
  sorry

/-- A minimum is at most `a` exactly when one of the two elements is.

  ∀ a b c : X,  min b c ≤ a ↔ b ≤ a ∨ c ≤ a -/
lemma min_le_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    min b c ≤ a ↔ b ≤ a ∨ c ≤ a := by
  sorry

-- ## Strict comparison

/-- Two elements strictly below `a` have their maximum strictly below `a`.

  ∀ a b c : X,  b < a → c < a → max b c < a -/
lemma max_lt {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X}
    (hb : b < a) (hc : c < a) : max b c < a := by
  sorry

/-- A maximum is strictly below `a` exactly when both elements are.

  ∀ a b c : X,  max b c < a ↔ b < a ∧ c < a -/
lemma max_lt_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    max b c < a ↔ b < a ∧ c < a := by
  sorry

/-- An element strictly below the first of two is strictly below their maximum.

  ∀ a b c : X,  a < b → a < max b c -/
lemma lt_max_of_lt_left {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X}
    (h : a < b) : a < max b c := by
  sorry

/-- An element strictly below the second of two is strictly below their maximum.

  ∀ a b c : X,  a < c → a < max b c -/
lemma lt_max_of_lt_right {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X}
    (h : a < c) : a < max b c := by
  sorry

/-- An element is strictly below a maximum exactly when it is strictly below
one of the two.

  ∀ a b c : X,  a < max b c ↔ a < b ∨ a < c -/
lemma lt_max_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    a < max b c ↔ a < b ∨ a < c := by
  sorry

/-- An element strictly below two others is strictly below their minimum.

  ∀ a b c : X,  a < b → a < c → a < min b c -/
lemma lt_min {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X}
    (hb : a < b) (hc : a < c) : a < min b c := by
  sorry

/-- An element is strictly below a minimum exactly when it is strictly below
both.

  ∀ a b c : X,  a < min b c ↔ a < b ∧ a < c -/
lemma lt_min_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    a < min b c ↔ a < b ∧ a < c := by
  sorry

/-- A minimum is strictly below `a` exactly when one of the two elements is.

  ∀ a b c : X,  min b c < a ↔ b < a ∨ c < a -/
lemma min_lt_iff {X : Type u} [TotalOrder X] [LEDecidable X] {a b c : X} :
    min b c < a ↔ b < a ∨ c < a := by
  sorry

end Aim
