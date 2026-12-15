/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Subtraction.Rules
import Aim.Algebra.Theorems.OrderedField.Subtraction.Negation

/-!
# Subtraction and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

/-- Subtraction detects non-strict order. -/
lemma sub_nonneg {F : Type u} [OrderedField F] {a b : F} :
    0 ≤ a - b ↔ b ≤ a := by
  aim_sub_order

/-- Subtraction detects strict order. -/
lemma sub_pos {F : Type u} [OrderedField F] {a b : F} :
    0 < a - b ↔ b < a := by
  aim_sub_order

/-- A difference is nonpositive exactly when the first element is at most
the second.

  ∀ a b : F,  a - b ≤ 0 ↔ a ≤ b -/
lemma sub_nonpos {F : Type u} [OrderedField F] {a b : F} :
    a - b ≤ 0 ↔ a ≤ b := by
  aim_sub_order

/-- A difference is negative exactly when the first element is strictly
below the second.

  ∀ a b : F,  a - b < 0 ↔ a < b -/
lemma sub_neg {F : Type u} [OrderedField F] {a b : F} :
    a - b < 0 ↔ a < b := by
  aim_sub_order

-- ## Subtracting from both sides, and moving a term across `<`
--
-- Throughout, `F` is an ordered field and `a`, `b`, `c`, `d` are elements
-- of `F`.

/-- Subtracting the same element from both sides preserves `<`.

  ∀ a b c : F,  a < b → a - c < b - c -/
lemma sub_lt_sub_right {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : a - c < b - c := by
  aim_sub_order

/-- Subtracting both sides from the same element reverses `<`.

  ∀ a b c : F,  a < b → c - b < c - a -/
lemma sub_lt_sub_left {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : c - b < c - a := by
  aim_sub_order

/-- Subtracting a larger element from a smaller one gives less than
subtracting a smaller element from a larger one.

  ∀ a b c d : F,  a < b → c < d → a - d < b - c -/
lemma sub_lt_sub {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a < b) (hcd : c < d) : a - d < b - c := by
  calc
    a - d < b - d := sub_lt_sub_right hab d
    _ < b - c := sub_lt_sub_left hcd b

/-- A subtracted term on the right of `<` moves to the left as an added term.

  ∀ a b c : F,  a < c - b ↔ a + b < c -/
lemma lt_sub_iff_add_lt {F : Type u} [OrderedField F] {a b c : F} :
    a < c - b ↔ a + b < c := by
  aim_sub_order

/-- A subtracted term on the left of `<` moves to the right as an added term.

  ∀ a b c : F,  a - c < b ↔ a < b + c -/
lemma sub_lt_iff_lt_add {F : Type u} [OrderedField F] {a b c : F} :
    a - c < b ↔ a < b + c := by
  aim_sub_order

-- ## The same for `≤`: subtracting from both sides, and moving a term
--
-- Added 15 December 2026. The names and the statements are Mathlib's.

/-- Subtracting the same element from both sides preserves `≤`.

  ∀ a b c : F,  a ≤ b → a - c ≤ b - c -/
lemma sub_le_sub_right {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) (c : F) : a - c ≤ b - c := by
  aim_sub_order

/-- Subtracting both sides from the same element reverses `≤`.

  ∀ a b c : F,  a ≤ b → c - b ≤ c - a -/
lemma sub_le_sub_left {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) (c : F) : c - b ≤ c - a := by
  aim_sub_order

/-- Subtracting a larger element from a smaller one gives at most what
subtracting a smaller element from a larger one gives.

  ∀ a b c d : F,  a ≤ b → c ≤ d → a - d ≤ b - c -/
lemma sub_le_sub {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c ≤ d) : a - d ≤ b - c := by
  calc
    a - d ≤ b - d := sub_le_sub_right hab d
    _ ≤ b - c := sub_le_sub_left hcd b

/-- A subtracted term on the right of `≤` moves to the left as an added term.

  ∀ a b c : F,  a ≤ c - b ↔ a + b ≤ c -/
lemma le_sub_iff_add_le {F : Type u} [OrderedField F] {a b c : F} :
    a ≤ c - b ↔ a + b ≤ c := by
  aim_sub_order

/-- A subtracted term on the left of `≤` moves to the right as an added term.

  ∀ a b c : F,  a - c ≤ b ↔ a ≤ b + c -/
lemma sub_le_iff_le_add {F : Type u} [OrderedField F] {a b c : F} :
    a - c ≤ b ↔ a ≤ b + c := by
  aim_sub_order

-- ## Moving a term, with the term written on the left of `+`
--
-- Mathlib tells these four apart from the four above with a prime
-- (`sub_lt_iff_lt_add'`). Here the describing word is `left`, as in
-- `add_eq_iff_eq_sub_left`.

/-- A subtracted term on the right of `≤` moves to the left, where it is
added in front.

  ∀ a b c : F,  b ≤ c - a ↔ a + b ≤ c -/
lemma le_sub_iff_add_le_left {F : Type u} [OrderedField F] {a b c : F} :
    b ≤ c - a ↔ a + b ≤ c := by
  aim_sub_order

/-- A subtracted term on the left of `≤` moves to the right, where it is
added in front.

  ∀ a b c : F,  a - b ≤ c ↔ a ≤ b + c -/
lemma sub_le_iff_le_add_left {F : Type u} [OrderedField F] {a b c : F} :
    a - b ≤ c ↔ a ≤ b + c := by
  aim_sub_order

/-- A subtracted term on the right of `<` moves to the left, where it is
added in front.

  ∀ a b c : F,  b < c - a ↔ a + b < c -/
lemma lt_sub_iff_add_lt_left {F : Type u} [OrderedField F] {a b c : F} :
    b < c - a ↔ a + b < c := by
  aim_sub_order

/-- A subtracted term on the left of `<` moves to the right, where it is
added in front.

  ∀ a b c : F,  a - b < c ↔ a < b + c -/
lemma sub_lt_iff_lt_add_left {F : Type u} [OrderedField F] {a b c : F} :
    a - b < c ↔ a < b + c := by
  aim_sub_order

-- ## Subtracting from both sides, as an equivalence

/-- Subtracting the same element from both sides neither creates nor
destroys `≤`.

  ∀ a b c : F,  a - c ≤ b - c ↔ a ≤ b -/
lemma sub_le_sub_iff_right {F : Type u} [OrderedField F] {a b : F} (c : F) :
    a - c ≤ b - c ↔ a ≤ b := by
  aim_sub_order

/-- Subtracting both sides from the same element reverses `≤`, and nothing
more.

  ∀ a b c : F,  a - b ≤ a - c ↔ c ≤ b -/
lemma sub_le_sub_iff_left {F : Type u} [OrderedField F] (a : F) {b c : F} :
    a - b ≤ a - c ↔ c ≤ b := by
  aim_sub_order

/-- Subtracting the same element from both sides neither creates nor
destroys `<`.

  ∀ a b c : F,  a - c < b - c ↔ a < b -/
lemma sub_lt_sub_iff_right {F : Type u} [OrderedField F] {a b : F} (c : F) :
    a - c < b - c ↔ a < b := by
  aim_sub_order

/-- Subtracting both sides from the same element reverses `<`, and nothing
more.

  ∀ a b c : F,  a - b < a - c ↔ c < b -/
lemma sub_lt_sub_iff_left {F : Type u} [OrderedField F] (a : F) {b c : F} :
    a - b < a - c ↔ c < b := by
  aim_sub_order

/-- Two differences are compared by adding each subtracted term to the
other side.

  ∀ a b c d : F,  a - b ≤ c - d ↔ a + d ≤ c + b -/
lemma sub_le_sub_iff {F : Type u} [OrderedField F] {a b c d : F} :
    a - b ≤ c - d ↔ a + d ≤ c + b := by
  aim_sub_order

-- ## Subtracting a nonnegative or a positive element

/-- Subtracting a nonnegative element does not increase.

  ∀ a b : F,  0 ≤ b → a - b ≤ a -/
lemma sub_le_self {F : Type u} [OrderedField F] (a : F) {b : F}
    (h : 0 ≤ b) : a - b ≤ a := by
  aim_sub_order

/-- Subtracting a positive element decreases. This is the step `a - ε < a`.

  ∀ a b : F,  0 < b → a - b < a -/
lemma sub_lt_self {F : Type u} [OrderedField F] (a : F) {b : F}
    (h : 0 < b) : a - b < a := by
  aim_sub_order

/-- A difference is at most its first term exactly when the subtracted
element is nonnegative.

  ∀ a b : F,  a - b ≤ a ↔ 0 ≤ b -/
lemma sub_le_self_iff {F : Type u} [OrderedField F] (a : F) {b : F} :
    a - b ≤ a ↔ 0 ≤ b := by
  aim_sub_order

/-- A difference is less than its first term exactly when the subtracted
element is positive.

  ∀ a b : F,  a - b < a ↔ 0 < b -/
lemma sub_lt_self_iff {F : Type u} [OrderedField F] (a : F) {b : F} :
    a - b < a ↔ 0 < b := by
  aim_sub_order

-- ## Exchanging the subtracted term with the other side

/-- In `a - b ≤ c` the subtracted term and the right side may change places.

  ∀ a b c : F,  a - b ≤ c ↔ a - c ≤ b -/
lemma sub_le_comm {F : Type u} [OrderedField F] {a b c : F} :
    a - b ≤ c ↔ a - c ≤ b := by
  aim_sub_order

/-- In `a ≤ b - c` the left side and the subtracted term may change places.

  ∀ a b c : F,  a ≤ b - c ↔ c ≤ b - a -/
lemma le_sub_comm {F : Type u} [OrderedField F] {a b c : F} :
    a ≤ b - c ↔ c ≤ b - a := by
  aim_sub_order

/-- In `a - b < c` the subtracted term and the right side may change places.

  ∀ a b c : F,  a - b < c ↔ a - c < b -/
lemma sub_lt_comm {F : Type u} [OrderedField F] {a b c : F} :
    a - b < c ↔ a - c < b := by
  aim_sub_order

/-- In `a < b - c` the left side and the subtracted term may change places.

  ∀ a b c : F,  a < b - c ↔ c < b - a -/
lemma lt_sub_comm {F : Type u} [OrderedField F] {a b c : F} :
    a < b - c ↔ c < b - a := by
  aim_sub_order

end Aim
