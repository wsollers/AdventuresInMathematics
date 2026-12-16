/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Addition.Addition

/-!
# Signs and sums

The sign of a sum, and what adding a positive element to one side does.

`Addition.lean` adds the same element to both sides of an inequality, and no
sign is involved. Here an element is added to one side only, so its sign is a
hypothesis: `a < a + b` needs `0 < b`.

Results for an ordered commutative monoid with cancellation, in namespace
`Aim`:

    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]

Throughout, `a`, `b` are elements of `X`.
-/

namespace Aim

universe u

-- ## The sign of a sum

/-- The sum of two nonnegative elements is nonnegative.

  ∀ a b : X,  0 ≤ a → 0 ≤ b → 0 ≤ a + b -/
lemma add_nonneg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have hans := add_le_add ha hb
  rw [IsAddZero.add_zero] at hans
  exact hans

/-- The sum of two positive elements is positive.

  ∀ a b : X,  0 < a → 0 < b → 0 < a + b -/
lemma add_pos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
    have hans := add_lt_add ha hb
    rw [IsAddZero.add_zero] at hans
    exact hans

/-- A positive element plus a nonnegative one is positive.

  ∀ a b : X,  0 < a → 0 ≤ b → 0 < a + b -/
lemma add_pos_of_pos_of_nonneg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
    have hans := add_lt_add_of_le_of_lt hb ha
    rw [IsAddZero.add_zero] at hans
    rw [IsAddComm.add_comm]
    exact hans

/-- A nonnegative element plus a positive one is positive.

  ∀ a b : X,  0 ≤ a → 0 < b → 0 < a + b -/
lemma add_pos_of_nonneg_of_pos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have hans := add_lt_add_of_le_of_lt ha hb
  rw [IsAddZero.add_zero] at hans
  exact hans

/-- The sum of two nonpositive elements is nonpositive.

  ∀ a b : X,  a ≤ 0 → b ≤ 0 → a + b ≤ 0 -/
lemma add_nonpos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have hans := add_le_add ha hb
  rw [IsZeroAdd.zero_add] at hans
  exact hans

/-- The sum of two negative elements is negative.

The axiom `a + -a = 0` is `IsAddNegCancel.add_neg_cancel`, a different statement. This
name is Mathlib's for the sign of a sum.

  ∀ a b : X,  a < 0 → b < 0 → a + b < 0 -/
lemma add_neg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  have hans := add_lt_add ha hb
  rw [IsZeroAdd.zero_add] at hans
  exact hans

-- ## Adding a positive element to one side

/-- Adding a positive element on the right makes an element strictly larger.

  ∀ a b : X,  0 < b → a < a + b -/
lemma lt_add_of_pos_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X}
    (h : 0 < b) : a < a + b := by
  have hadd := add_lt_add_right h a
  rw [IsAddZero.add_zero] at hadd
  exact hadd

/-- Adding a positive element on the left makes an element strictly larger.

  ∀ a b : X,  0 < b → a < b + a -/
lemma lt_add_of_pos_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X}
    (h : 0 < b) : a < b + a := by
  have hadd := add_lt_add_left h a
  rw [IsZeroAdd.zero_add] at hadd
  exact hadd

-- ## Adding an element of known sign: the remaining cases

/-- A negative element plus a nonpositive one is negative.

  ∀ a b : X,  a < 0 → b ≤ 0 → a + b < 0 -/
lemma add_neg_of_neg_of_nonpos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : a < 0) (hb : b ≤ 0) : a + b < 0 := by
  add_inequalities ha hb at h
  exact h


/-- A nonpositive element plus a negative one is negative.

  ∀ a b : X,  a ≤ 0 → b < 0 → a + b < 0 -/
lemma add_neg_of_nonpos_of_neg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : a ≤ 0) (hb : b < 0) : a + b < 0 := by
  add_inequalities ha hb at h
  exact h

/-- Adding a nonnegative element on the right does not go below.

  ∀ a b : X,  0 ≤ b → a ≤ a + b -/
lemma le_add_of_nonneg_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : 0 ≤ b) : a ≤ a + b := by
  add_both_sides (a) at h
  exact_comm h


/-- Adding a nonnegative element on the left does not go below.

  ∀ a b : X,  0 ≤ b → a ≤ b + a -/
lemma le_add_of_nonneg_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : 0 ≤ b) : a ≤ b + a := by
  add_both_sides (a) at h
  exact_comm h

/-- Adding a nonpositive element on the right does not go above.

  ∀ a b : X,  b ≤ 0 → a + b ≤ a -/
lemma add_le_of_nonpos_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : b ≤ 0) : a + b ≤ a := by
  add_both_sides (a) at h
  exact_comm h

/-- Adding a nonpositive element on the left does not go above.

  ∀ a b : X,  b ≤ 0 → b + a ≤ a -/
lemma add_le_of_nonpos_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : b ≤ 0) : b + a ≤ a := by
  add_both_sides (a) at h
  exact_comm h

/-- Adding a negative element on the right goes strictly below.

  ∀ a b : X,  b < 0 → a + b < a -/
lemma add_lt_of_neg_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X}
    (h : b < 0) : a + b < a := by
  add_both_sides (a) at h
  exact_comm h

/-- Adding a negative element on the left goes strictly below.

  ∀ a b : X,  b < 0 → b + a < a -/
lemma add_lt_of_neg_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X}
    (h : b < 0) : b + a < a := by
  add_both_sides (a) at h
  exact_comm h

-- ## The same as equivalences

/-- An element is at most itself plus `b` exactly when `b` is nonnegative.

  ∀ a b : X,  a ≤ a + b ↔ 0 ≤ b -/
lemma le_add_iff_nonneg_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a ≤ a + b ↔ 0 ≤ b := by
  constructor
  . --
    intro h
    nth_rw 1 [← IsAddZero.add_zero a] at h
    exact le_of_add_le_add_left h
  . --
    intro h
    add_both_sides (a) at h
    exact_comm h

/-- An element is at most `b` plus itself exactly when `b` is nonnegative.

  ∀ a b : X,  a ≤ b + a ↔ 0 ≤ b -/
lemma le_add_iff_nonneg_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a ≤ b + a ↔ 0 ≤ b := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides a at h
    exact h

/-- An element is strictly below itself plus `b` exactly when `b` is positive.

  ∀ a b : X,  a < a + b ↔ 0 < b -/
lemma lt_add_iff_pos_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a < a + b ↔ 0 < b := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides a at h
    exact_comm h

/-- An element is strictly below `b` plus itself exactly when `b` is positive.

  ∀ a b : X,  a < b + a ↔ 0 < b -/
lemma lt_add_iff_pos_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a < b + a ↔ 0 < b := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides a at h
    exact h

/-- An element plus `b` is at most the element exactly when `b` is nonpositive.

  ∀ a b : X,  a + b ≤ a ↔ b ≤ 0 -/
lemma add_le_iff_nonpos_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a + b ≤ a ↔ b ≤ 0 := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides a at h
    exact_comm h

/-- `a` plus an element is at most the element exactly when `a` is nonpositive.

  ∀ a b : X,  a + b ≤ b ↔ a ≤ 0 -/
lemma add_le_iff_nonpos_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a + b ≤ b ↔ a ≤ 0 := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides b at h
    exact h

/-- `a` plus an element is strictly below the element exactly when `a` is negative.

The statement is Mathlib's, and so is the name: in Mathlib `right` here
names the side of the element that stays, not the side of `a`.

  ∀ a b : X,  a + b < b ↔ a < 0 -/
lemma add_lt_iff_neg_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} (b : X) :
    a + b < b ↔ a < 0 := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides b at h
    exact h


/-- An element plus `b` is strictly below the element exactly when `b` is negative.

  ∀ a b : X,  a + b < a ↔ b < 0 -/
lemma add_lt_iff_neg_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a + b < a ↔ b < 0 := by
  constructor
  . --
    intro h
    cancel_add at h
    exact h
  . --
    intro h
    add_both_sides a at h
    exact_comm h

-- ## A bound, then an element of known sign

/-- A bound from above still holds after a nonnegative element is added on the right.

  ∀ a b c : X,  b ≤ c → 0 ≤ a → b ≤ c + a -/
lemma le_add_of_le_of_nonneg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b ≤ c) (ha : 0 ≤ a) : b ≤ c + a := by
  add_inequalities hbc ha at h
  exact h

/-- A bound from above still holds after a nonnegative element is added on the left.

  ∀ a b c : X,  0 ≤ a → b ≤ c → b ≤ a + c -/
lemma le_add_of_nonneg_of_le {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (ha : 0 ≤ a) (hbc : b ≤ c) : b ≤ a + c := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A strict bound from above still holds after a positive element is added on the right.

  ∀ a b c : X,  b < c → 0 < a → b < c + a -/
lemma lt_add_of_lt_of_pos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b < c) (ha : 0 < a) : b < c + a := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A strict bound from above still holds after a positive element is added on the left.

  ∀ a b c : X,  0 < a → b < c → b < a + c -/
lemma lt_add_of_pos_of_lt {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (ha : 0 < a) (hbc : b < c) : b < a + c := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A strict bound from above still holds after a nonnegative element is added.

  ∀ a b c : X,  b < c → 0 ≤ a → b < c + a -/
lemma lt_add_of_lt_of_nonneg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b < c) (ha : 0 ≤ a) : b < c + a := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A bound from above becomes strict after a positive element is added.

  ∀ a b c : X,  b ≤ c → 0 < a → b < c + a -/
lemma lt_add_of_le_of_pos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b ≤ c) (ha : 0 < a) : b < c + a := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A bound from below still holds after a nonpositive element is added.

  ∀ a b c : X,  b ≤ c → a ≤ 0 → b + a ≤ c -/
lemma add_le_of_le_of_nonpos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b ≤ c) (ha : a ≤ 0) : b + a ≤ c := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A strict bound from below still holds after a nonpositive element is added.

  ∀ a b c : X,  b < c → a ≤ 0 → b + a < c -/
lemma add_lt_of_lt_of_nonpos {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b < c) (ha : a ≤ 0) : b + a < c := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A bound from below becomes strict after a negative element is added.

  ∀ a b c : X,  b ≤ c → a < 0 → b + a < c -/
lemma add_lt_of_le_of_neg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b ≤ c) (ha : a < 0) : b + a < c := by
  add_inequalities hbc ha at h
  exact_comm h

/-- A strict bound from below still holds after a negative element is added.

  ∀ a b c : X,  b < c → a < 0 → b + a < c -/
lemma add_lt_of_lt_of_neg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (hbc : b < c) (ha : a < 0) : b + a < c := by
  add_inequalities hbc ha at h
  exact_comm h

-- ## A sum of nonnegative elements, and three summands

/-- A sum of two nonnegative elements is zero exactly when both are zero.

  ∀ a b : X,  0 ≤ a → 0 ≤ b → (a + b = 0 ↔ a = 0 ∧ b = 0) -/
lemma add_eq_zero_iff_of_nonneg {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hsum
    have h₁ : a ≤ a + b := le_add_of_nonneg_right hb
    have h₂ : b ≤ a + b := le_add_of_nonneg_left ha
    rw [hsum] at h₁ h₂
    exact ⟨le_antisymm h₁ ha, le_antisymm h₂ hb⟩
  · rintro ⟨rfl, rfl⟩
    exact IsAddZero.add_zero 0

/-- Three inequalities add.

  ∀ a b c d e f : X,  a ≤ d → b ≤ e → c ≤ f → a + b + c ≤ d + e + f -/
lemma add_le_add_three {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d e f : X}
    (h₁ : a ≤ d) (h₂ : b ≤ e) (h₃ : c ≤ f) : a + b + c ≤ d + e + f := by
  exact add_le_add (add_le_add h₁ h₂) h₃

end Aim
