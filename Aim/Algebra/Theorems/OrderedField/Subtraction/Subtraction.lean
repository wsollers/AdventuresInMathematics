/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Subtraction.Rules
import Aim.Algebra.Theorems.OrderedField.Subtraction.Negation

/-!
# Subtraction and order

Results for an ordered abelian group, in namespace `Aim`:

    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]
-/

namespace Aim

universe u

/-- Subtraction detects non-strict order. -/
lemma sub_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    0 ≤ a - b ↔ b ≤ a := by
  constructor
  . --
    intro hamb
    add_both_sides b at hamb
    exact hamb
  . --
    intro hba
    subtract_both_sides b at hba
    exact hba

/-- Subtraction detects strict order. -/
lemma sub_pos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    0 < a - b ↔ b < a := by
  constructor
  . --
    intro hamb
    add_both_sides b at hamb
    exact hamb
  . --
    intro hba
    subtract_both_sides b at hba
    exact hba

/-- A difference is nonpositive exactly when the first element is at most
the second.

  ∀ a b : X,  a - b ≤ 0 ↔ a ≤ b -/
lemma sub_nonpos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a - b ≤ 0 ↔ a ≤ b := by
  constructor
  . --
    intro hamb
    add_both_sides b at hamb
    exact hamb
  . --
    intro hba
    subtract_both_sides b at hba
    exact hba

/-- A difference is negative exactly when the first element is strictly
below the second.

  ∀ a b : X,  a - b < 0 ↔ a < b -/
lemma sub_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a - b < 0 ↔ a < b := by
  constructor
  . --
    intro hamb
    add_both_sides b at hamb
    exact hamb
  . --
    intro hba
    subtract_both_sides b at hba
    exact hba

-- ## Subtracting from both sides, and moving a term across `<`
--
-- Throughout, `X` is an ordered abelian group and `a`, `b`, `c`, `d` are elements
-- of `X`.

/-- Subtracting the same element from both sides preserves `<`.

  ∀ a b c : X,  a < b → a - c < b - c -/
lemma sub_lt_sub_right {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a < b) (c : X) : a - c < b - c := by
  add_both_sides (-c) at h
  exact h

/-- Subtracting both sides from the same element reverses `<`.

  ∀ a b c : X,  a < b → c - b < c - a -/
lemma sub_lt_sub_left {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a < b) (c : X) : c - b < c - a := by
  add_both_sides (c) at h
  subtract_both_sides a at h
  subtract_both_sides b at h
  simp only [← IsSubEqAddNeg.sub_eq_add_neg] at h
  exact h

/-- Subtracting a larger element from a smaller one gives less than
subtracting a smaller element from a larger one.

  ∀ a b c d : X,  a < b → c < d → a - d < b - c -/
lemma sub_lt_sub {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X}
    (hab : a < b) (hcd : c < d) : a - d < b - c := by
  subtract_both_sides c at hcd     -- hcd : 0 < d + -c
  subtract_both_sides d at hcd     -- hcd : -d < -c
  have h := add_lt_add hab hcd     -- h : a + -d < b + -c
  exact h

/-- A subtracted term on the right of `<` moves to the left as an added term.

  ∀ a b c : X,  a < c - b ↔ a + b < c -/
lemma lt_sub_iff_add_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a < c - b ↔ a + b < c := by
    constructor
    . --
      intro hacmb
      add_both_sides (b) at hacmb
      exact hacmb
    . --
      intro habc
      subtract_both_sides (b) at habc
      fold_sub at habc
      exact habc

/-- A subtracted term on the left of `<` moves to the right as an added term.

  ∀ a b c : X,  a - c < b ↔ a < b + c -/
lemma sub_lt_iff_lt_add {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a - c < b ↔ a < b + c := by
  constructor
  . --
    intro hamcb
    add_both_sides (c) at hamcb
    exact hamcb
  . --
    intro habc
    subtract_both_sides (c) at habc
    exact habc

-- ## The same for `≤`: subtracting from both sides, and moving a term
--
-- Added 15 December 2026. The names and the statements are Mathlib's.

/-- Subtracting the same element from both sides preserves `≤`.

  ∀ a b c : X,  a ≤ b → a - c ≤ b - c -/
lemma sub_le_sub_right {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a ≤ b) (c : X) : a - c ≤ b - c := by
  subtract_both_sides (c) at h
  exact h


/-- Subtracting both sides from the same element reverses `≤`.

  ∀ a b c : X,  a ≤ b → c - b ≤ c - a -/
lemma sub_le_sub_left {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a ≤ b) (c : X) : c - b ≤ c - a := by
  add_both_sides (c) at h
  subtract_both_sides (a) at h
  subtract_both_sides (b) at h
  exact h

/-- Subtracting a larger element from a smaller one gives at most what
subtracting a smaller element from a larger one gives.

  ∀ a b c d : X,  a ≤ b → c ≤ d → a - d ≤ b - c -/
lemma sub_le_sub {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X}
    (hab : a ≤ b) (hcd : c ≤ d) : a - d ≤ b - c := by
  have hcd := neg_le_neg  hcd
  have hab := add_le_add hab hcd
  exact hab

/-- A subtracted term on the right of `≤` moves to the left as an added term.

  ∀ a b c : X,  a ≤ c - b ↔ a + b ≤ c -/
lemma le_sub_iff_add_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a ≤ c - b ↔ a + b ≤ c := by
  constructor
  . --
    intro hacb
    add_both_sides (b) at hacb
    exact hacb
  . --
    intro habc
    add_both_sides (-b) at habc
    exact habc

/-- A subtracted term on the left of `≤` moves to the right as an added term.

  ∀ a b c : X,  a - c ≤ b ↔ a ≤ b + c -/
lemma sub_le_iff_le_add {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a - c ≤ b ↔ a ≤ b + c := by
  constructor
  . --
    intro hacb
    add_both_sides (c) at hacb
    exact hacb
  . --
    intro hbc
    subtract_both_sides (c) at hbc
    exact hbc

-- ## Moving a term, with the term written on the left of `+`
--
-- A prime tells these four apart from the four above, as in Mathlib
-- (`sub_lt_iff_lt_add'`).

/-- A subtracted term on the right of `≤` moves to the left, where it is
added in front.

  ∀ a b c : X,  b ≤ c - a ↔ a + b ≤ c -/
lemma le_sub_iff_add_le' {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    b ≤ c - a ↔ a + b ≤ c := by
  constructor
  . --
    intro hbca
    add_both_sides (a) at hbca
    exact_comm hbca
  . --
    intro habc
    add_both_sides (-a) at habc
    exact habc

/-- A subtracted term on the left of `≤` moves to the right, where it is
added in front.

  ∀ a b c : X,  a - b ≤ c ↔ a ≤ b + c -/
lemma sub_le_iff_le_add' {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a - b ≤ c ↔ a ≤ b + c := by
  constructor
  . --
    intro hambc
    add_both_sides (b) at hambc
    exact_comm hambc
  . --
    intro habc
    subtract_both_sides (b) at habc
    exact habc

/-- A subtracted term on the right of `<` moves to the left, where it is
added in front.

  ∀ a b c : X,  b < c - a ↔ a + b < c -/
lemma lt_sub_iff_add_lt' {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    b < c - a ↔ a + b < c := by
  constructor
  . --
    intro hbcma
    subtract_both_sides (-a) at hbcma
    exact_comm hbcma
  . --
    intro h
    subtract_both_sides (a) at h
    exact_comm h

/-- A subtracted term on the left of `<` moves to the right, where it is
added in front.

  ∀ a b c : X,  a - b < c ↔ a < b + c -/
lemma sub_lt_iff_lt_add' {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a - b < c ↔ a < b + c := by
  constructor
  . --
    intro hambc
    add_both_sides (b) at hambc
    exact_comm hambc
  . --
    intro habc
    subtract_both_sides (b) at habc
    exact_comm habc

-- ## Subtracting from both sides, as an equivalence

/-- Subtracting the same element from both sides neither creates nor
destroys `≤`.

  ∀ a b c : X,  a - c ≤ b - c ↔ a ≤ b -/
lemma sub_le_sub_iff_right {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} (c : X) :
    a - c ≤ b - c ↔ a ≤ b := by
  constructor
  . --
    intro h
    add_both_sides (c) at h
    exact_comm h
  . --
    intro h
    subtract_both_sides (c) at h
    exact_comm h

/-- Subtracting both sides from the same element reverses `≤`, and nothing
more.

  ∀ a b c : X,  a - b ≤ a - c ↔ c ≤ b -/
lemma sub_le_sub_iff_left {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
    a - b ≤ a - c ↔ c ≤ b := by
  constructor
  . --
    intro h
    have hneg := neg_le_neg h          -- keeps h, adds hneg : -b ≤ -a
    add_both_sides (a) at hneg
    exact hneg
  . --
    intro h
    have hneg := neg_le_neg h
    add_both_sides (a) at hneg
    exact_comm hneg

/-- Subtracting the same element from both sides neither creates nor
destroys `<`.

  ∀ a b c : X,  a - c < b - c ↔ a < b -/
lemma sub_lt_sub_iff_right {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} (c : X) :
    a - c < b - c ↔ a < b := by
  constructor
  . --
    intro h
    add_both_sides (c) at h
    exact h
  . --
    intro h
    subtract_both_sides (c) at h
    exact h

/-- Subtracting both sides from the same element reverses `<`, and nothing
more.

  ∀ a b c : X,  a - b < a - c ↔ c < b -/
lemma sub_lt_sub_iff_left {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
    a - b < a - c ↔ c < b := by
  constructor
  . --
    intro h
    have hneg := neg_lt_neg h
    add_both_sides (a) at hneg
    exact hneg
  . --
    intro h
    have hneg := neg_lt_neg h
    add_both_sides (a) at hneg
    exact_comm hneg

/-- Two differences are compared by adding each subtracted term to the
other side.

  ∀ a b c d : X,  a - b ≤ c - d ↔ a + d ≤ c + b -/
lemma sub_le_sub_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X} :
    a - b ≤ c - d ↔ a + d ≤ c + b := by
  constructor
  . --
    intro h
    add_both_sides (d) at h
    add_both_sides (b) at h
    exact_comm h
  . --
    intro h
    subtract_both_sides (d) at h
    subtract_both_sides (b) at h
    exact_comm h

-- ## Subtracting a nonnegative or a positive element

/-- Subtracting a nonnegative element does not increase.

  ∀ a b : X,  0 ≤ b → a - b ≤ a -/
lemma sub_le_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X}
    (h : 0 ≤ b) : a - b ≤ a := by
    add_both_sides (a) at h
    subtract_both_sides (b) at h
    exact_comm h

/-- Subtracting a positive element decreases. This is the step `a - ε < a`.

  ∀ a b : X,  0 < b → a - b < a -/
lemma sub_lt_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X}
    (h : 0 < b) : a - b < a := by
  subtract_both_sides (b) at h
  add_both_sides (a) at h
  exact_comm h

/-- A difference is at most its first term exactly when the subtracted
element is nonnegative.

  ∀ a b : X,  a - b ≤ a ↔ 0 ≤ b -/
lemma sub_le_self_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a - b ≤ a ↔ 0 ≤ b := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    subtract_both_sides (a) at h
    exact h
  . --
    intro h
    add_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h

/-- A difference is less than its first term exactly when the subtracted
element is positive.

  ∀ a b : X,  a - b < a ↔ 0 < b -/
lemma sub_lt_self_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b : X} :
    a - b < a ↔ 0 < b := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    subtract_both_sides (a) at h
    exact h
  . --
    intro h
    add_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h

-- ## Exchanging the subtracted term with the other side

/-- In `a - b ≤ c` the subtracted term and the right side may change places.

  ∀ a b c : X,  a - b ≤ c ↔ a - c ≤ b -/
lemma sub_le_comm {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a - b ≤ c ↔ a - c ≤ b := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    subtract_both_sides (c) at h
    exact h
  . --
    intro h
    add_both_sides (c) at h
    subtract_both_sides (b) at h
    exact h

/-- In `a ≤ b - c` the left side and the subtracted term may change places.

  ∀ a b c : X,  a ≤ b - c ↔ c ≤ b - a -/
lemma le_sub_comm {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a ≤ b - c ↔ c ≤ b - a := by
  constructor
  . --
    intro h
    add_both_sides (c) at h
    subtract_both_sides (a) at h
    exact h
  . --
    intro h
    add_both_sides (a) at h
    subtract_both_sides (c) at h
    exact h

/-- In `a - b < c` the subtracted term and the right side may change places.

  ∀ a b c : X,  a - b < c ↔ a - c < b -/
lemma sub_lt_comm {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a - b < c ↔ a - c < b := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    subtract_both_sides (c) at h
    exact h
  . --
    intro h
    add_both_sides (c) at h
    subtract_both_sides (b) at h
    exact h

/-- In `a < b - c` the left side and the subtracted term may change places.

  ∀ a b c : X,  a < b - c ↔ c < b - a -/
lemma lt_sub_comm {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    a < b - c ↔ c < b - a := by
  constructor
  . --
    intro h
    add_both_sides (c) at h
    subtract_both_sides (a) at h
    exact h
  . --
    intro h
    add_both_sides (a) at h
    subtract_both_sides (c) at h
    exact h

end Aim
