/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Addition.AdditionSigns

/-!
# Negation and order

Results for an ordered abelian group, in namespace `Aim`:

    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]
-/

namespace Aim

universe u

/-- Negation reverses non-strict order. -/
lemma neg_le_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a ≤ b) : -b ≤ -a := by
  subtract_both_sides (a) at h
  subtract_both_sides (b) at h
  exact h

/-- Negation reverses non-strict order. -/
lemma neg_le_neg_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b : X) :
    -a ≤ -b ↔ b ≤ a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    add_both_sides (b) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h

/-- Negation reverses strict order. -/
lemma neg_lt_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a < b) : -b < -a := by
  have hlte := le_of_lt h
  have hneg := neg_le_neg hlte
  apply lt_of_le_of_ne (-b) (-a) hneg
  intro heq
  have hnegeq := congrArg (fun t : X => -t) heq
  rw [neg_neg, neg_neg] at hnegeq
  exact (ne_of_lt h) hnegeq.symm

/-- Negation reverses strict order. -/
lemma neg_lt_neg_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b : X) :
    -a < -b ↔ b < a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    add_both_sides (b) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h


/-- A negation is negative exactly when the original element is positive. -/
lemma neg_lt_zero {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    -a < 0 ↔ 0 < a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    exact h

/-- A negation is positive exactly when the original element is negative. -/
lemma neg_pos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    0 < -a ↔ a < 0 := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    exact h

/-- A negation is nonpositive exactly when the original element is nonnegative. -/
lemma neg_nonpos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    -a ≤ 0 ↔ 0 ≤ a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    exact h

/-- A negation is nonnegative exactly when the original element is nonpositive. -/
lemma neg_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    0 ≤ -a ↔ a ≤ 0 := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    exact h

/-- A positive element has a negative negation. -/
corollary neg_neg_of_pos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X}
    (h : 0 < a) : -a < 0 := by
    subtract_both_sides (a) at h
    exact h

/-- A negative element has a positive negation. -/
lemma neg_pos_of_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X}
  (h : a < 0) : 0 < -a := by
  have hpos := neg_pos.mpr h
  exact hpos

/-- A nonnegative element has a nonpositive negation. -/
lemma neg_nonpos_of_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X}
    (h : 0 ≤ a) : -a ≤ 0 := by
  have hadd := add_le_add_left h (-a)
  rw [IsZeroAdd.zero_add, IsAddNegCancel.add_neg_cancel] at hadd
  exact hadd

/-- A nonpositive element has a nonnegative negation. -/
lemma neg_nonneg_of_nonpos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X}
    (h : a ≤ 0) : 0 ≤ -a := by
    subtract_both_sides (a) at h
    exact h

-- ## Moving a negation across `<`

/-- A negation on the left of `<` can be moved to the right.

  ∀ a b : X,  -a < b ↔ -b < a -/
lemma neg_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    -a < b ↔ -b < a := by
  constructor
  . --
    intro h
    subtract_both_sides (b) at h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    add_both_sides (b) at h
    exact h

/-- A negation on the right of `<` can be moved to the left.

  ∀ a b : X,  a < -b ↔ b < -a -/
lemma lt_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a < -b ↔ b < -a := by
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

/-- The negation of a nonnegative element is at most the element: zero sits
between `-a` and `a`.

  ∀ a : X,  0 ≤ a → -a ≤ a -/
lemma neg_le_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X}
    (h : 0 ≤ a) : -a ≤ a := by
  -- The negation of a nonnegative element is nonpositive.
  have hneg : -a ≤ 0 := neg_nonpos_of_nonneg h
  -- Chain `-a ≤ 0` and `0 ≤ a`.
  exact le_trans hneg h

/-- The negation of a positive element is strictly below the element.

  ∀ a : X,  0 < a → -a < a -/
lemma neg_lt_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X}
    (h : 0 < a) : -a < a := by
  have hflip := neg_neg_of_pos h
  have htrans := lt_trans hflip h
  exact htrans

-- ## Moving a negation across `≤` and `<`: the remaining forms

/-- A negation moves across `≤` from the left side to the right side.

  ∀ a b : X,  -a ≤ b ↔ -b ≤ a -/
lemma neg_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    -a ≤ b ↔ -b ≤ a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h
  . --
    intro h
    add_both_sides (b) at h
    subtract_both_sides (a) at h
    exact h

/-- A negation moves across `≤` from the right side to the left side.

  ∀ a b : X,  a ≤ -b ↔ b ≤ -a -/
lemma le_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a ≤ -b ↔ b ≤ -a := by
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

/-- One direction of `neg_le`.

  ∀ a b : X,  -a ≤ b → -b ≤ a -/
lemma neg_le_of_neg_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : -a ≤ b) : -b ≤ a := by
    add_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h

/-- One direction of `le_neg`.

  ∀ a b : X,  a ≤ -b → b ≤ -a -/
lemma le_neg_of_le_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a ≤ -b) : b ≤ -a := by
    add_both_sides (b) at h
    subtract_both_sides (a) at h
    exact h

/-- One direction of `neg_lt`.

  ∀ a b : X,  -a < b → -b < a -/
lemma neg_lt_of_neg_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : -a < b) : -b < a := by
    add_both_sides (a) at h
    subtract_both_sides (b) at h
    exact h

/-- One direction of `lt_neg`.

  ∀ a b : X,  a < -b → b < -a -/
lemma lt_neg_of_lt_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (h : a < -b) : b < -a := by
    subtract_both_sides (a) at h
    add_both_sides (b) at h
    exact h

-- ## An element and its own negation, as equivalences

/-- The negation of an element is at most the element exactly when the element is nonnegative.

  ∀ a : X,  -a ≤ a ↔ 0 ≤ a -/
lemma neg_le_self_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    -a ≤ a ↔ 0 ≤ a := by
  constructor
  . --
    intro h
    rcases le_total 0 a with hpos | hneg
    . exact hpos
    . exact le_trans (neg_nonneg_of_nonpos hneg) h
  . --
    intro h
    have hflip := neg_nonpos_of_nonneg  h
    have htrans := le_trans hflip h
    exact htrans

/-- The negation of an element is strictly below the element exactly when the element is positive.

  ∀ a : X,  -a < a ↔ 0 < a -/
lemma neg_lt_self_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    -a < a ↔ 0 < a := by
  constructor
  . --
    intro h
    rcases lt_trichotomy a 0 with hneg | heq | hpos
    . exact lt_trans (neg_pos_of_neg hneg) h
    . rw [heq] at h
      rw [neg_zero] at h
      exact False.elim (lt_irrefl (0 : X) h)
    . exact hpos
  . --
    intro h
    exact neg_lt_self h


/-- An element is at most its negation exactly when the element is nonpositive.

  ∀ a : X,  a ≤ -a ↔ a ≤ 0 -/
lemma le_neg_self_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    a ≤ -a ↔ a ≤ 0 := by
  constructor
  . --
    intro h
    rcases le_total 0 a with hpos | hneg
    . exact le_trans h (neg_nonpos_of_nonneg hpos)
    . exact hneg
  . --
    intro h
    exact le_trans h (neg_nonneg_of_nonpos h)

/-- An element is strictly below its negation exactly when the element is negative.

  ∀ a : X,  a < -a ↔ a < 0 -/
lemma lt_neg_self_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a : X} :
    a < -a ↔ a < 0 := by
  constructor
  . --
    intro h
    rcases lt_trichotomy a 0 with hneg | heq | hpos
    . exact hneg
    . rw [heq] at h
      rw [neg_zero] at h
      exact False.elim (lt_irrefl (0 : X) h)
    . have ha0 : a < 0 := lt_trans h (neg_neg_of_pos hpos)
      exact False.elim (lt_asymm hpos ha0)
  . --
    intro h
    exact lt_trans h (neg_pos_of_neg h)

-- ## A negation against a sum

/-- `-a` is at most `b` exactly when `b + a` is nonnegative.

  ∀ a b : X,  -a ≤ b ↔ 0 ≤ b + a -/
lemma neg_le_iff_add_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    -a ≤ b ↔ 0 ≤ b + a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    exact h

/-- `-a` is strictly below `b` exactly when `b + a` is positive.

  ∀ a b : X,  -a < b ↔ 0 < b + a -/
lemma neg_lt_iff_pos_add {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    -a < b ↔ 0 < b + a := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact h
  . --
    intro h
    subtract_both_sides (a) at h
    exact h

/-- `a` is strictly below `-b` exactly when `a + b` is negative.

  ∀ a b : X,  a < -b ↔ a + b < 0 -/
lemma lt_neg_iff_add_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X} :
    a < -b ↔ a + b < 0 := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    exact h
  . --
    intro h
    subtract_both_sides (b) at h
    exact h

/-- A negation on the left and a subtracted term on the right both move across `≤`.

  ∀ a b c : X,  -b ≤ a - c ↔ c ≤ a + b -/
lemma neg_le_sub_iff_le_add {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    -b ≤ a - c ↔ c ≤ a + b := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    add_both_sides (c) at h
    exact h
  . --
    intro h
    subtract_both_sides (b) at h
    subtract_both_sides (c) at h
    exact h

/-- A negated term in front of a sum moves across `≤` and loses its sign.

  ∀ a b c : X,  -b + a ≤ c ↔ a ≤ b + c -/
lemma neg_add_le_iff_le_add {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    -b + a ≤ c ↔ a ≤ b + c := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    exact_comm h
  . --
    intro h
    subtract_both_sides (b) at h
    exact_comm h

/-- A negated term in front of a sum on the right moves across `≤` and loses its sign.

  ∀ a b c : X,  b ≤ -a + c ↔ a + b ≤ c -/
lemma le_neg_add_iff_add_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    b ≤ -a + c ↔ a + b ≤ c := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact_comm h
  . --
    intro h
    subtract_both_sides (a) at h
    exact_comm h

/-- A negated term in front of a sum moves across `<` and loses its sign.

  ∀ a b c : X,  -b + a < c ↔ a < b + c -/
lemma neg_add_lt_iff_lt_add {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    -b + a < c ↔ a < b + c := by
  constructor
  . --
    intro h
    add_both_sides (b) at h
    exact_comm h
  . --
    intro h
    subtract_both_sides (b) at h
    exact_comm h

/-- A negated term in front of a sum on the right moves across `<` and loses its sign.

  ∀ a b c : X,  b < -a + c ↔ a + b < c -/
lemma lt_neg_add_iff_add_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X} :
    b < -a + c ↔ a + b < c := by
  constructor
  . --
    intro h
    add_both_sides (a) at h
    exact_comm h
  . --
    intro h
    subtract_both_sides (a) at h
    exact_comm h

end Aim
