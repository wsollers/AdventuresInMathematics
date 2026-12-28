/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Division.Halves

/-!
# Absolute value

Statements about `abs`, which is defined in `AbsoluteValue.lean` by
`abs x = max x (-x)` for a group with a linear order.

Each statement asks for the structure it works over.

| Statements | It asks for |
|---|---|
| those of `abs` with `+`, `-x`, `a - b` and the order: 45, with the two of `Rules.lean` | an ordered abelian group, `[AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]` |
| those with a product or with `1`: `abs_mul`, `abs_one`, `abs_mul_abs_self`, `abs_mul_self`, `abs_le_iff_mul_self_le`, `abs_lt_iff_mul_self_lt`, `abs_le_one_iff_mul_self_le_one` | a strictly ordered commutative ring, `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` |
| `abs_inv`, `abs_div`, `eq_of_abs_sub_le_all` | an ordered field, `[OrderedField F]` |

`eq_of_abs_sub_le_all` is false in the integers: `|1 - 0| ≤ ε` for every
integer `ε > 0`. It needs an element strictly between `0` and `|x - y|`,
which an ordered field has. `eq_of_forall_pos_abs_sub_lt`, with `<`, holds
in every ordered group.

Until 27 December 2026 every statement asked for an ordered field. The
fifteen that are proved compile unchanged for the ordered group.

Each statement is given in English and in quantified form in its docstring.
Some proofs remain open as learner exercises.

The statements are in order of dependence: each one comes after the
statements its usual proof uses, because a proof can use only what stands
above it. Move a statement if its proof turns out to need something else.

`|x|` denotes `abs x`. There is no `|x|` notation in Lean yet.
-/

namespace Aim

universe u

-- ## Definition and evaluation
--
-- These come first so that the proofs below can use them to open up `abs`.

/-- `abs` is defined through `max`. -/
theorem abs_eq_max_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) :
    abs x = max x (-x) := by
  rfl

/-- Absolute value is the negation when the element is at most its negation. -/
theorem abs_eq_neg_of_le_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X)
    (h : x ≤ -x) : abs x = -x := by
  show (if x ≤ -x then -x else x) = -x
  exact if_pos h

/-- Absolute value is the element when it is not at most its negation. -/
theorem abs_eq_self_of_not_le_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X)
    (h : ¬ x ≤ -x) : abs x = x := by
  show (if x ≤ -x then -x else x) = x
  exact if_neg h

-- ## Comparison with the element

/-- Every element is at most its absolute value.

  ∀ x : X,  x ≤ |x| -/
lemma le_abs_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) :
    x ≤ abs x := by
  exact le_max_left x (-x)

/-- The negation of every element is at most its absolute value.

  ∀ x : X,  -x ≤ |x|

The name is Mathlib's. Its twin `le_abs_self` ends in `_self`; this one
does not. -/
lemma neg_le_abs {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) :
    -x ≤ abs x := by
  exact le_max_right x (-x)

-- ## Sign and value

/-- The absolute value of a non-negative element is the element itself.

  ∀ x : X,  0 ≤ x → |x| = x -/
lemma abs_of_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X}
    (h : 0 ≤ x) : abs x = x := by
  rw [abs]
  apply max_eq_left
  have hneg := neg_nonpos_of_nonneg h
  have htrans := le_trans hneg h
  exact htrans

/-- The absolute value of a negative element is its negation.

  ∀ x : X,  x < 0 → |x| = -x -/
lemma abs_of_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X}
    (h : x < 0) : abs x = -x := by
  sorry

/-- The absolute value of a positive element is positive.

  ∀ x : X,  0 < x → 0 < |x| -/
lemma abs_pos_of_pos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X}
    (h : 0 < x) : 0 < abs x := by
  sorry

/-- The absolute value of a negative element is positive.

  ∀ x : X,  x < 0 → 0 < |x| -/
lemma abs_pos_of_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X}
    (h : x < 0) : 0 < abs x := by
  sorry

/-- The absolute value of zero is zero.

  |0| = 0 -/
theorem abs_zero {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] :
    abs (0 : X) = 0 := by
  rw [abs]
  apply max_eq_left
  rw [neg_zero]
  exact le_refl (0 : X)

/-- The absolute value of every element is non-negative.

  ∀ x : X,  0 ≤ |x| -/
proposition abs_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) :
    0 ≤ abs x := by
  by_cases hpos : 0 ≤ x
  . -- nonnegative case
    have hneg : -x ≤ 0 := neg_nonpos_of_nonneg hpos
    have hle : -x ≤ x := le_trans hneg hpos
    unfold abs
    rw [max_eq_left hle]
    exact hpos
  . -- negative case
    have hx : x < 0 := lt_of_not_ge hpos
    have hnx : 0 < -x := by aim_sub_order
    have hle : x ≤ -x := le_trans (le_of_lt hx) (le_of_lt hnx)
    unfold abs
    rw [max_eq_right hle]
    exact le_of_lt hnx

/-- An element has absolute value zero if and only if it is zero.

  ∀ x : X,  |x| = 0 ↔ x = 0

The name is Mathlib's, which has no `_iff` here. -/
proposition abs_eq_zero {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X} :
    abs x = 0 ↔ x = 0 := by
  constructor
  . intro h
    have hx := le_abs_self x
    have hneg := neg_le_abs x
    rw [h] at hx hneg
    have hnonneg := add_le_add_left hneg x
    rw [neg_add_cancel, IsZeroAdd.zero_add] at hnonneg
    exact le_antisymm hx hnonneg
  . intro h
    rw [h]
    exact abs_zero

/-- The absolute value of an element is positive exactly when the element
is not zero.

  ∀ x : X,  0 < |x| ↔ x ≠ 0 -/
lemma abs_pos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X} :
    0 < abs x ↔ x ≠ 0 := by
  sorry

/-- An element and its negation have the same absolute value.

  ∀ x : X,  |-x| = |x| -/
lemma abs_neg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) :
    abs (-x) = abs x := by
  unfold abs
  rw [neg_neg]
  exact max_comm (-x) x

/-- The absolute value of a difference does not depend on the order of the
two terms.

  ∀ x y : X,  |x - y| = |y - x| -/
lemma abs_sub_comm {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y : X) :
    abs (x - y) = abs (y - x) := by
  have h := abs_neg (x - y)
  rw [neg_sub] at h
  exact h.symm

-- ## Absolute value and inequalities

/-- If both `x` and `-x` are at most `a`, then the absolute value of `x` is
at most `a`.

  ∀ x a : X,  x ≤ a → -x ≤ a → |x| ≤ a

Mathlib has this as the two-way statement `abs_le'`. -/
lemma abs_le_of_le_of_neg_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x a : X}
    (hx : x ≤ a) (hneg : -x ≤ a) : abs x ≤ a := by
  exact max_le hx hneg

/-- The absolute value of `x` is at most `a` if and only if `x` lies between
`-a` and `a`, endpoints included.

  ∀ x a : X,  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a

The name is Mathlib's, which has no `_iff` here. -/
proposition abs_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x a : X} :
    abs x ≤ a ↔ -a ≤ x ∧ x ≤ a := by
  sorry

/-- The absolute value of `x` is less than `a` if and only if `x` lies
strictly between `-a` and `a`.

  ∀ x a : X,  |x| < a ↔ -a < x ∧ x < a

The name is Mathlib's, which has no `_iff` here. -/
proposition abs_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x a : X} :
    abs x < a ↔ -a < x ∧ x < a := by
  sorry

/-- An element is strictly below an absolute value exactly when it is
strictly below the element or strictly below its negation.

  ∀ a x : X,  a < |x| ↔ a < x ∨ a < -x -/
lemma lt_abs {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {a x : X} :
    a < abs x ↔ a < x ∨ a < -x := by
  sorry

/-- `x` is within distance `ε` of `y` if and only if `x` lies strictly
between `y - ε` and `y + ε`. This is the form in which limit definitions are
used.

  ∀ x y ε : X,  |x - y| < ε ↔ y - ε < x ∧ x < y + ε

Mathlib's lemma of the same name has a different right-hand side:
`x - y < ε ∧ y - x < ε`. -/
corollary abs_sub_lt_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y ε : X} :
    abs (x - y) < ε ↔ y - ε < x ∧ x < y + ε := by
  sorry

-- ## The triangle inequality

/-- The triangle inequality: the absolute value of a sum is at most the sum
of the absolute values.

  ∀ x y : X,  |x + y| ≤ |x| + |y| -/
theorem abs_add_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y : X) :
    abs (x + y) ≤ abs x + abs y := by
  apply abs_le_of_le_of_neg_le
  . exact add_le_add (le_abs_self x) (le_abs_self y)
  . rw [neg_add_rev, IsAddComm.add_comm (-y) (-x)]
    exact add_le_add (neg_le_abs x) (neg_le_abs y)

-- ## Absolute value and arithmetic

/-- The absolute value of a product is the product of the absolute values.

  ∀ x y : R,  |x * y| = |x| * |y| -/
proposition abs_mul {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (x y : R) :
    abs (x * y) = abs x * abs y := by
  sorry

/-- The reverse triangle inequality: the distance between two absolute
values is at most the distance between the elements.

  ∀ x y : X,  | |x| - |y| | ≤ |x - y|

The name has `abs` twice at the front because the left-hand side is an
absolute value of a difference of absolute values. It is Mathlib's name.
Without the first `abs` the name is Mathlib's for the weaker statement
`|x| - |y| ≤ |x - y|`. -/
corollary abs_abs_sub_abs_le_abs_sub {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y : X) :
    abs (abs x - abs y) ≤ abs (x - y) := by
  sorry

-- ## The ε-principle for equality
--
-- The companion of `le_of_forall_pos_le_add` in `Arithmetic/Division/Halves.lean`.
-- That one removes an `ε` from an inequality; this one removes it from a
-- distance. It is the last step in proving that a limit is unique.

/-- Two elements that are closer together than every positive `ε` are equal.

  ∀ x y : X,  (∀ ε : X, 0 < ε → |x - y| < ε) → x = y

Proof idea: by `le_of_forall_pos_le_add` twice, `x ≤ y` and `y ≤ x`; then
antisymmetry. Each use needs one half of `abs_sub_lt_iff`. -/
theorem eq_of_forall_pos_abs_sub_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]
  {x y : X} (h : ∀ ε : X, 0 < ε → abs (x - y) < ε) : x = y := by
  sorry

-- ## Evaluation and zero: the remaining statements

/-- The absolute value of a positive element is the element.

  ∀ x : X,  0 < x → |x| = x -/
lemma abs_of_pos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X}
    (h : 0 < x) : abs x = x := by
  sorry

/-- The absolute value of one is one.

  |1 : R| = 1 -/
lemma abs_one {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    abs (1 : R) = 1 := by
  sorry

/-- The absolute value is nonzero exactly when the element is.

  ∀ x : X,  |x| ≠ 0 ↔ x ≠ 0 -/
lemma abs_ne_zero {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X} :
    abs x ≠ 0 ↔ x ≠ 0 := by
  sorry

/-- The absolute value is nonpositive only for zero.

  ∀ x : X,  |x| ≤ 0 ↔ x = 0 -/
lemma abs_nonpos_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X} :
    abs x ≤ 0 ↔ x = 0 := by
  sorry

/-- The absolute value is the element exactly when the element is nonnegative.

  ∀ x : X,  |x| = x ↔ 0 ≤ x -/
lemma abs_eq_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X} :
    abs x = x ↔ 0 ≤ x := by
  sorry

/-- The absolute value is the negation exactly when the element is nonpositive.

  ∀ x : X,  |x| = -x ↔ x ≤ 0 -/
lemma abs_eq_neg_self {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x : X} :
    abs x = -x ↔ x ≤ 0 := by
  sorry

/-- What holds of an element and of its negation holds of its absolute value.

  ∀ (P : X → Prop) (x : X),  P x → P (-x) → P (|x|) -/
lemma abs_by_cases {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (P : X → Prop) {x : X}
    (h₁ : P x) (h₂ : P (-x)) : P (abs x) := by
  sorry

-- ## Comparison: the remaining statements

/-- The negation of the absolute value is at most the element.

  ∀ x : X,  -|x| ≤ x -/
lemma neg_abs_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) :
    -abs x ≤ x := by
  sorry

/-- An element is at most `|y|` exactly when it is at most `y` or at most `-y`.

  ∀ x y : X,  x ≤ |y| ↔ x ≤ y ∨ x ≤ -y -/
lemma le_abs {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y : X} :
    x ≤ abs y ↔ x ≤ y ∨ x ≤ -y := by
  sorry

/-- An element and its negation both at most `y` give `|x| ≤ |y|`.

  ∀ x y : X,  x ≤ y → -x ≤ y → |x| ≤ |y| -/
lemma abs_le_abs {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y : X}
    (h₀ : x ≤ y) (h₁ : -x ≤ y) : abs x ≤ abs y := by
  sorry

/-- Absolute value keeps `≤` above a nonnegative element.

  ∀ x y : X,  0 ≤ x → x ≤ y → |x| ≤ |y| -/
lemma abs_le_abs_of_nonneg {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y : X}
    (hx : 0 ≤ x) (hxy : x ≤ y) : abs x ≤ abs y := by
  sorry

/-- An element between two others has absolute value at most the larger of theirs.

  ∀ x y z : X,  x ≤ y → y ≤ z → |y| ≤ max (|x|) (|z|) -/
lemma abs_le_max_abs_abs {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y z : X}
    (hxy : x ≤ y) (hyz : y ≤ z) : abs y ≤ max (abs x) (abs z) := by
  sorry

-- ## Equations with absolute value

/-- `|x|` equals a nonnegative `y` exactly when `x` is `y` or `-y`.

  ∀ x y : X,  0 ≤ y → (|x| = y ↔ x = y ∨ x = -y) -/
lemma abs_eq {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y : X}
    (hy : 0 ≤ y) : abs x = y ↔ x = y ∨ x = -y := by
  sorry

/-- Two elements have the same absolute value exactly when they are equal or negations of each other.

  ∀ x y : X,  |x| = |y| ↔ x = y ∨ x = -y -/
lemma abs_eq_abs {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y : X} :
    abs x = abs y ↔ x = y ∨ x = -y := by
  sorry

/-- Elements whose difference has nonpositive absolute value are equal.

  ∀ x y : X,  |x - y| ≤ 0 → x = y -/
lemma eq_of_abs_sub_nonpos {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y : X}
    (h : abs (x - y) ≤ 0) : x = y := by
  sorry

/-- Elements whose difference has absolute value at most every positive `ε` are equal.

  ∀ x y : F,  (∀ ε : F, 0 < ε → |x - y| ≤ ε) → x = y -/
lemma eq_of_abs_sub_le_all {F : Type u} [OrderedField F] {x y : F}
    (h : ∀ ε : F, 0 < ε → abs (x - y) ≤ ε) : x = y := by
  sorry

-- ## Triangle inequalities: the remaining forms

/-- The triangle inequality for a difference.

  ∀ x y : X,  |x - y| ≤ |x| + |y| -/
lemma abs_sub {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y : X) :
    abs (x - y) ≤ abs x + abs y := by
  sorry

/-- The triangle inequality through a middle element.

  ∀ x y z : X,  |x - z| ≤ |x - y| + |y - z| -/
lemma abs_sub_le {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y z : X) :
    abs (x - z) ≤ abs (x - y) + abs (y - z) := by
  sorry

/-- The reverse triangle inequality, without the outer absolute value.

  ∀ x y : X,  |x| - |y| ≤ |x - y| -/
lemma abs_sub_abs_le_abs_sub {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y : X) :
    abs x - abs y ≤ abs (x - y) := by
  sorry

/-- The triangle inequality for three summands.

  ∀ x y z : X,  |x + y + z| ≤ |x| + |y| + |z| -/
lemma abs_add_three {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x y z : X) :
    abs (x + y + z) ≤ abs x + abs y + abs z := by
  sorry

/-- `|x - y| ≤ z` exactly when both differences are at most `z`.

  ∀ x y z : X,  |x - y| ≤ z ↔ x - y ≤ z ∧ y - x ≤ z -/
lemma abs_sub_le_iff {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y z : X} :
    abs (x - y) ≤ z ↔ x - y ≤ z ∧ y - x ≤ z := by
  sorry

/-- Two elements of `[0, z)` are at distance less than `z`.

  ∀ x y z : X,  0 ≤ x → x < z → 0 ≤ y → y < z → |x - y| < z -/
lemma abs_sub_lt_of_nonneg_of_lt {X : Type u}
    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] {x y z : X}
    (hx : 0 ≤ x) (hxz : x < z) (hy : 0 ≤ y) (hyz : y < z) : abs (x - y) < z := by
  sorry

-- ## Absolute value and squares

/-- The square of the absolute value is the square of the element.

  ∀ x : R,  |x| * |x| = x * x -/
lemma abs_mul_abs_self {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (x : R) :
    abs x * abs x = x * x := by
  sorry

/-- A square is its own absolute value.

  ∀ x : R,  |x * x| = x * x -/
lemma abs_mul_self {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (x : R) :
    abs (x * x) = x * x := by
  sorry

/-- Absolute values are in the same order as squares, for `≤`.

  ∀ x y : R,  |x| ≤ |y| ↔ x * x ≤ y * y -/
lemma abs_le_iff_mul_self_le {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x y : R} :
    abs x ≤ abs y ↔ x * x ≤ y * y := by
  sorry

/-- Absolute values are in the same order as squares, for `<`.

  ∀ x y : R,  |x| < |y| ↔ x * x < y * y -/
lemma abs_lt_iff_mul_self_lt {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x y : R} :
    abs x < abs y ↔ x * x < y * y := by
  sorry

/-- The absolute value is at most one exactly when the square is.

  ∀ x : R,  |x| ≤ 1 ↔ x * x ≤ 1 -/
lemma abs_le_one_iff_mul_self_le_one {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x : R} :
    abs x ≤ 1 ↔ x * x ≤ 1 := by
  sorry

-- ## Absolute value of an inverse and of a quotient
--
-- Mathlib states these with no hypothesis, because its field has
-- `0⁻¹ = 0`. Here the inverted element is asked to be nonzero.

/-- The absolute value of the inverse of a nonzero element is the inverse of the absolute value.

  ∀ x : F,  x ≠ 0 → |x|⁻¹ = (|x|)⁻¹ -/
lemma abs_inv {F : Type u} [OrderedField F] {x : F}
    (hx : x ≠ 0) : abs x⁻¹ = (abs x)⁻¹ := by
  sorry

/-- The absolute value of a quotient by a nonzero element is the quotient of the absolute values.

  ∀ x y : F,  y ≠ 0 → |x / y| = |x| / |y| -/
lemma abs_div {F : Type u} [OrderedField F] (x : F) {y : F}
    (hy : y ≠ 0) : abs (x / y) = abs x / abs y := by
  sorry

end Aim
