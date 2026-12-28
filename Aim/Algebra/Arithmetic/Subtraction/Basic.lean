/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Addition.Cancellation
import Aim.Algebra.Structures.Group

/-!
# Negation and subtraction

Each statement asks for the structure it works over, and no more.

| Kind | Statements | It asks for |
|---|---|---|
| a law | `add_neg_cancel`, `neg_add_cancel`, `add_neg_eq_sub` | its own class |
| a derivation, followed by the instance | `neg_add_cancel_of_add_comm` | exactly the laws its proof uses |
| a derived lemma that holds without commutativity | 29, such as `neg_add_rev`, `sub_self`, `sub_eq_zero`, `sub_add_cancel`, `neg_inj` | a group written `+`, `[AddGroup R]` |
| a derived lemma that swaps two summands | 15, such as `sub_sub`, `add_sub_cancel_left`, `neg_add_eq_sub` | a commutative group written `+`, `[AddCommGroup R]` |

A group written `+` has subtraction: `a - b` is `a + -b`, defined once in
`Aim/Algebra/Structures/Group.lean`. So a lemma of `a - b` asks for the
group and for nothing about subtraction.

Five lemmas hold in every group and are stated here for a commutative group,
because the proof written for each uses commutativity, directly or through
one of the others: `eq_neg_of_add_eq_zero_right`, `neg_neg`,
`neg_eq_iff_eq_neg`, `add_eq_iff_eq_sub`, `neg_sub`. A proof that does not
commute would let each move down to `[AddGroup R]`.

`identity` states `x = x` for any type. It assumes nothing.

The lemmas of negation, subtraction and order are in the other files of
this folder.
-/

namespace Aim

universe u

/-- `a + -a = 0`, in every structure where negation is an inverse on the
right. -/
theorem add_neg_cancel {R : Type u} [Zero R] [Add R] [Neg R] [IsAddNegCancel R]
    (a : R) : a + -a = 0 := by
  exact IsAddNegCancel.add_neg_cancel a

/-- Addition of a negation is subtraction. -/
corollary add_neg_eq_sub {R : Type u}
    [Add R] [Neg R] [Sub R] [IsSubEqAddNeg R] (a b : R) :
    a + -b = a - b := by
  have h : a - b = a + -b := IsSubEqAddNeg.sub_eq_add_neg a b
  exact h.symm

/-- Subtraction is addition of the negative, in a group. The name is
Mathlib's; `add_neg_eq_sub` is the same law read the other way.

  ∀ a b : R,  a - b = a + -b -/
lemma sub_eq_add_neg {R : Type u} [AddGroup R] (a b : R) :
    a - b = a + -b := by
  rfl

/-- Reflexivity of equality as a named theorem (`x = x`). -/
theorem identity {R : Type u} (x : R) : x = x := by
  rfl

/-- An inverse on the right for addition is an inverse on the left when
addition is commutative. This derives the law; to use the law, cite
`neg_add_cancel`. -/
corollary neg_add_cancel_of_add_comm {R : Type u}
  [Neg R] [Add R] [Zero R] [IsAddComm R] [IsAddNegCancel R]
  (x : R) : -x + x = (0 : R) := by
  rw [IsAddComm.add_comm (-x)]
  rw [IsAddNegCancel.add_neg_cancel]

/-- With commutativity, an inverse on the right for addition is an inverse
on the left. `neg_add_cancel_of_add_comm` is the proof. -/
instance {R : Type u} [Neg R] [Add R] [Zero R] [IsAddComm R] [IsAddNegCancel R] :
    IsNegAddCancel R :=
  ⟨neg_add_cancel_of_add_comm⟩

-- | `neg_add_cancel` | `-x + x = 0` | `add_neg_cancel` | — |
/-- `-x + x = 0`, in every structure where negation is an inverse on the
left. -/
corollary neg_add_cancel {R : Type u}
  [Neg R] [Add R] [Zero R] [IsNegAddCancel R]
  (x : R) : -x + x = (0 : R) := by
  exact IsNegAddCancel.neg_add_cancel x

-- | `eq_neg_of_add_eq_zero_right` (right) | `x + y = 0 → y = -x` | `y + x = 0 → y = -x` | — |
proposition eq_neg_of_add_eq_zero_right {R : Type u} [AddCommGroup R]
  (x y : R) : x + y = 0 → y = -x := by
  intro h
  rw [IsAddComm.add_comm] at h
  have heq : y + x + -x = 0 + -x := congrArg (· + -x) h
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsZeroAdd.zero_add] at heq
  rw [add_zero] at heq
  exact heq

-- | `eq_neg_of_add_eq_zero_left` | `y + x = 0 → y = -x` | `eq_neg_of_add_eq_zero_right` | — |
proposition eq_neg_of_add_eq_zero_left {R : Type u} [AddGroup R]
  (x y : R) : y + x = 0 → y = -x := by
  intro h
  have heq : y + x + -x = 0 + -x := congrArg (· + -x) h
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsZeroAdd.zero_add] at heq
  rw [add_zero] at heq
  exact heq

-- | `proposition` | `add_eq_iff_eq_sub` | `x + a = b ↔ x = b - a` | `a + x = b ↔ x = b - a` | Z a.3° |
proposition add_eq_iff_eq_sub {R : Type u} [AddCommGroup R]
  (x a b : R) : x + a = b ↔ x = b - a := by
  constructor
  . -- (⇒) add -a to both sides
    intro h
    have heq : x + a + -a = b + -a := congrArg (· + -a) h
    rw [IsAddAssoc.add_assoc] at heq
    rw [IsAddNegCancel.add_neg_cancel] at heq
    rw [add_zero] at heq
    rw [← IsSubEqAddNeg.sub_eq_add_neg] at heq
    exact heq
  . -- (⇐) add a to both sides
    intro h
    have heq : x + a = b - a + a := congrArg (· + a) h
    rw [IsSubEqAddNeg.sub_eq_add_neg] at heq
    rw [IsAddAssoc.add_assoc] at heq
    rw [IsAddComm.add_comm (-a) a] at heq
    rw [IsAddNegCancel.add_neg_cancel] at heq
    rw [add_zero] at heq
    exact heq

-- | `proposition` | `add_eq_iff_eq_sub_left` | `a + x = b ↔ x = b - a` | `add_eq_iff_eq_sub` | Z a.3° |
proposition add_eq_iff_eq_sub_left {R : Type u} [AddCommGroup R]
  (a x b : R) : a + x = b ↔ x = b - a := by
  constructor
  . -- (⇒) add -a to both sides
    intro h
    rw [IsAddComm.add_comm a x] at h
    have heq : x + a + -a = b + -a := congrArg (· + -a) h
    rw [IsAddAssoc.add_assoc] at heq
    rw [IsAddNegCancel.add_neg_cancel] at heq
    rw [add_zero] at heq
    rw [add_neg_eq_sub] at heq
    exact heq
  . -- (⇐) add a to both sides
    intro h
    rw [IsSubEqAddNeg.sub_eq_add_neg] at h
    have heq : x + a = b + -a + a := congrArg (· + a) h
    rw [IsAddAssoc.add_assoc] at heq

    rw [IsAddComm.add_comm (-a) a] at heq
    rw [IsAddNegCancel.add_neg_cancel] at heq
    rw [add_zero] at heq
    rw [IsAddComm.add_comm x a] at heq
    exact heq

-- | `corollary` | `neg_neg` | `-(-x) = x` | — | — |
corollary neg_neg {R : Type u} [AddCommGroup R]
  (x : R) : -(-x) = x := by
  have h : -x + x = 0 := neg_add_cancel x
  have heq : x = -(-x) := eq_neg_of_add_eq_zero_right (-x) x h
  exact heq.symm

-- | `corollary` | `neg_zero` | `-0 = 0` | — | — |
corollary neg_zero {R : Type u} [AddGroup R] :
  -(0 : R) = 0 := by
  have h : (0 : R) + -0 = 0 := IsAddNegCancel.add_neg_cancel 0
  rw [IsZeroAdd.zero_add] at h
  exact h

-- | `lemma` | `neg_eq_iff_eq_neg` | `-x = y ↔ x = -y` | `neg_inj : -x = -y ↔ x = y` | — |
lemma neg_eq_iff_eq_neg {R : Type u} [AddCommGroup R]
  (x y : R) : -x = y ↔ x = -y := by
  constructor
  . -- (⇒) add x, then -y, to both sides
    intro h
    have heq : -x + x = y + x := congrArg (· + x) h
    rw [IsAddComm.add_comm (-x) x] at heq
    rw [IsAddNegCancel.add_neg_cancel] at heq
    have heq : 0 + -y = y + x + -y := congrArg (· + -y) heq
    rw [IsZeroAdd.zero_add] at heq
    rw [<-IsAddComm.add_comm x y] at heq
    rw [IsAddAssoc.add_assoc] at heq
    rw [IsAddNegCancel.add_neg_cancel] at heq
    rw [add_zero] at heq
    exact heq.symm
  . -- (⇐) negate both sides
    intro h
    have heq : -x = -(-y) := congrArg (- ·) h
    rw [neg_neg] at heq
    exact heq

-- | `corollary` | `sub_self` | `x - x = 0` | — | — |
corollary sub_self {R : Type u} [AddGroup R]
  (x : R) : x - x = (0:R) := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddNegCancel.add_neg_cancel]

-- | `corollary` | `sub_zero` | `x - 0 = x` | — | — |
/-- Subtracting zero changes nothing. -/
corollary sub_zero {R : Type u} [AddGroup R]
  (x : R) : x - 0 = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [neg_zero]
  rw [add_zero]

-- | `lemma` | `sub_eq_zero` | `x - y = 0 ↔ x = y` | `sub_ne_zero` | — |
lemma sub_eq_zero {R : Type u} [AddGroup R]
  (x y : R) : x - y = 0 ↔ x = y := by
  constructor
  . -- (⇒) add y to both sides
    intro h
    rw [IsSubEqAddNeg.sub_eq_add_neg] at h
    have heq : x + -y + y = 0 + y := congrArg (· + y) h
    rw [IsAddAssoc.add_assoc] at heq
    rw [neg_add_cancel y] at heq
    rw [IsZeroAdd.zero_add] at heq
    rw [add_zero] at heq
    exact heq
  . -- (⇐) add -y to both sides
    intro h
    have heq : x + -y = y + -y := congrArg (· + -y) h
    rw [IsAddNegCancel.add_neg_cancel] at heq
    rw [IsSubEqAddNeg.sub_eq_add_neg]
    exact heq

-- | `lemma` | `neg_add_rev` | `-(x + y) = -y + -x` | `neg_add' : -(x + y) = -x + -y` | — |
lemma neg_add_rev {R : Type u} [AddGroup R]
  (x y : R) : -(x + y) = -y + -x := by
  have h : (x + y) + -(x + y) = 0 := IsAddNegCancel.add_neg_cancel (x + y)
  have heq := congrArg ((-y + -x) + ·) h
  rw [<- IsAddAssoc.add_assoc] at heq
  rw [<- IsAddAssoc.add_assoc (-y + -x) x y] at heq
  rw [IsAddAssoc.add_assoc (-y) (-x) x] at heq
  rw [neg_add_cancel x] at heq
  rw [add_zero] at heq
  rw [neg_add_cancel y] at heq
  rw [IsZeroAdd.zero_add] at heq
  rw [add_zero] at heq
  exact heq

-- | `lemma` | `neg_sub` | `-(x - y) = y - x` | — | — |
lemma neg_sub {R : Type u} [AddCommGroup R]
  (x y : R) : -(x - y) = y - x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg x y]
  rw [IsSubEqAddNeg.sub_eq_add_neg y x]
  rw [neg_add_rev]
  rw [neg_neg]

-- | `lemma` | `add_sub_cancel_right` | `x + y - y = x` | `add_sub_cancel_left` | — |
lemma add_sub_cancel_right {R : Type u} [AddGroup R]
  (x y : R) : x + y - y = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddAssoc.add_assoc]
  rw [IsAddNegCancel.add_neg_cancel]
  rw [add_zero]

-- | `lemma` | `add_sub_cancel_left` | `y + x - y = x` | `add_sub_cancel_right` | — |
lemma add_sub_cancel_left {R : Type u} [AddCommGroup R]
  (x y : R) : y + x - y = x := by
  rw [IsAddComm.add_comm y x]
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddAssoc.add_assoc]
  rw [IsAddNegCancel.add_neg_cancel]
  rw [add_zero]

-- | `lemma` | `sub_add_cancel` | `x - y + y = x` | `add_sub_cancel` | — |
lemma sub_add_cancel {R : Type u} [AddGroup R]
  (x y : R) : x - y + y = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddAssoc.add_assoc]
  rw [neg_add_cancel]
  rw [add_zero]

-- | `lemma` | `add_sub_cancel` | `y + (x - y) = x` | `sub_add_cancel` | — |
lemma add_sub_cancel {R : Type u} [AddCommGroup R]
  (x y : R) : y + (x - y) = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [<-IsAddAssoc.add_assoc]
  rw [IsAddComm.add_comm y x]
  rw [IsAddAssoc.add_assoc]
  rw [IsAddNegCancel.add_neg_cancel]
  rw [add_zero]

-- | `lemma` | `sub_sub` | `x - y - z = x - (y + z)` | `sub_add : x - y + z = x - (y - z)` | — |
lemma sub_sub {R : Type u} [AddCommGroup R]
  (x y z : R) : x - y - z = x - (y + z) := by
  have h : x = x := rfl
  have hsame : x + -y = x + -y := congrArg (· + -y) h
  have heq : x + -y + -z = x + (-y + -z) := IsAddAssoc.add_assoc x (-y) (-z)
  rw [add_neg_eq_sub x y] at heq
  rw [add_neg_eq_sub (x - y) z] at heq
  rw [IsAddComm.add_comm (-y) (-z)] at heq
  rw [<- neg_add_rev y z] at heq
  rw [add_neg_eq_sub x (y + z)] at heq
  exact heq

-- | `lemma` | `zero_sub` | `0 - x = -x` | `sub_zero` | — |
/-- Subtracting from zero is negation.

  ∀ x : R,  0 - x = -x -/
lemma zero_sub {R : Type u} [AddGroup R]
  (x : R) : 0 - x = -x := by
  sorry

-- | `lemma` | `sub_ne_zero` | `x - y ≠ 0 ↔ x ≠ y` | `sub_eq_zero` | — |
/-- A difference is not zero exactly when the two elements differ.

  ∀ x y : R,  x - y ≠ 0 ↔ x ≠ y -/
lemma sub_ne_zero {R : Type u} [AddGroup R]
  (x y : R) : x - y ≠ 0 ↔ x ≠ y := by
  sorry

-- | `lemma` | `sub_neg_eq_add` | `x - -y = x + y` | — | — |
/-- Subtracting a negation is adding.

  ∀ x y : R,  x - -y = x + y -/
lemma sub_neg_eq_add {R : Type u} [AddGroup R]
  (x y : R) : x - -y = x + y := by
  sorry

-- | `lemma` | `neg_add_eq_sub` | `-x + y = y - x` | `sub_eq_neg_add` | — |
/-- A negation added in front is a subtraction.

  ∀ x y : R,  -x + y = y - x -/
lemma neg_add_eq_sub {R : Type u} [AddCommGroup R]
  (x y : R) : -x + y = y - x := by
  sorry

-- | `lemma` | `sub_eq_neg_add` | `x - y = -y + x` | `neg_add_eq_sub` | — |
/-- A subtraction is a negation added in front.

  ∀ x y : R,  x - y = -y + x -/
lemma sub_eq_neg_add {R : Type u} [AddCommGroup R]
  (x y : R) : x - y = -y + x := by
  sorry

-- | `lemma` | `sub_sub_cancel` | `x - (x - y) = y` | `sub_sub_cancel_left` | — |
/-- Subtracting a difference from its first term leaves the second.

  ∀ x y : R,  x - (x - y) = y -/
lemma sub_sub_cancel {R : Type u} [AddCommGroup R]
  (x y : R) : x - (x - y) = y := by
  sorry

-- | `lemma` | `sub_sub_cancel_left` | `x - y - x = -y` | `sub_sub_cancel` | — |
/-- Subtracting the first term from a difference leaves the negation of
the second.

  ∀ x y : R,  x - y - x = -y -/
lemma sub_sub_cancel_left {R : Type u} [AddCommGroup R]
  (x y : R) : x - y - x = -y := by
  sorry

-- | `lemma` | `sub_add_eq_sub_sub` | `x - (y + z) = x - y - z` | `sub_sub` | — |
/-- Subtracting a sum is subtracting each term. `sub_sub` read from right
to left.

  ∀ x y z : R,  x - (y + z) = x - y - z -/
lemma sub_add_eq_sub_sub {R : Type u} [AddCommGroup R]
  (x y z : R) : x - (y + z) = x - y - z := by
  sorry

-- | `lemma` | `sub_add_eq_add_sub` | `x - y + z = x + z - y` | — | — |
/-- A subtraction followed by an addition may be done in the other order.

  ∀ x y z : R,  x - y + z = x + z - y -/
lemma sub_add_eq_add_sub {R : Type u} [AddCommGroup R]
  (x y z : R) : x - y + z = x + z - y := by
  sorry

-- | `lemma` | `add_sub_assoc` | `x + y - z = x + (y - z)` | — | — |
/-- Brackets may be moved across an addition followed by a subtraction.

  ∀ x y z : R,  x + y - z = x + (y - z) -/
lemma add_sub_assoc {R : Type u} [AddGroup R]
  (x y z : R) : x + y - z = x + (y - z) := by
  sorry

-- | `lemma` | `sub_sub_sub_cancel_right` | `x - z - (y - z) = x - y` | — | — |
/-- The same element subtracted from both terms of a difference cancels.

  ∀ x y z : R,  x - z - (y - z) = x - y -/
lemma sub_sub_sub_cancel_right {R : Type u} [AddGroup R]
  (x y z : R) : x - z - (y - z) = x - y := by
  sorry

-- | `lemma` | `sub_add_sub_cancel` | `x - y + (y - z) = x - z` | — | — |
/-- Two differences with a common middle term add to the difference of
the outer terms.

  ∀ x y z : R,  x - y + (y - z) = x - z -/
lemma sub_add_sub_cancel {R : Type u} [AddGroup R]
  (x y z : R) : x - y + (y - z) = x - z := by
  sorry

-- | `lemma` | `sub_right_inj` | `x - y = x - z ↔ y = z` | `sub_left_inj` | — |
/-- Subtracting from the same element is injective.

  ∀ x y z : R,  x - y = x - z ↔ y = z -/
lemma sub_right_inj {R : Type u} [AddGroup R]
  {x y z : R} : x - y = x - z ↔ y = z := by
  sorry

-- | `lemma` | `sub_left_inj` | `y - x = z - x ↔ y = z` | `sub_right_inj` | — |
/-- Subtracting the same element is injective.

  ∀ x y z : R,  y - x = z - x ↔ y = z -/
lemma sub_left_inj {R : Type u} [AddGroup R]
  {x y z : R} : y - x = z - x ↔ y = z := by
  sorry

-- | `lemma` | `sub_eq_iff_eq_add` | `x - y = z ↔ x = z + y` | `add_eq_iff_eq_sub` | — |
/-- A subtracted term moves across `=` as an added term.

  ∀ x y z : R,  x - y = z ↔ x = z + y -/
lemma sub_eq_iff_eq_add {R : Type u} [AddGroup R]
  {x y z : R} : x - y = z ↔ x = z + y := by
  sorry

-- | `lemma` | `eq_sub_of_add_eq` | `x + z = y → x = y - z` | `sub_eq_of_eq_add` | — |
/-- An added term moves across `=` as a subtracted term.

  ∀ x y z : R,  x + z = y → x = y - z -/
lemma eq_sub_of_add_eq {R : Type u} [AddGroup R]
  {x y z : R} (h : x + z = y) : x = y - z := by
  sorry

-- | `lemma` | `sub_eq_of_eq_add` | `x = z + y → x - y = z` | `eq_sub_of_add_eq` | — |
/-- An added term on the right of `=` moves to the left as a subtracted
term.

  ∀ x y z : R,  x = z + y → x - y = z -/
lemma sub_eq_of_eq_add {R : Type u} [AddGroup R]
  {x y z : R} (h : x = z + y) : x - y = z := by
  sorry

-- | `lemma` | `neg_add_cancel_left` | `-x + (x + y) = y` | — | — |
/-- A negation in front cancels the first summand.

  ∀ x y : R,  -x + (x + y) = y -/
lemma neg_add_cancel_left {R : Type u} [AddGroup R]
  (x y : R) : -x + (x + y) = y := by
  rw [← IsAddAssoc.add_assoc, neg_add_cancel, zero_add]

-- | `lemma` | `add_neg_cancel_left` | `x + (-x + y) = y` | — | — |
/-- An element in front cancels its negation as first summand.

  ∀ x y : R,  x + (-x + y) = y -/
lemma add_neg_cancel_left {R : Type u} [AddGroup R]
  (x y : R) : x + (-x + y) = y := by
  rw [← IsAddAssoc.add_assoc, IsAddNegCancel.add_neg_cancel, zero_add]

-- | `lemma` | `neg_add_cancel_right` | `x + -y + y = x` | — | — |
/-- An added negation and then the element cancel.

  ∀ x y : R,  x + -y + y = x -/
lemma neg_add_cancel_right {R : Type u} [AddGroup R]
  (x y : R) : x + -y + y = x := by
  sorry

-- | `lemma` | `add_neg_cancel_right` | `x + y + -y = x` | — | — |
/-- An added element and then its negation cancel.

  ∀ x y : R,  x + y + -y = x -/
lemma add_neg_cancel_right {R : Type u} [AddGroup R]
  (x y : R) : x + y + -y = x := by
  sorry

-- | `lemma` | `add_eq_zero_iff_eq_neg` | `x + y = 0 ↔ x = -y` | — | — |
/-- A sum is zero exactly when the first summand is the negation of the second.

  ∀ x y : R,  x + y = 0 ↔ x = -y -/
lemma add_eq_zero_iff_eq_neg {R : Type u} [AddGroup R]
  {x y : R} : x + y = 0 ↔ x = -y := by
  sorry

-- | `lemma` | `add_eq_zero_iff_neg_eq` | `x + y = 0 ↔ -x = y` | — | — |
/-- A sum is zero exactly when the negation of the first summand is the second.

  ∀ x y : R,  x + y = 0 ↔ -x = y -/
lemma add_eq_zero_iff_neg_eq {R : Type u} [AddGroup R]
  {x y : R} : x + y = 0 ↔ -x = y := by
  sorry

-- | `lemma` | `eq_neg_iff_add_eq_zero` | `x = -y ↔ x + y = 0` | — | — |
/-- `add_eq_zero_iff_eq_neg` read the other way.

  ∀ x y : R,  x = -y ↔ x + y = 0 -/
lemma eq_neg_iff_add_eq_zero {R : Type u} [AddGroup R]
  {x y : R} : x = -y ↔ x + y = 0 := by
  sorry

-- | `lemma` | `neg_eq_zero` | `-x = 0 ↔ x = 0` | — | — |
/-- A negation is zero exactly when the element is.

  ∀ x : R,  -x = 0 ↔ x = 0 -/
lemma neg_eq_zero {R : Type u} [AddGroup R]
  {x : R} : -x = 0 ↔ x = 0 := by
  sorry

-- | `lemma` | `neg_ne_zero` | `-x ≠ 0 ↔ x ≠ 0` | — | — |
/-- A negation is nonzero exactly when the element is.

  ∀ x : R,  -x ≠ 0 ↔ x ≠ 0 -/
lemma neg_ne_zero {R : Type u} [AddGroup R]
  {x : R} : -x ≠ 0 ↔ x ≠ 0 := by
  sorry

-- | `lemma` | `neg_inj` | `-x = -y ↔ x = y` | — | — |
/-- Elements with the same negation are equal.

  ∀ x y : R,  -x = -y ↔ x = y -/
lemma neg_inj {R : Type u} [AddGroup R]
  {x y : R} : -x = -y ↔ x = y := by
  sorry

end Aim
