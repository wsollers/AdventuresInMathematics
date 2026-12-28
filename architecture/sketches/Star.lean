/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Group
import Aim.Algebra.Structures.Field
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic
import Aim.Algebra.Arithmetic.Division.Field

/-!
# Sketch: the star format

This file is a sketch kept beside the design note
`architecture/star-format.md` (TODO item ALG-007). It is not part of the
library: nothing imports it and it is not under `Aim/`. It records what was
compiled on 16 December 2026 so that the code is not lost.

The basic lemmas of one operation are each proved once, for any operation
`op`, written `a ⋆ b`. Addition and multiplication are two cases.

To check it:

    lake env lean architecture/sketches/Star.lean

Every proof is written; no proof is left open.

What it holds:

* Part 1: general laws the laws file lacks (inverse, cancellation) and two
  bundles of laws, `op.IsMonoid e` and `op.IsGroup e inv`. These are in the
  namespace `Aim.BinaryOperation`, because `op.IsGroup` is read from the
  type of `op`, which is `Aim.BinaryOperation X`.
* Part 2: 19 star lemmas, in the same namespace.
* Part 3: 8 theorems that say the law classes are the general laws and that
  `+` and `*` are cases. In the namespace `AimSketch`.
* Part 4: 32 cases under Mathlib's names, 16 for `+` and 16 for `*`, one
  line each. In the namespace `AimSketch`, so that `AimSketch.neg_neg` is
  not `Aim.neg_neg`.
* Part 5: a field, and a lemma stated law by law.
-/

universe u

namespace Aim

namespace BinaryOperation

-- ## Part 1. General laws the laws file does not have yet

/-- `inv a` is a left inverse of `a`: `op (inv a) a = e`. -/
def IsLeftInverse {X : Type u} (op : BinaryOperation X) (e : X) (inv : X → X) : Prop :=
  ∀ a : X, op (inv a) a = e

/-- `inv a` is a right inverse of `a`: `op a (inv a) = e`. -/
def IsRightInverse {X : Type u} (op : BinaryOperation X) (e : X) (inv : X → X) : Prop :=
  ∀ a : X, op a (inv a) = e

/-- `inv` gives an inverse on both sides. -/
def IsInverse {X : Type u} (op : BinaryOperation X) (e : X) (inv : X → X) : Prop :=
  op.IsLeftInverse e inv ∧ op.IsRightInverse e inv

/-- A term on the left can be cancelled. -/
def IsLeftCancel {X : Type u} (op : BinaryOperation X) : Prop :=
  ∀ a b c : X, op a b = op a c → b = c

/-- A term on the right can be cancelled. -/
def IsRightCancel {X : Type u} (op : BinaryOperation X) : Prop :=
  ∀ a b c : X, op b a = op c a → b = c

/-- A term can be cancelled on both sides. -/
def IsCancellable {X : Type u} (op : BinaryOperation X) : Prop :=
  op.IsLeftCancel ∧ op.IsRightCancel

/-- The laws of a monoid, said of any operation. -/
structure IsMonoid {X : Type u} (op : BinaryOperation X) (e : X) : Prop where
  assoc : op.Associative
  identity : op.IsIdentity e

/-- The laws of a group, said of any operation. -/
structure IsGroup {X : Type u} (op : BinaryOperation X) (e : X) (inv : X → X) : Prop
    extends op.IsMonoid e where
  inverse : op.IsInverse e inv

-- ## Part 2. The star lemmas: each proved once

section Star

-- The star lemmas take `X` and `op` from this one line, so that `⋆` can
-- name the operation. (Decided 16 December 2026: `a ⋆ b`, shared binders.)
variable {X : Type u} {op : BinaryOperation X}

local infixl:70 " ⋆ " => op

-- ### An associative, commutative operation

theorem Associative.op_left_comm
    (ha : op.Associative) (hc : op.Commutative) (a b c : X) :
    a ⋆ (b ⋆ c) = b ⋆ (a ⋆ c) := by
  rw [← ha a b c, hc a b, ha b a c]

theorem Associative.op_right_comm
    (ha : op.Associative) (hc : op.Commutative) (a b c : X) :
    a ⋆ b ⋆ c = a ⋆ c ⋆ b := by
  rw [ha a b c, hc b c, ← ha a c b]

theorem Associative.op_op_op_comm
    (ha : op.Associative) (hc : op.Commutative) (a b c d : X) :
    (a ⋆ b) ⋆ (c ⋆ d) = (a ⋆ c) ⋆ (b ⋆ d) := by
  rw [ha, ha, ← ha b, ← ha c, hc b c]

-- ### One side from the other, for a commutative operation

theorem IsLeftInverse.isInverse_of_commutative {e : X} {inv : X → X}
    (hl : op.IsLeftInverse e inv) (hc : op.Commutative) : op.IsInverse e inv := by
  constructor
  . exact hl
  . intro a
    rw [hc a (inv a)]
    exact hl a

theorem IsLeftCancel.isCancellable_of_commutative
    (hl : op.IsLeftCancel) (hc : op.Commutative) : op.IsCancellable := by
  constructor
  . exact hl
  . intro a b c habc
    rw [hc b a, hc c a] at habc
    exact hl a b c habc

-- ### A monoid

/-- A left inverse of `a` and a right inverse of `a` are equal. -/
theorem IsMonoid.left_inverse_eq_right_inverse {e : X}
    (h : op.IsMonoid e) {a b c : X} (hca : c ⋆ a = e) (hab : a ⋆ b = e) : c = b := by
  have h1 : c ⋆ (a ⋆ b) = c := by
    rw [hab]
    exact h.identity.2 c
  rw [← h.assoc, hca, h.identity.1 b] at h1
  exact h1.symm

-- ### A group

theorem IsGroup.left_cancel {e : X} {inv : X → X}
    (h : op.IsGroup e inv) {a b c : X} (habc : a ⋆ b = a ⋆ c) : b = c := by
  have h1 : inv a ⋆ (a ⋆ b) = inv a ⋆ (a ⋆ c) := by
    rw [habc]
  rw [← h.assoc, ← h.assoc, h.inverse.1 a, h.identity.1, h.identity.1] at h1
  exact h1

theorem IsGroup.right_cancel {e : X} {inv : X → X}
    (h : op.IsGroup e inv) {a b c : X} (habc : b ⋆ a = c ⋆ a) : b = c := by
  have h1 : (b ⋆ a) ⋆ inv a = (c ⋆ a) ⋆ inv a := by
    rw [habc]
  rw [h.assoc, h.assoc, h.inverse.2 a, h.identity.2, h.identity.2] at h1
  exact h1

/-- A group has cancellation: the law, from the two lemmas. -/
theorem IsGroup.isCancellable {e : X} {inv : X → X}
    (h : op.IsGroup e inv) : op.IsCancellable := by
  constructor
  . intro a b c habc
    exact h.left_cancel habc
  . intro a b c habc
    exact h.right_cancel habc

/-- An inverse is unique: if `a ⋆ b = e` then `b` is `inv a`. -/
theorem IsGroup.eq_inv_of_op_eq_identity {e : X} {inv : X → X}
    (h : op.IsGroup e inv) {a b : X} (hab : a ⋆ b = e) : b = inv a := by
  exact (h.toIsMonoid.left_inverse_eq_right_inverse (h.inverse.1 a) hab).symm

theorem IsGroup.inv_inv {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a : X) : inv (inv a) = a := by
  exact (h.eq_inv_of_op_eq_identity (h.inverse.1 a)).symm

theorem IsGroup.inv_identity {e : X} {inv : X → X}
    (h : op.IsGroup e inv) : inv e = e := by
  exact (h.eq_inv_of_op_eq_identity (h.identity.1 e)).symm

theorem IsGroup.inv_inj {e : X} {inv : X → X}
    (h : op.IsGroup e inv) {a b : X} : inv a = inv b ↔ a = b := by
  constructor
  . intro hab
    have h1 : inv (inv a) = a := h.inv_inv a
    rw [hab, h.inv_inv b] at h1
    exact h1.symm
  . intro hab
    rw [hab]

theorem IsGroup.inv_op_rev {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a b : X) : inv (a ⋆ b) = inv b ⋆ inv a := by
  have h1 : (a ⋆ b) ⋆ (inv b ⋆ inv a) = e := by
    rw [h.assoc, ← h.assoc b, h.inverse.2 b, h.identity.1, h.inverse.2 a]
  exact (h.eq_inv_of_op_eq_identity h1).symm

/-- In a commutative group the inverse of `a ⋆ b` keeps the order. -/
theorem IsGroup.inv_op {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (hc : op.Commutative) (a b : X) :
    inv (a ⋆ b) = inv a ⋆ inv b := by
  rw [h.inv_op_rev a b, hc (inv b) (inv a)]

theorem IsGroup.inv_op_cancel_left {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a b : X) : inv a ⋆ (a ⋆ b) = b := by
  rw [← h.assoc, h.inverse.1 a, h.identity.1]

theorem IsGroup.op_inv_cancel_left {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a b : X) : a ⋆ (inv a ⋆ b) = b := by
  rw [← h.assoc, h.inverse.2 a, h.identity.1]

theorem IsGroup.op_inv_cancel_right {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a b : X) : a ⋆ b ⋆ inv b = a := by
  rw [h.assoc, h.inverse.2 b, h.identity.2]

theorem IsGroup.inv_op_cancel_right {e : X} {inv : X → X}
    (h : op.IsGroup e inv) (a b : X) : a ⋆ inv b ⋆ b = a := by
  rw [h.assoc, h.inverse.1 b, h.identity.2]

end Star

end BinaryOperation

end Aim

namespace AimSketch

open Aim

-- ## Part 3. The classes are the general laws, and the nouns are the bundles

theorem isAddInverse_iff {X : Type u} [Zero X] [Add X] [Neg X] :
    IsAddInverse X ↔ (addition X).IsInverse 0 (fun a => -a) := by
  constructor
  . intro h
    exact ⟨h.neg_add_cancel, h.add_neg_cancel⟩
  . intro h
    exact { neg_add_cancel := h.1, add_neg_cancel := h.2 }

theorem isMulInverse_iff {X : Type u} [One X] [Mul X] [Inv X] :
    IsMulInverse X ↔ (multiplication X).IsInverse 1 (fun a => a⁻¹) := by
  constructor
  . intro h
    exact ⟨h.inv_mul, h.mul_inv⟩
  . intro h
    exact { inv_mul := h.1, mul_inv := h.2 }

theorem isCancellable_iff {X : Type u} [Add X] :
    IsCancellable X ↔ (addition X).IsCancellable := by
  constructor
  . intro h
    exact ⟨h.add_left_cancel, h.add_right_cancel⟩
  . intro h
    exact { add_left_cancel := h.1, add_right_cancel := h.2 }

-- These four ask for the laws and not for a noun. So they serve a noun,
-- which has the laws, and a lemma that is stated law by law.

theorem isMonoid_addition {X : Type u} [Zero X] [Add X]
    [IsAddAssoc X] [IsZeroAdd X] [IsAddZero X] : (addition X).IsMonoid 0 := by
  exact { assoc := IsAddAssoc.add_assoc
          identity := ⟨IsZeroAdd.zero_add, IsAddZero.add_zero⟩ }

theorem isMonoid_multiplication {X : Type u} [One X] [Mul X]
    [IsMulAssoc X] [IsOneMul X] [IsMulOne X] : (multiplication X).IsMonoid 1 := by
  exact { assoc := IsMulAssoc.mul_assoc
          identity := ⟨IsOneMul.one_mul, IsMulOne.mul_one⟩ }

theorem isGroup_addition {X : Type u} [Zero X] [Add X] [Neg X]
    [IsAddAssoc X] [IsZeroAdd X] [IsAddZero X] [IsNegAddCancel X] [IsAddNegCancel X] :
    (addition X).IsGroup 0 (fun a => -a) := by
  exact { toIsMonoid := isMonoid_addition
          inverse := ⟨IsNegAddCancel.neg_add_cancel, IsAddNegCancel.add_neg_cancel⟩ }

theorem isGroup_multiplication {X : Type u} [One X] [Mul X] [Inv X]
    [IsMulAssoc X] [IsOneMul X] [IsMulOne X] [IsInvMul X] [IsMulInv X] :
    (multiplication X).IsGroup 1 (fun a => a⁻¹) := by
  exact { toIsMonoid := isMonoid_multiplication
          inverse := ⟨IsInvMul.inv_mul, IsMulInv.mul_inv⟩ }

/-- A group written with `+` has cancellation, with no commutativity. -/
theorem isCancellable_of_addGroup {X : Type u} [AddGroup X] : IsCancellable X := by
  exact isCancellable_iff.mpr isGroup_addition.isCancellable

-- ## Part 4. The cases, under Mathlib's names: one line each

theorem add_left_comm {X : Type u} [AddCommMonoid X] (a b c : X) :
    a + (b + c) = b + (a + c) := by
  exact BinaryOperation.Associative.op_left_comm
    (op := addition X) IsAddAssoc.add_assoc IsAddComm.add_comm a b c

theorem mul_left_comm {X : Type u} [CommMonoid X] (a b c : X) :
    a * (b * c) = b * (a * c) := by
  exact BinaryOperation.Associative.op_left_comm
    (op := multiplication X) IsMulAssoc.mul_assoc IsMulComm.mul_comm a b c

theorem add_right_comm {X : Type u} [AddCommMonoid X] (a b c : X) :
    a + b + c = a + c + b := by
  exact BinaryOperation.Associative.op_right_comm
    (op := addition X) IsAddAssoc.add_assoc IsAddComm.add_comm a b c

theorem mul_right_comm {X : Type u} [CommMonoid X] (a b c : X) :
    a * b * c = a * c * b := by
  exact BinaryOperation.Associative.op_right_comm
    (op := multiplication X) IsMulAssoc.mul_assoc IsMulComm.mul_comm a b c

theorem add_add_add_comm {X : Type u} [AddCommMonoid X] (a b c d : X) :
    a + b + (c + d) = a + c + (b + d) := by
  exact BinaryOperation.Associative.op_op_op_comm
    (op := addition X) IsAddAssoc.add_assoc IsAddComm.add_comm a b c d

theorem mul_mul_mul_comm {X : Type u} [CommMonoid X] (a b c d : X) :
    a * b * (c * d) = a * c * (b * d) := by
  exact BinaryOperation.Associative.op_op_op_comm
    (op := multiplication X) IsMulAssoc.mul_assoc IsMulComm.mul_comm a b c d

theorem left_neg_eq_right_neg {X : Type u} [AddMonoid X] {a b c : X}
    (hca : c + a = 0) (hab : a + b = 0) : c = b := by
  exact isMonoid_addition.left_inverse_eq_right_inverse hca hab

theorem left_inv_eq_right_inv {X : Type u} [Monoid X] {a b c : X}
    (hca : c * a = 1) (hab : a * b = 1) : c = b := by
  exact isMonoid_multiplication.left_inverse_eq_right_inverse hca hab

theorem add_left_cancel {X : Type u} [AddGroup X] {a b c : X} (h : a + b = a + c) : b = c := by
  exact isGroup_addition.left_cancel h

theorem mul_left_cancel {X : Type u} [Group X] {a b c : X} (h : a * b = a * c) : b = c := by
  exact isGroup_multiplication.left_cancel h

theorem add_right_cancel {X : Type u} [AddGroup X] {a b c : X} (h : b + a = c + a) : b = c := by
  exact isGroup_addition.right_cancel h

theorem mul_right_cancel {X : Type u} [Group X] {a b c : X} (h : b * a = c * a) : b = c := by
  exact isGroup_multiplication.right_cancel h

theorem eq_neg_of_add_eq_zero_right {X : Type u} [AddGroup X] {a b : X}
    (h : a + b = 0) : b = -a := by
  exact isGroup_addition.eq_inv_of_op_eq_identity h

theorem eq_inv_of_mul_eq_one_right {X : Type u} [Group X] {a b : X}
    (h : a * b = 1) : b = a⁻¹ := by
  exact isGroup_multiplication.eq_inv_of_op_eq_identity h

theorem neg_neg {X : Type u} [AddGroup X] (a : X) : - -a = a := by
  exact isGroup_addition.inv_inv a

theorem inv_inv {X : Type u} [Group X] (a : X) : a⁻¹⁻¹ = a := by
  exact isGroup_multiplication.inv_inv a

theorem neg_zero {X : Type u} [AddGroup X] : -(0 : X) = 0 := by
  exact isGroup_addition.inv_identity

theorem inv_one {X : Type u} [Group X] : (1 : X)⁻¹ = 1 := by
  exact isGroup_multiplication.inv_identity

theorem neg_inj {X : Type u} [AddGroup X] {a b : X} : -a = -b ↔ a = b := by
  exact isGroup_addition.inv_inj

theorem inv_inj {X : Type u} [Group X] {a b : X} : a⁻¹ = b⁻¹ ↔ a = b := by
  exact isGroup_multiplication.inv_inj

theorem neg_add_rev {X : Type u} [AddGroup X] (a b : X) : -(a + b) = -b + -a := by
  exact isGroup_addition.inv_op_rev a b

theorem mul_inv_rev {X : Type u} [Group X] (a b : X) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  exact isGroup_multiplication.inv_op_rev a b

theorem neg_add {X : Type u} [AddCommGroup X] (a b : X) : -(a + b) = -a + -b := by
  exact isGroup_addition.inv_op IsAddComm.add_comm a b

theorem mul_inv {X : Type u} [CommGroup X] (a b : X) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  exact isGroup_multiplication.inv_op IsMulComm.mul_comm a b

theorem neg_add_cancel_left {X : Type u} [AddGroup X] (a b : X) : -a + (a + b) = b := by
  exact isGroup_addition.inv_op_cancel_left a b

theorem inv_mul_cancel_left {X : Type u} [Group X] (a b : X) : a⁻¹ * (a * b) = b := by
  exact isGroup_multiplication.inv_op_cancel_left a b

theorem add_neg_cancel_left {X : Type u} [AddGroup X] (a b : X) : a + (-a + b) = b := by
  exact isGroup_addition.op_inv_cancel_left a b

theorem mul_inv_cancel_left {X : Type u} [Group X] (a b : X) : a * (a⁻¹ * b) = b := by
  exact isGroup_multiplication.op_inv_cancel_left a b

theorem add_neg_cancel_right {X : Type u} [AddGroup X] (a b : X) : a + b + -b = a := by
  exact isGroup_addition.op_inv_cancel_right a b

theorem mul_inv_cancel_right {X : Type u} [Group X] (a b : X) : a * b * b⁻¹ = a := by
  exact isGroup_multiplication.op_inv_cancel_right a b

theorem neg_add_cancel_right {X : Type u} [AddGroup X] (a b : X) : a + -b + b = a := by
  exact isGroup_addition.inv_op_cancel_right a b

theorem inv_mul_cancel_right {X : Type u} [Group X] (a b : X) : a * b⁻¹ * b = a := by
  exact isGroup_multiplication.inv_op_cancel_right a b

-- ## Part 5. A field, and a lemma stated law by law

-- `+` of a field is a group, so every `+` case holds in a field.
example {F : Type u} [Field F] (a b : F) : -(a + b) = -b + -a := by
  exact neg_add_rev a b

-- A named case rewrites in a goal written with `+`.
example {F : Type u} [Field F] (a b : F) : - -a + b = a + b := by
  rw [neg_neg]

-- A star lemma rewrites directly in a goal written with `+`.
example {X : Type u} [AddGroup X] (a b : X) : - -a + b = a + b := by
  rw [isGroup_addition.inv_inv]

-- Both operations of a field are commutative monoids.
example {F : Type u} [Field F] (a b c d : F) : a + b + (c + d) = a + c + (b + d) := by
  exact add_add_add_comm a b c d

example {F : Type u} [Field F] (a b c d : F) : a * b * (c * d) = a * c * (b * d) := by
  exact mul_mul_mul_comm a b c d

-- `*` of a field is a monoid and not a group: `0` has no inverse. The
-- monoid lemma still serves it, with `a ≠ 0` as a hypothesis.
example {F : Type u} [Field F] {a b : F} (ha : a ≠ 0) (hab : a * b = 1) : a⁻¹ = b := by
  exact left_inv_eq_right_inv (inv_mul_cancel₀ a ha) hab

-- A lemma stated law by law, with the hypotheses that `Aim.neg_add_rev`
-- has today in `Aim/Algebra/Theorems/Operation.lean`. The star lemma proves
-- it in one line, so a statement need not change to become a case.
example {R : Type u}
    [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
    (x y : R) : -(x + y) = -y + -x := by
  exact isGroup_addition.inv_op_rev x y

end AimSketch
