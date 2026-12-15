/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Common.Common
import Aim.Algebra.Laws.Operation

/-!
# Lemmas from the laws of operations

Each lemma assumes only the laws it uses, so it holds in every structure that
has those laws: the natural numbers, the integers, and any field.

Some lemmas prove one law from others: `add_zero_of_add_comm` proves the
right identity from the left identity and commutativity, and
`add_left_cancel_of_add_neg` proves cancellation from negation. Each such
lemma is followed by an instance of the law's class in
`Aim/Algebra/Laws/Operation.lean`, so a structure that has the hypotheses
has the law. A structure that is given the law, or proves it another way,
supplies the class itself: the natural numbers have `a + 0 = a` by
definition and cancellation by induction.

The short name of a law asks for the law's class and nothing else. So
`add_comm`, `add_zero`, `add_left_cancel`, `mul_one` and the rest hold in
every structure that has the law, however the structure came to have it: a
field through the instances in this file, the natural numbers through their
own theorems. The names are Mathlib's.

A derivation is named for what it is derived from:
`add_zero_of_add_comm`, `neg_add_cancel_of_add_comm`,
`mul_one_of_mul_comm`, `add_mul_of_mul_comm`. Its instance cites it, so no
instance is defined through a name that needs the instance.

Two short names here are not laws and still assume commutativity:
`inv_mul_cancel₀`, which has no class of its own, and `inv_mul_cancel`.
-/

namespace Aim

universe u

-- ## The laws that no structure here derives
--
-- Each is a law of every structure that has it, so its short name asks for
-- its class and nothing else. The names are Mathlib's.

/-- Addition is associative, in every structure where it is.

  ∀ a b c : R,  a + b + c = a + (b + c) -/
theorem add_assoc {R : Type u} [Add R] [IsAddAssoc R] (a b c : R) :
    a + b + c = a + (b + c) := by
  exact IsAddAssoc.add_assoc a b c

/-- Addition is commutative, in every structure where it is.

  ∀ a b : R,  a + b = b + a -/
theorem add_comm {R : Type u} [Add R] [IsAddComm R] (a b : R) :
    a + b = b + a := by
  exact IsAddComm.add_comm a b

/-- Multiplication is associative, in every structure where it is.

  ∀ a b c : R,  a * b * c = a * (b * c) -/
theorem mul_assoc {R : Type u} [Mul R] [IsMulAssoc R] (a b c : R) :
    a * b * c = a * (b * c) := by
  exact IsMulAssoc.mul_assoc a b c

/-- Multiplication is commutative, in every structure where it is.

  ∀ a b : R,  a * b = b * a -/
theorem mul_comm {R : Type u} [Mul R] [IsMulComm R] (a b : R) :
    a * b = b * a := by
  exact IsMulComm.mul_comm a b

/-- `1 * a = a`, in every structure where one is a left identity for
multiplication. -/
theorem one_mul {R : Type u} [One R] [Mul R] [IsOneMul R] (a : R) :
    1 * a = a := by
  exact IsOneMul.one_mul a

/-- Multiplication distributes over addition from the left, in every
structure where it does.

  ∀ a b c : R,  a * (b + c) = a * b + a * c -/
theorem mul_add {R : Type u} [Add R] [Mul R] [IsMulAdd R] (a b c : R) :
    a * (b + c) = a * b + a * c := by
  exact IsMulAdd.mul_add a b c

/-- `a + -a = 0`, in every structure where negation is an inverse on the
right. -/
theorem add_neg_cancel {R : Type u} [Zero R] [Add R] [Neg R] [IsAddNegCancel R]
    (a : R) : a + -a = 0 := by
  exact IsAddNegCancel.add_neg_cancel a

/-- `a * a⁻¹ = 1` for nonzero `a`, in every structure where each nonzero
element has an inverse on the right. This is the inverse of a field. -/
theorem mul_inv_cancel₀ {R : Type u} [Zero R] [One R] [Mul R] [Inv R]
    [IsMulInvCancel R] (a : R) : a ≠ 0 → a * a⁻¹ = 1 := by
  exact IsMulInvCancel.mul_inv_cancel a

-- ## Reordering addition

/-- Reversing three summands does not change their sum. -/
lemma add_add_rev {R : Type u} [Add R] [IsAddAssoc R] [IsAddComm R]
    (a b c : R) : a + b + c = c + (b + a) := by
  ac_rfl

-- ## Subtraction and division as derived operations

/-- Addition of a negation is subtraction. -/
corollary add_neg_eq_sub {R : Type u}
    [Add R] [Neg R] [Sub R] [IsSubEqAddNeg R] (a b : R) :
    a + -b = a - b := by
  have h : a - b = a + -b := IsSubEqAddNeg.sub_eq_add_neg a b
  exact h.symm

/-- Multiplication by an inverse is division. -/
corollary mul_inv_eq_div {R : Type u}
    [Mul R] [Inv R] [Div R] [IsDivEqMulInv R] (a b : R) :
    a * b⁻¹ = a / b := by
  rw [IsDivEqMulInv.div_eq_mul_inv]

-- ## Reflexivity of equality

/-- Reflexivity of equality as a named theorem (`x = x`). -/
theorem identity {R : Type u} (x : R) : x = x := by
  rfl

-- ## Addition and subtraction: identities, inverses, cancellation

/-- A left identity for addition is a right identity when addition is
commutative. This derives the law; to use the law, cite `add_zero`. -/
corollary add_zero_of_add_comm {R : Type u}
  [Zero R] [Add R] [IsZeroAdd R] [IsAddComm R] (x : R) : x + 0 = x := by
  rw [IsAddComm.add_comm x]
  rw [IsZeroAdd.zero_add]

/-- With commutativity, a left identity for addition is a right identity.
`add_zero_of_add_comm` is the proof. -/
instance {R : Type u} [Zero R] [Add R] [IsZeroAdd R] [IsAddComm R] :
    IsAddZero R :=
  ⟨add_zero_of_add_comm⟩

-- | `add_zero` | `x + 0 = x` | `zero_add` (ax) | Z a |
/-- `x + 0 = x`, in every structure where zero is a right identity for
addition. -/
corollary add_zero {R : Type u}
  [Zero R] [Add R] [IsAddZero R] (x : R) : x + 0 = x := by
  exact IsAddZero.add_zero x

-- | `zero_add` | `0 + x = x` | `zero_add` (ax) | Z a |
/-- `0 + x = x`, in every structure where zero is a left identity for
addition. -/
corollary zero_add {R : Type u}
  [Zero R] [Add R] [IsZeroAdd R] (x : R) : 0 + x = x := by
  exact IsZeroAdd.zero_add x

-- | `zero_unique` (left) | `(∀ x, z + x = x) → z = 0` | `(∀ x, x + z = x) → z = 0` | Z a.1° |
proposition zero_unique {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddComm R] (z : R) : (∀ x, z + x = x) → z = 0 := by
  intro h
  have hx0 := h 0
  rw [add_zero] at hx0
  exact hx0

-- | `zero_unique_right` | `(∀ x, x + z = x) → z = 0` | `zero_unique` | Z a.1° |
proposition zero_unique_right {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddComm R] (z : R) : (∀ x, x + z = x) → z = 0 := by
  intro h
  have hx0 := h 0
  rw [zero_add] at hx0
  exact hx0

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
proposition eq_neg_of_add_eq_zero_right {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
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
proposition eq_neg_of_add_eq_zero_left {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
  (x y : R) : y + x = 0 → y = -x := by
  intro h
  have heq : y + x + -x = 0 + -x := congrArg (· + -x) h
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsZeroAdd.zero_add] at heq
  rw [add_zero] at heq
  exact heq

/-- With negation, a summand on the left can be cancelled. This derives
the law; to use the law, cite `add_left_cancel`. -/
proposition add_left_cancel_of_add_neg {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
  (x y z : R) : x + y = x + z → y = z := by
  intro h
  have heq : x + y + -x = x + z + -x := congrArg (· + -x) h
  rw [IsAddComm.add_comm x y] at heq
  rw [IsAddComm.add_comm x z] at heq
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [add_zero] at heq
  rw [add_zero] at heq
  exact heq

/-- A structure with negation has cancellation on the left.
`add_left_cancel_of_add_neg` is the proof. -/
instance {R : Type u}
    [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R] :
    IsAddLeftCancel R :=
  ⟨add_left_cancel_of_add_neg⟩

-- | `proposition` | `add_left_cancel` | `x + y = x + z → y = z` | `add_right_cancel` | Z a.3° |
/-- A summand on the left can be cancelled, in every structure that has
cancellation on the left. -/
proposition add_left_cancel {R : Type u}
  [Add R] [IsAddLeftCancel R] (x y z : R) : x + y = x + z → y = z := by
  exact IsAddLeftCancel.add_left_cancel x y z

/-- With negation, a summand on the right can be cancelled. This derives
the law; to use the law, cite `add_right_cancel`. -/
proposition add_right_cancel_of_add_neg {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
  (x y z : R) : y + x = z + x → y = z := by
  intro h
  have heq : y + x + -x = z + x + -x := congrArg (· + -x) h
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [add_zero] at heq
  rw [add_zero] at heq
  exact heq

/-- A structure with negation has cancellation on the right.
`add_right_cancel_of_add_neg` is the proof. -/
instance {R : Type u}
    [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R] :
    IsAddRightCancel R :=
  ⟨add_right_cancel_of_add_neg⟩

-- | `proposition` | `add_right_cancel` | `y + x = z + x → y = z` | `add_left_cancel` | Z a.3° |
/-- A summand on the right can be cancelled, in every structure that has
cancellation on the right. -/
proposition add_right_cancel {R : Type u}
  [Add R] [IsAddRightCancel R] (x y z : R) : y + x = z + x → y = z := by
  exact IsAddRightCancel.add_right_cancel x y z

-- | `proposition` | `add_eq_iff_eq_sub` | `x + a = b ↔ x = b - a` | `a + x = b ↔ x = b - a` | Z a.3° |
proposition add_eq_iff_eq_sub {R : Type u}
  [Add R] [Sub R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R] [IsSubEqAddNeg R]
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
proposition add_eq_iff_eq_sub_left {R : Type u}
  [Add R] [Sub R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R] [IsSubEqAddNeg R]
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
corollary neg_neg {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
  (x : R) : -(-x) = x := by
  have h : -x + x = 0 := neg_add_cancel x
  have heq : x = -(-x) := eq_neg_of_add_eq_zero_right (-x) x h
  exact heq.symm

-- | `corollary` | `neg_zero` | `-0 = 0` | — | — |
corollary neg_zero {R : Type u}
  [Add R] [Zero R] [Neg R] [IsZeroAdd R] [IsAddNegCancel R] :
  -(0 : R) = 0 := by
  have h : (0 : R) + -0 = 0 := IsAddNegCancel.add_neg_cancel 0
  rw [IsZeroAdd.zero_add] at h
  exact h

-- | `lemma` | `neg_eq_iff_eq_neg` | `-x = y ↔ x = -y` | `neg_inj : -x = -y ↔ x = y` | — |
lemma neg_eq_iff_eq_neg {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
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
corollary sub_self {R : Type u}
  [Add R] [Neg R] [Sub R] [Zero R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x : R) : x - x = (0:R) := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddNegCancel.add_neg_cancel]

-- | `corollary` | `sub_zero` | `x - 0 = x` | — | — |
/-- Subtracting zero changes nothing. -/
corollary sub_zero {R : Type u}
  [Add R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsAddComm R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x : R) : x - 0 = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [neg_zero]
  rw [add_zero]

-- | `lemma` | `sub_eq_zero` | `x - y = 0 ↔ x = y` | `sub_ne_zero` | — |
lemma sub_eq_zero {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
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
lemma neg_add_rev {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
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
lemma neg_sub {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : -(x - y) = y - x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg x y]
  rw [IsSubEqAddNeg.sub_eq_add_neg y x]
  rw [neg_add_rev]
  rw [neg_neg]

-- | `lemma` | `add_sub_cancel_right` | `x + y - y = x` | `add_sub_cancel_left` | — |
lemma add_sub_cancel_right {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x + y - y = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddAssoc.add_assoc]
  rw [IsAddNegCancel.add_neg_cancel]
  rw [add_zero]

-- | `lemma` | `add_sub_cancel_left` | `y + x - y = x` | `add_sub_cancel_right` | — |
lemma add_sub_cancel_left {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : y + x - y = x := by
  rw [IsAddComm.add_comm y x]
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddAssoc.add_assoc]
  rw [IsAddNegCancel.add_neg_cancel]
  rw [add_zero]

-- | `lemma` | `sub_add_cancel` | `x - y + y = x` | `add_sub_cancel` | — |
lemma sub_add_cancel {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x - y + y = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [IsAddAssoc.add_assoc]
  rw [neg_add_cancel]
  rw [add_zero]


-- | `lemma` | `add_sub_cancel` | `y + (x - y) = x` | `sub_add_cancel` | — |
lemma add_sub_cancel {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : y + (x - y) = x := by
  rw [IsSubEqAddNeg.sub_eq_add_neg]
  rw [<-IsAddAssoc.add_assoc]
  rw [IsAddComm.add_comm y x]
  rw [IsAddAssoc.add_assoc]
  rw [IsAddNegCancel.add_neg_cancel]
  rw [add_zero]

-- | `lemma` | `sub_sub` | `x - y - z = x - (y + z)` | `sub_add : x - y + z = x - (y - z)` | — |
lemma sub_sub {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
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

-- ## Subtraction: the remaining identities
--
-- Added 15 December 2026. The statements are Mathlib's, and so are the
-- names. Each is stated with the nine classes the lemmas above use; a proof may
-- need fewer.

-- | `lemma` | `zero_sub` | `0 - x = -x` | `sub_zero` | — |
/-- Subtracting from zero is negation.

  ∀ x : R,  0 - x = -x -/
lemma zero_sub {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x : R) : 0 - x = -x := by
  sorry

-- | `lemma` | `sub_ne_zero` | `x - y ≠ 0 ↔ x ≠ y` | `sub_eq_zero` | — |
/-- A difference is not zero exactly when the two elements differ.

  ∀ x y : R,  x - y ≠ 0 ↔ x ≠ y -/
lemma sub_ne_zero {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x - y ≠ 0 ↔ x ≠ y := by
  sorry

-- | `lemma` | `sub_neg_eq_add` | `x - -y = x + y` | — | — |
/-- Subtracting a negation is adding.

  ∀ x y : R,  x - -y = x + y -/
lemma sub_neg_eq_add {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x - -y = x + y := by
  sorry

-- | `lemma` | `neg_add_eq_sub` | `-x + y = y - x` | `sub_eq_neg_add` | — |
/-- A negation added in front is a subtraction.

  ∀ x y : R,  -x + y = y - x -/
lemma neg_add_eq_sub {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : -x + y = y - x := by
  sorry

-- | `lemma` | `sub_eq_neg_add` | `x - y = -y + x` | `neg_add_eq_sub` | — |
/-- A subtraction is a negation added in front.

  ∀ x y : R,  x - y = -y + x -/
lemma sub_eq_neg_add {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x - y = -y + x := by
  sorry

-- | `lemma` | `sub_sub_cancel` | `x - (x - y) = y` | `sub_sub_cancel_left` | — |
/-- Subtracting a difference from its first term leaves the second.

  ∀ x y : R,  x - (x - y) = y -/
lemma sub_sub_cancel {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x - (x - y) = y := by
  sorry

-- | `lemma` | `sub_sub_cancel_left` | `x - y - x = -y` | `sub_sub_cancel` | — |
/-- Subtracting the first term from a difference leaves the negation of
the second.

  ∀ x y : R,  x - y - x = -y -/
lemma sub_sub_cancel_left {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y : R) : x - y - x = -y := by
  sorry

-- | `lemma` | `sub_add_eq_sub_sub` | `x - (y + z) = x - y - z` | `sub_sub` | — |
/-- Subtracting a sum is subtracting each term. `sub_sub` read from right
to left.

  ∀ x y z : R,  x - (y + z) = x - y - z -/
lemma sub_add_eq_sub_sub {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y z : R) : x - (y + z) = x - y - z := by
  sorry

-- | `lemma` | `sub_add_eq_add_sub` | `x - y + z = x + z - y` | — | — |
/-- A subtraction followed by an addition may be done in the other order.

  ∀ x y z : R,  x - y + z = x + z - y -/
lemma sub_add_eq_add_sub {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y z : R) : x - y + z = x + z - y := by
  sorry

-- | `lemma` | `add_sub_assoc` | `x + y - z = x + (y - z)` | — | — |
/-- Brackets may be moved across an addition followed by a subtraction.

  ∀ x y z : R,  x + y - z = x + (y - z) -/
lemma add_sub_assoc {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y z : R) : x + y - z = x + (y - z) := by
  sorry

-- | `lemma` | `sub_sub_sub_cancel_right` | `x - z - (y - z) = x - y` | — | — |
/-- The same element subtracted from both terms of a difference cancels.

  ∀ x y z : R,  x - z - (y - z) = x - y -/
lemma sub_sub_sub_cancel_right {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y z : R) : x - z - (y - z) = x - y := by
  sorry

-- | `lemma` | `sub_add_sub_cancel` | `x - y + (y - z) = x - z` | — | — |
/-- Two differences with a common middle term add to the difference of
the outer terms.

  ∀ x y z : R,  x - y + (y - z) = x - z -/
lemma sub_add_sub_cancel {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  (x y z : R) : x - y + (y - z) = x - z := by
  sorry

-- | `lemma` | `sub_right_inj` | `x - y = x - z ↔ y = z` | `sub_left_inj` | — |
/-- Subtracting from the same element is injective.

  ∀ x y z : R,  x - y = x - z ↔ y = z -/
lemma sub_right_inj {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  {x y z : R} : x - y = x - z ↔ y = z := by
  sorry

-- | `lemma` | `sub_left_inj` | `y - x = z - x ↔ y = z` | `sub_right_inj` | — |
/-- Subtracting the same element is injective.

  ∀ x y z : R,  y - x = z - x ↔ y = z -/
lemma sub_left_inj {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  {x y z : R} : y - x = z - x ↔ y = z := by
  sorry

-- | `lemma` | `sub_eq_iff_eq_add` | `x - y = z ↔ x = z + y` | `add_eq_iff_eq_sub` | — |
/-- A subtracted term moves across `=` as an added term.

  ∀ x y z : R,  x - y = z ↔ x = z + y -/
lemma sub_eq_iff_eq_add {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  {x y z : R} : x - y = z ↔ x = z + y := by
  sorry

-- | `lemma` | `eq_sub_of_add_eq` | `x + z = y → x = y - z` | `sub_eq_of_eq_add` | — |
/-- An added term moves across `=` as a subtracted term.

  ∀ x y z : R,  x + z = y → x = y - z -/
lemma eq_sub_of_add_eq {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  {x y z : R} (h : x + z = y) : x = y - z := by
  sorry

-- | `lemma` | `sub_eq_of_eq_add` | `x = z + y → x - y = z` | `eq_sub_of_add_eq` | — |
/-- An added term on the right of `=` moves to the left as a subtracted
term.

  ∀ x y z : R,  x = z + y → x - y = z -/
lemma sub_eq_of_eq_add {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Sub R] [Zero R] [IsZeroAdd R] [IsSubEqAddNeg R] [IsAddNegCancel R]
  {x y z : R} (h : x = z + y) : x - y = z := by
  sorry

-- ## Addition and negation: the remaining identities

-- | `lemma` | `add_left_comm` | `x + (y + z) = y + (x + z)` | — | — |
/-- The first two of three summands exchange.

  ∀ x y z : R,  x + (y + z) = y + (x + z) -/
lemma add_left_comm {R : Type u}
  [Add R] [IsAddAssoc R] [IsAddComm R]
  (x y z : R) : x + (y + z) = y + (x + z) := by
  sorry

-- | `lemma` | `add_right_comm` | `x + y + z = x + z + y` | — | — |
/-- The last two of three summands exchange.

  ∀ x y z : R,  x + y + z = x + z + y -/
lemma add_right_comm {R : Type u}
  [Add R] [IsAddAssoc R] [IsAddComm R]
  (x y z : R) : x + y + z = x + z + y := by
  sorry

-- | `lemma` | `add_add_add_comm` | `x + y + (z + w) = x + z + (y + w)` | — | — |
/-- The two middle summands of a sum of two sums exchange.

  ∀ x y z w : R,  x + y + (z + w) = x + z + (y + w) -/
lemma add_add_add_comm {R : Type u}
  [Add R] [IsAddAssoc R] [IsAddComm R]
  (x y z w : R) : x + y + (z + w) = x + z + (y + w) := by
  sorry

-- | `lemma` | `add_left_inj` | `y + x = z + x ↔ y = z` | — | — |
/-- A summand on the right cancels from both sides of `=`, as an equivalence.

  ∀ x y z : R,  y + x = z + x ↔ y = z -/
lemma add_left_inj {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  (x : R) {y z : R} : y + x = z + x ↔ y = z := by
  sorry

-- | `lemma` | `add_right_inj` | `x + y = x + z ↔ y = z` | — | — |
/-- A summand on the left cancels from both sides of `=`, as an equivalence.

  ∀ x y z : R,  x + y = x + z ↔ y = z -/
lemma add_right_inj {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  (x : R) {y z : R} : x + y = x + z ↔ y = z := by
  sorry

-- | `lemma` | `neg_add_cancel_left` | `-x + (x + y) = y` | — | — |
/-- A negation in front cancels the first summand.

  ∀ x y : R,  -x + (x + y) = y -/
lemma neg_add_cancel_left {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  (x y : R) : -x + (x + y) = y := by
  sorry

-- | `lemma` | `add_neg_cancel_left` | `x + (-x + y) = y` | — | — |
/-- An element in front cancels its negation as first summand.

  ∀ x y : R,  x + (-x + y) = y -/
lemma add_neg_cancel_left {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  (x y : R) : x + (-x + y) = y := by
  sorry

-- | `lemma` | `neg_add_cancel_right` | `x + -y + y = x` | — | — |
/-- An added negation and then the element cancel.

  ∀ x y : R,  x + -y + y = x -/
lemma neg_add_cancel_right {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  (x y : R) : x + -y + y = x := by
  sorry

-- | `lemma` | `add_neg_cancel_right` | `x + y + -y = x` | — | — |
/-- An added element and then its negation cancel.

  ∀ x y : R,  x + y + -y = x -/
lemma add_neg_cancel_right {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  (x y : R) : x + y + -y = x := by
  sorry

-- | `lemma` | `add_eq_zero_iff_eq_neg` | `x + y = 0 ↔ x = -y` | — | — |
/-- A sum is zero exactly when the first summand is the negation of the second.

  ∀ x y : R,  x + y = 0 ↔ x = -y -/
lemma add_eq_zero_iff_eq_neg {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  {x y : R} : x + y = 0 ↔ x = -y := by
  sorry

-- | `lemma` | `add_eq_zero_iff_neg_eq` | `x + y = 0 ↔ -x = y` | — | — |
/-- A sum is zero exactly when the negation of the first summand is the second.

  ∀ x y : R,  x + y = 0 ↔ -x = y -/
lemma add_eq_zero_iff_neg_eq {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  {x y : R} : x + y = 0 ↔ -x = y := by
  sorry

-- | `lemma` | `eq_neg_iff_add_eq_zero` | `x = -y ↔ x + y = 0` | — | — |
/-- `add_eq_zero_iff_eq_neg` read the other way.

  ∀ x y : R,  x = -y ↔ x + y = 0 -/
lemma eq_neg_iff_add_eq_zero {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  {x y : R} : x = -y ↔ x + y = 0 := by
  sorry

-- | `lemma` | `neg_eq_zero` | `-x = 0 ↔ x = 0` | — | — |
/-- A negation is zero exactly when the element is.

  ∀ x : R,  -x = 0 ↔ x = 0 -/
lemma neg_eq_zero {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  {x : R} : -x = 0 ↔ x = 0 := by
  sorry

-- | `lemma` | `neg_ne_zero` | `-x ≠ 0 ↔ x ≠ 0` | — | — |
/-- A negation is nonzero exactly when the element is.

  ∀ x : R,  -x ≠ 0 ↔ x ≠ 0 -/
lemma neg_ne_zero {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  {x : R} : -x ≠ 0 ↔ x ≠ 0 := by
  sorry

-- | `lemma` | `neg_inj` | `-x = -y ↔ x = y` | — | — |
/-- Elements with the same negation are equal.

  ∀ x y : R,  -x = -y ↔ x = y -/
lemma neg_inj {R : Type u}
  [Add R] [IsAddComm R] [IsAddAssoc R] [Neg R] [Zero R] [IsZeroAdd R] [IsAddNegCancel R]
  {x y : R} : -x = -y ↔ x = y := by
  sorry

-- ## Multiplication and division: identities, inverses, cancellation, distributivity

/-- A left identity for multiplication is a right identity when
multiplication is commutative. This derives the law; to use the law, cite
`mul_one`. -/
corollary mul_one_of_mul_comm {R : Type u}
  [One R] [Mul R] [IsOneMul R] [IsMulComm R]
  (x : R) : x * 1 = x := by
  rw [IsMulComm.mul_comm x]
  rw [IsOneMul.one_mul]

/-- With commutativity, a left identity for multiplication is a right
identity. `mul_one_of_mul_comm` is the proof. -/
instance {R : Type u} [One R] [Mul R] [IsOneMul R] [IsMulComm R] :
    IsMulOne R :=
  ⟨mul_one_of_mul_comm⟩

-- | `corollary` | `mul_one` | `x * 1 = x` | `one_mul` | Z b |
/-- `x * 1 = x`, in every structure where one is a right identity for
multiplication. -/
corollary mul_one {R : Type u}
  [One R] [Mul R] [IsMulOne R]
  (x : R) : x * 1 = x := by
  exact IsMulOne.mul_one x

-- | `proposition` | `one_unique` (right) | `(∀ x, x * e = x) → e = 1` | `one_unique_left` | Z b.1° |
proposition one_unique {R : Type u}
  [One R] [Mul R] [IsOneMul R]
  (e : R) : (∀ x, x * e = x) → e = 1 := by
  intro h
  have hx1 := h 1
  rw [IsOneMul.one_mul] at hx1
  exact hx1

-- | `proposition` | `one_unique_left` | `(∀ x, e * x = x) → e = 1` | `one_unique` | Z b.1° |
proposition one_unique_left {R : Type u}
  [One R] [Mul R] [IsOneMul R] [IsMulComm R]
  (e : R) : (∀ x, e * x = x) → e = 1 := by
  intro h
  have hx1 := h 1
  rw [mul_one] at hx1
  exact hx1

-- | `corollary` | `inv_mul_cancel₀` | `x ≠ 0 → x⁻¹ * x = 1` | `mul_inv_cancel` (ax) | — |
corollary inv_mul_cancel₀ {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [IsMulInvCancel R] [IsMulComm R]
  (x : R) : x ≠ 0 → x⁻¹ * x = 1 := by
  intro hne0
  rw [IsMulComm.mul_comm]
  rw [IsMulInvCancel.mul_inv_cancel]
  exact hne0

/-- `x⁻¹ * x = 1`, for every `x`, when multiplication is commutative and
every element has an inverse on the right. This is the law of a group;
`inv_mul_cancel₀` is the law of a field, for nonzero `x`. -/
corollary inv_mul_cancel {R : Type u}
  [One R] [Mul R] [Inv R] [IsMulInv R] [IsMulComm R]
  (x : R) : x⁻¹ * x = 1 := by
  rw [IsMulComm.mul_comm]
  rw [IsMulInv.mul_inv]

/-- With commutativity, an inverse on the right for multiplication is an
inverse on the left. `inv_mul_cancel` is the proof. -/
instance {R : Type u} [One R] [Mul R] [Inv R] [IsMulInv R] [IsMulComm R] :
    IsInvMul R :=
  ⟨inv_mul_cancel⟩

-- | `proposition` | `inv_unique` (right) | `x ≠ 0 → x * y = 1 → y = x⁻¹` | `inv_unique_left` | Z b.2° |
proposition inv_unique {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R]
  (x y : R) : x ≠ 0 → x * y = 1 → y = x⁻¹ := by
  intro hne0
  intro hxy
  have heq : x⁻¹ * (x * y) = x⁻¹ * 1 := congrArg (x⁻¹ * ·) hxy
  rw [<-IsMulAssoc.mul_assoc] at heq
  rw [inv_mul_cancel₀ x hne0] at heq
  rw [IsOneMul.one_mul] at heq
  rw [mul_one] at heq
  exact heq

-- | `proposition` | `inv_unique_left` | `x ≠ 0 → y * x = 1 → y = x⁻¹` | `inv_unique` | Z b.2° |
proposition inv_unique_left {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R]
  (x y : R) : x ≠ 0 → y * x = 1 → y = x⁻¹ := by
  intro hxne0
  intro hyx
  have heq : (y * x) * x⁻¹ = 1 * x⁻¹ := congrArg (· * x⁻¹) hyx
  rw [IsMulAssoc.mul_assoc] at heq
  rw [IsMulComm.mul_comm x x⁻¹] at heq
  rw [inv_mul_cancel₀ x hxne0] at heq
  rw [mul_one] at heq
  rw [IsOneMul.one_mul] at heq
  exact heq

-- | `proposition` | `mul_left_cancel₀` | `x ≠ 0 → x * y = x * z → y = z` | `mul_right_cancel₀` | Z b.3° |
proposition mul_left_cancel₀ {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R]
  (x y z : R) : x ≠ 0 → x * y = x * z → y = z := by
  intro hxne0
  intro hxy
  have heq : x⁻¹ * (x * y) = x⁻¹ * (x * z) := congrArg (x⁻¹ * ·) hxy
  rw [<-IsMulAssoc.mul_assoc] at heq
  rw [inv_mul_cancel₀ x hxne0] at heq
  rw [IsOneMul.one_mul] at heq
  rw [<-IsMulAssoc.mul_assoc] at heq
  rw [IsMulComm.mul_comm] at heq
  rw [inv_mul_cancel₀ x hxne0] at heq
  rw [mul_one] at heq
  exact heq

-- | `proposition` | `mul_right_cancel₀` | `x ≠ 0 → y * x = z * x → y = z` | `mul_left_cancel₀` | Z b.3° |
proposition mul_right_cancel₀ {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R]
  (x y z : R) : x ≠ 0 → y * x = z * x → y = z := by
  intro hxne0
  intro hxy
  apply mul_left_cancel₀ x y z hxne0
  rw [IsMulComm.mul_comm x y, IsMulComm.mul_comm x z]
  exact hxy

-- | `lemma` | `mul_div_cancel_right₀` | `y ≠ 0 → x * y / y = x` | `mul_div_cancel_left₀` | — |
lemma mul_div_cancel_right₀ {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [Div R]
  [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R] [IsDivEqMulInv R]
  (x y : R) (hy : y ≠ 0) : x * y / y = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `mul_div_cancel_left₀` | `y ≠ 0 → y * x / y = x` | `mul_div_cancel_right₀` | — |
lemma mul_div_cancel_left₀ {R : Type u}
    [Zero R] [One R] [Mul R] [Inv R] [Div R]
    [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R]
    [IsOneMul R] [IsDivEqMulInv R]
    (x y : R) (hy : y ≠ 0) : y * x / y = x := by
  rw [IsMulComm.mul_comm y x]
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `div_mul_cancel₀` | `y ≠ 0 → x / y * y = x` | `mul_div_cancel₀` | — |
lemma div_mul_cancel₀ {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [Div R]
  [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R] [IsDivEqMulInv R]
  (x y : R) (hy : y ≠ 0) : x / y * y = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulComm.mul_comm y⁻¹ y]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `mul_div_cancel₀` | `y ≠ 0 → y * (x / y) = x` | `div_mul_cancel₀` | — |
lemma mul_div_cancel₀ {R : Type u}
  [Zero R] [One R] [Mul R] [Inv R] [Div R]
  [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R] [IsDivEqMulInv R]
  (x y : R) (hy : y ≠ 0) : y * (x / y) = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [<-IsMulAssoc.mul_assoc]
  rw [IsMulComm.mul_comm y x]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `proposition` | `mul_eq_iff_eq_div` (left) | `a ≠ 0 → (a * x = b ↔ x = b / a)` | `mul_eq_iff_eq_div_right` | Z b.3° |
proposition mul_eq_iff_eq_div {R : Type u}
  [Zero R] [One R] [Mul R] [Div R] [Inv R]
  [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R] [IsDivEqMulInv R]
  (a x b : R) : a ≠ 0 → (a * x = b ↔ x = b / a) := by
  intro hane0
  constructor
  . -- (⇒) divide both sides by a
    intro h
    have heq : a * x / a = b / a := congrArg (· / a) h
    rw [IsDivEqMulInv.div_eq_mul_inv] at heq
    rw [IsMulComm.mul_comm a x] at heq
    rw [IsMulAssoc.mul_assoc] at heq
    rw [IsMulInvCancel.mul_inv_cancel a hane0] at heq
    rw [mul_one] at heq
    exact heq
  . -- (⇐) multiply both sides by a
    intro h
    have heq : a * x = a * (b / a) := congrArg (fun t => a * t) h
    rw [mul_div_cancel₀ b a hane0] at heq
    exact heq

-- | `proposition` | `mul_eq_iff_eq_div_right` | `a ≠ 0 → (x * a = b ↔ x = b / a)` | `mul_eq_iff_eq_div` | Z b.3° |
proposition mul_eq_iff_eq_div_right {R : Type u}
  [Zero R] [One R] [Mul R] [Div R] [Inv R]
  [IsMulInvCancel R] [IsMulComm R] [IsMulAssoc R] [IsOneMul R] [IsDivEqMulInv R]
  (a x b : R) : a ≠ 0 → (x * a = b ↔ x = b / a) := by
  intro hane0
  constructor
  . -- (⇒) multiply both sides by a⁻¹
    intro hxa
    have heq : x * a * a⁻¹ = b * a⁻¹ := congrArg (· * a⁻¹) hxa
    rw [IsMulAssoc.mul_assoc] at heq
    rw [IsMulInvCancel.mul_inv_cancel a hane0] at heq
    rw [mul_one] at heq
    rw [mul_inv_eq_div b a] at heq
    exact heq
  . -- (⇐) multiply both sides by a
    intro h
    have heq : x * a = b / a * a := congrArg (· * a) h
    rw [IsDivEqMulInv.div_eq_mul_inv b a] at heq
    rw [IsMulAssoc.mul_assoc] at heq
    rw [inv_mul_cancel₀ a hane0] at heq
    rw [mul_one] at heq
    exact heq


/-- Distributivity from the left gives distributivity from the right when
multiplication is commutative. This derives the law; to use the law, cite
`add_mul`. -/
corollary add_mul_of_mul_comm {R : Type u}
  [Add R] [Mul R] [IsMulComm R] [IsMulAdd R]
  (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [IsMulComm.mul_comm]
  rw [IsMulAdd.mul_add]
  rw [IsMulComm.mul_comm]
  rw [IsMulComm.mul_comm b c]

/-- With commutativity, distributivity from the left gives distributivity
from the right. `add_mul_of_mul_comm` is the proof. -/
instance {R : Type u} [Add R] [Mul R] [IsMulComm R] [IsMulAdd R] :
    IsAddMul R :=
  ⟨add_mul_of_mul_comm⟩

-- | `corollary` | `add_mul` | `(a + b) * c = a * c + b * c` | `mul_add` | — |
/-- Multiplication distributes over addition from the right, in every
structure where it does. -/
corollary add_mul {R : Type u}
  [Add R] [Mul R] [IsAddMul R]
  (a b c : R) : (a + b) * c = a * c + b * c := by
  exact IsAddMul.add_mul a b c

end Aim
