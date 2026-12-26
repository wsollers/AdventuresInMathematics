/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Relations.Functions.Theorems.Graph

/-!
# Sketch: a binary operation, its laws, and addition and multiplication

This file is a sketch kept beside the design note
`architecture/algebra-moves-and-certificates.md`, Part 1b. It is not part of
the library: nothing imports it, it is not under `Aim/`, and its
declarations are in the namespace `AimSketch`. It records what was compiled
on 8 December 2026 so that the code is not lost.

The same day its content was implemented under `Aim/`, with some theorems
renamed: `Aim/Algebra/Laws/Operation.lean`,
`Aim/Algebra/Theorems/BinaryOperation.lean`,
`Aim/Algebra/Operations/Interface/LawOfComposition.lean` and
`Aim/Algebra/Operations/Theorems/LawOfComposition.lean`. Those files are the ones to cite;
this one is kept as the record of the sketch.

To check it:

    lake env lean architecture/sketches/Operations.lean

Every proof is written; no proof is left open.

What it holds:

* `BinaryOperation X` and the laws of one operation, each stated once for
  any operation: associative, commutative, identity, absorbing element.
* The law of two operations: distributivity.
* The operation certificate: every binary operation, read as a relation
  from pairs to elements, is total and single-valued.
* `addition X` and `multiplication X`, the operations written `+` and `*`,
  and for each law class of `Aim/Algebra/Laws/Operation.lean` a theorem
  saying that the class states the general law of that operation.
* A non-example for the identity.

The names of the definitions are those of
`architecture/relations-functions-maps.md`, section "Operations". The names
of the theorems were not checked against the naming rule.
-/

namespace AimSketch
open Aim

universe u

-- ## The operation

/-- A binary operation on `X`: a function that takes two elements of `X`
and gives an element of `X`. -/
abbrev BinaryOperation (X : Type u) : Type u := X → X → X

namespace BinaryOperation

-- ## Laws of one operation

/-- The operation is associative. -/
def Associative {X : Type u} (op : BinaryOperation X) : Prop :=
    ∀ a b c : X, op (op a b) c = op a (op b c)

/-- The operation is commutative. -/
def Commutative {X : Type u} (op : BinaryOperation X) : Prop :=
    ∀ a b : X, op a b = op b a

/-- `e` is a left identity of the operation: `op e a = a` for every `a`. -/
def IsLeftIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
    ∀ a : X, op e a = a

/-- `e` is a right identity of the operation: `op a e = a` for every `a`. -/
def IsRightIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
    ∀ a : X, op a e = a

/-- `e` is an identity of the operation: a left identity and a right
identity. -/
def IsIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
    op.IsLeftIdentity e ∧ op.IsRightIdentity e

/-- The operation has an identity. -/
def HasIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ e : X, op.IsIdentity e

/-- `z` is a left absorbing element of the operation: `op z a = z` for
every `a`. -/
def IsLeftAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
    ∀ a : X, op z a = z

/-- `z` is a right absorbing element of the operation: `op a z = z` for
every `a`. -/
def IsRightAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
    ∀ a : X, op a z = z

/-- `z` is an absorbing element of the operation. -/
def IsAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
    op.IsLeftAbsorbing z ∧ op.IsRightAbsorbing z

-- ## Laws of two operations

/-- `mul` distributes over `add` from the left:
`mul a (add b c) = add (mul a b) (mul a c)`. -/
def LeftDistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
    ∀ a b c : X, mul a (add b c) = add (mul a b) (mul a c)

/-- `mul` distributes over `add` from the right:
`mul (add a b) c = add (mul a c) (mul b c)`. -/
def RightDistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
    ∀ a b c : X, mul (add a b) c = add (mul a c) (mul b c)

/-- `mul` distributes over `add`. -/
def DistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
    mul.LeftDistributiveOver add ∧ mul.RightDistributiveOver add

-- ## The operation certificate

/-- The operation as a relation from pairs to elements. -/
def toRelation {X : Type u} (op : BinaryOperation X) : Relation (X × X) X :=
    graph (fun p : X × X => op p.1 p.2)

/-- Every binary operation is total: each pair has an answer. -/
theorem toRelation_total {X : Type u} (op : BinaryOperation X) :
    op.toRelation.Total := by
    exact graph_total (fun p : X × X => op p.1 p.2)

/-- Every binary operation is single-valued: each pair has one answer. -/
theorem toRelation_singleValued {X : Type u} (op : BinaryOperation X) :
    op.toRelation.SingleValued := by
    exact graph_singleValued (fun p : X × X => op p.1 p.2)

-- ## Theorems that hold for every operation

/-- A left identity and a right identity are equal. -/
theorem left_identity_eq_right_identity {X : Type u} (op : BinaryOperation X)
    (e f : X) (he : op.IsLeftIdentity e) (hf : op.IsRightIdentity f) :
    e = f := by
    have h1 : op e f = f := he f
    have h2 : op e f = e := hf e
    rw [h2] at h1
    exact h1

/-- An operation has at most one identity. -/
theorem identity_unique {X : Type u} (op : BinaryOperation X)
    (e f : X) (he : op.IsIdentity e) (hf : op.IsIdentity f) : e = f := by
    exact left_identity_eq_right_identity op e f he.1 hf.2

/-- For a commutative operation a left identity is an identity. -/
theorem isIdentity_of_commutative {X : Type u} (op : BinaryOperation X)
    (hc : op.Commutative) (e : X) (he : op.IsLeftIdentity e) :
    op.IsIdentity e := by
    constructor
    . exact he
    .
        intro a
        rw [hc a e]
        exact he a

/-- A left absorbing element and a right absorbing element are equal. -/
theorem left_absorbing_eq_right_absorbing {X : Type u}
    (op : BinaryOperation X) (z w : X)
    (hz : op.IsLeftAbsorbing z) (hw : op.IsRightAbsorbing w) : z = w := by
    have h1 : op z w = z := hz w
    have h2 : op z w = w := hw z
    rw [h1] at h2
    exact h2

/-- An operation has at most one absorbing element. -/
theorem absorbing_unique {X : Type u} (op : BinaryOperation X)
    (z w : X) (hz : op.IsAbsorbing z) (hw : op.IsAbsorbing w) : z = w := by
    exact left_absorbing_eq_right_absorbing op z w hz.1 hw.2

/-- For a commutative `mul`, distributing from the left gives distributing
from the right. -/
theorem distributiveOver_of_commutative {X : Type u}
    (mul add : BinaryOperation X) (hc : mul.Commutative)
    (hl : mul.LeftDistributiveOver add) : mul.DistributiveOver add := by
    constructor
    . exact hl
    .
        intro a b c
        rw [hc (add a b) c, hc a c, hc b c]
        exact hl c a b

end BinaryOperation

-- ## Addition

/-- The addition of `X`: the binary operation written `+`. -/
def addition (X : Type u) [Add X] : BinaryOperation X :=
    fun a b => a + b

/-- Any binary operation can be chosen as the addition. -/
example {X : Type u} (op : BinaryOperation X) : Add X := ⟨op⟩

/-- The class `IsAddAssoc` says that addition is associative. -/
theorem isAddAssoc_iff {X : Type u} [Add X] :
    IsAddAssoc X ↔ (addition X).Associative := by
    constructor
    .
        intro h
        exact h.add_assoc
    .
        intro h
        exact ⟨h⟩

/-- The class `IsAddComm` says that addition is commutative. -/
theorem isAddComm_iff {X : Type u} [Add X] :
    IsAddComm X ↔ (addition X).Commutative := by
    constructor
    .
        intro h
        exact h.add_comm
    .
        intro h
        exact ⟨h⟩

/-- The class `IsZeroAdd` says that `0` is a left identity of addition. -/
theorem isZeroAdd_iff {X : Type u} [Add X] [Zero X] :
    IsZeroAdd X ↔ (addition X).IsLeftIdentity 0 := by
    constructor
    .
        intro h
        exact h.zero_add
    .
        intro h
        exact ⟨h⟩

/-- The class `IsAddZero` says that `0` is a right identity of addition. -/
theorem isAddZero_iff {X : Type u} [Add X] [Zero X] :
    IsAddZero X ↔ (addition X).IsRightIdentity 0 := by
    constructor
    .
        intro h
        exact h.add_zero
    .
        intro h
        exact ⟨h⟩

/-- `0` is the identity of addition exactly when both zero laws hold. -/
theorem addition_isIdentity_zero_iff {X : Type u} [Add X] [Zero X] :
    (addition X).IsIdentity 0 ↔ IsZeroAdd X ∧ IsAddZero X := by
    constructor
    .
        intro h
        exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
    .
        intro h
        exact ⟨h.1.zero_add, h.2.add_zero⟩

/-- Any identity of addition is `0`. -/
theorem eq_zero_of_isIdentity {X : Type u} [Add X] [Zero X]
    [IsZeroAdd X] [IsAddZero X] (e : X) (he : (addition X).IsIdentity e) :
    e = 0 := by
    have h0 : (addition X).IsIdentity 0 :=
        addition_isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩
    exact BinaryOperation.identity_unique (addition X) e 0 he h0

-- ## Multiplication

/-- The multiplication of `X`: the binary operation written `*`. -/
def multiplication (X : Type u) [Mul X] : BinaryOperation X :=
    fun a b => a * b

/-- The class `IsMulAssoc` says that multiplication is associative. -/
theorem isMulAssoc_iff {X : Type u} [Mul X] :
    IsMulAssoc X ↔ (multiplication X).Associative := by
    constructor
    .
        intro h
        exact h.mul_assoc
    .
        intro h
        exact ⟨h⟩

/-- The class `IsMulComm` says that multiplication is commutative. -/
theorem isMulComm_iff {X : Type u} [Mul X] :
    IsMulComm X ↔ (multiplication X).Commutative := by
    constructor
    .
        intro h
        exact h.mul_comm
    .
        intro h
        exact ⟨h⟩

/-- The class `IsOneMul` says that `1` is a left identity of
multiplication. -/
theorem isOneMul_iff {X : Type u} [Mul X] [One X] :
    IsOneMul X ↔ (multiplication X).IsLeftIdentity 1 := by
    constructor
    .
        intro h
        exact h.one_mul
    .
        intro h
        exact ⟨h⟩

/-- The class `IsMulOne` says that `1` is a right identity of
multiplication. -/
theorem isMulOne_iff {X : Type u} [Mul X] [One X] :
    IsMulOne X ↔ (multiplication X).IsRightIdentity 1 := by
    constructor
    .
        intro h
        exact h.mul_one
    .
        intro h
        exact ⟨h⟩

/-- `1` is the identity of multiplication exactly when both one laws
hold. -/
theorem multiplication_isIdentity_one_iff {X : Type u} [Mul X] [One X] :
    (multiplication X).IsIdentity 1 ↔ IsOneMul X ∧ IsMulOne X := by
    constructor
    .
        intro h
        exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
    .
        intro h
        exact ⟨h.1.one_mul, h.2.mul_one⟩

/-- Any identity of multiplication is `1`. -/
theorem eq_one_of_isIdentity {X : Type u} [Mul X] [One X]
    [IsOneMul X] [IsMulOne X] (e : X)
    (he : (multiplication X).IsIdentity e) : e = 1 := by
    have h1 : (multiplication X).IsIdentity 1 :=
        multiplication_isIdentity_one_iff.mpr ⟨inferInstance, inferInstance⟩
    exact BinaryOperation.identity_unique (multiplication X) e 1 he h1

/-- The class `IsZeroMul` says that `0` is a left absorbing element of
multiplication. -/
theorem isZeroMul_iff {X : Type u} [Mul X] [Zero X] :
    IsZeroMul X ↔ (multiplication X).IsLeftAbsorbing 0 := by
    constructor
    .
        intro h
        exact h.zero_mul
    .
        intro h
        exact ⟨h⟩

/-- The class `IsMulZero` says that `0` is a right absorbing element of
multiplication. -/
theorem isMulZero_iff {X : Type u} [Mul X] [Zero X] :
    IsMulZero X ↔ (multiplication X).IsRightAbsorbing 0 := by
    constructor
    .
        intro h
        exact h.mul_zero
    .
        intro h
        exact ⟨h⟩

/-- Any absorbing element of multiplication is `0`. -/
theorem eq_zero_of_isAbsorbing {X : Type u} [Mul X] [Zero X]
    [IsZeroMul X] [IsMulZero X] (z : X)
    (hz : (multiplication X).IsAbsorbing z) : z = 0 := by
    have h0 : (multiplication X).IsAbsorbing 0 :=
        ⟨IsZeroMul.zero_mul, IsMulZero.mul_zero⟩
    exact BinaryOperation.absorbing_unique (multiplication X) z 0 hz h0

/-- If `0` and `1` are different, the identity of multiplication is not its
absorbing element. -/
theorem not_isAbsorbing_one {X : Type u} [Mul X] [Zero X] [One X]
    [IsZeroMul X] [IsMulZero X] [IsZeroNeOne X] :
    ¬ (multiplication X).IsAbsorbing 1 := by
    intro h
    have h1 : (1 : X) = 0 := eq_zero_of_isAbsorbing 1 h
    exact IsZeroNeOne.zero_ne_one h1.symm

-- ## Addition and multiplication together

/-- The class `IsMulAdd` says that multiplication distributes over addition
from the left. -/
theorem isMulAdd_iff {X : Type u} [Add X] [Mul X] :
    IsMulAdd X ↔
        (multiplication X).LeftDistributiveOver (addition X) := by
    constructor
    .
        intro h
        exact h.mul_add
    .
        intro h
        exact ⟨h⟩

/-- The class `IsAddMul` says that multiplication distributes over addition
from the right. -/
theorem isAddMul_iff {X : Type u} [Add X] [Mul X] :
    IsAddMul X ↔
        (multiplication X).RightDistributiveOver (addition X) := by
    constructor
    .
        intro h
        exact h.add_mul
    .
        intro h
        exact ⟨h⟩

-- ## Non-example for the identity

/-- "Take the second." Every element is a left identity of this operation
and it has no identity, so the left law alone does not pick out one
element. -/
def second : BinaryOperation Bool := fun _ b => b

/-- Every element is a left identity of `second`. -/
theorem second_isLeftIdentity (e : Bool) : second.IsLeftIdentity e := by
    intro a
    rfl

/-- `second` has no identity. -/
theorem second_not_hasIdentity : ¬ second.HasIdentity := by
    intro h
    obtain ⟨e, he⟩ := h
    have ht : second true e = true := he.2 true
    have hf : second false e = false := he.2 false
    have h1 : e = true := ht
    have h2 : e = false := hf
    rw [h1] at h2
    exact Bool.noConfusion h2

end AimSketch
