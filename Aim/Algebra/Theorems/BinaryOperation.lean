/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation

/-!
# Theorems about a binary operation

Two kinds of theorem, both about the general laws of
`Aim/Algebra/Laws/Operation.lean`. Every proof in this file is written.

**Theorems proved once.** They follow from the laws alone, so they hold for
`+`, for `*` and for every other operation.

* `IsLeftIdentity.eq_of_isRightIdentity`, `IsIdentity.unique`: an operation
  has at most one identity. This is why one may say "the" identity.
* `IsLeftIdentity.isIdentity_of_commutative`: for a commutative operation
  one side is enough.
* `IsLeftAbsorbing.eq_of_isRightAbsorbing`, `IsAbsorbing.unique`: the same
  for an absorbing element.
* `LeftDistributiveOver.distributiveOver_of_commutative`: for a commutative
  `mul`, distributing from the left gives distributing from the right.

**Each class says a general law.** For every class of the laws file that
has a general law written, a theorem ending in `_iff` states that the class
and the general law of `addition X` or `multiplication X` are the same
statement.

| Class | General law |
|---|---|
| `IsAddAssoc X` | `(addition X).Associative` |
| `IsAddComm X` | `(addition X).Commutative` |
| `IsZeroAdd X` | `(addition X).IsLeftIdentity 0` |
| `IsAddZero X` | `(addition X).IsRightIdentity 0` |
| `IsAddIdentity X` | `(addition X).IsIdentity 0` |
| `IsMulAssoc X` | `(multiplication X).Associative` |
| `IsMulComm X` | `(multiplication X).Commutative` |
| `IsOneMul X` | `(multiplication X).IsLeftIdentity 1` |
| `IsMulOne X` | `(multiplication X).IsRightIdentity 1` |
| `IsMulIdentity X` | `(multiplication X).IsIdentity 1` |
| `IsZeroMul X` | `(multiplication X).IsLeftAbsorbing 0` |
| `IsMulZero X` | `(multiplication X).IsRightAbsorbing 0` |
| `IsMulAbsorbing X` | `(multiplication X).IsAbsorbing 0` |
| `IsMulAdd X` | `(multiplication X).LeftDistributiveOver (addition X)` |
| `IsAddMul X` | `(multiplication X).RightDistributiveOver (addition X)` |
| `IsDistrib X` | `(multiplication X).DistributiveOver (addition X)` |

Each of these proofs has the same two steps. From the class to the general
law, the field of the class is the general law once `addition` is unfolded,
and `exact` unfolds it. From the general law to the class, `⟨h⟩` builds the
class from its one field.

From these: `0` is the only identity of addition (`eq_zero_of_isIdentity`),
`1` is the only identity of multiplication (`eq_one_of_isIdentity`), `0` is
the only absorbing element of multiplication (`eq_zero_of_isAbsorbing`),
and where `0 ≠ 1` the identity of multiplication is not its absorbing
element (`not_isAbsorbing_one`).

These theorems are for the notes and for the certificates of the number
systems. A proof that rewrites cites the class law (`add_zero`), not the
general law: `rw` does not find `addition X a 0` in a goal written `a + 0`.
To use a general law in such a goal, restate it first:
`have h0 : a + 0 = a := h a`.

Throughout, `X` is a type, `op`, `mul` and `add` are binary operations on
`X`, `a`, `b` and `c` are elements of `X`, `e` and `f` are identities and
`z` and `w` are absorbing elements.
-/

namespace Aim

universe u

namespace BinaryOperation

-- ## The identity

/-- A left identity and a right identity of one operation are equal.

`op e f` is `f` because `e` is a left identity, and it is `e` because `f`
is a right identity. -/
theorem IsLeftIdentity.eq_of_isRightIdentity {X : Type u}
    {op : BinaryOperation X} {e f : X}
    (he : op.IsLeftIdentity e) (hf : op.IsRightIdentity f) : e = f := by
  have hleft : op e f = f := he f
  have hright : op e f = e := hf e
  rw [hright] at hleft
  exact hleft

/-- An operation has at most one identity. -/
theorem IsIdentity.unique {X : Type u} {op : BinaryOperation X} {e f : X}
    (he : op.IsIdentity e) (hf : op.IsIdentity f) : e = f := by
  exact IsLeftIdentity.eq_of_isRightIdentity he.1 hf.2

/-- For a commutative operation a left identity is an identity. -/
theorem IsLeftIdentity.isIdentity_of_commutative {X : Type u}
    {op : BinaryOperation X} {e : X}
    (he : op.IsLeftIdentity e) (hc : op.Commutative) : op.IsIdentity e := by
  constructor
  . exact he
  . intro a
    rw [hc a e]
    exact he a

-- ## The absorbing element

/-- A left absorbing element and a right absorbing element of one operation
are equal.

`op z w` is `z` because `z` is left absorbing, and it is `w` because `w` is
right absorbing. -/
theorem IsLeftAbsorbing.eq_of_isRightAbsorbing {X : Type u}
    {op : BinaryOperation X} {z w : X}
    (hz : op.IsLeftAbsorbing z) (hw : op.IsRightAbsorbing w) : z = w := by
  have hleft : op z w = z := hz w
  have hright : op z w = w := hw z
  rw [hleft] at hright
  exact hright

/-- An operation has at most one absorbing element. -/
theorem IsAbsorbing.unique {X : Type u} {op : BinaryOperation X} {z w : X}
    (hz : op.IsAbsorbing z) (hw : op.IsAbsorbing w) : z = w := by
  exact IsLeftAbsorbing.eq_of_isRightAbsorbing hz.1 hw.2

-- ## Distributivity

/-- For a commutative `mul`, distributing over `add` from the left gives
distributing from the right as well. -/
theorem LeftDistributiveOver.distributiveOver_of_commutative {X : Type u}
    {mul add : BinaryOperation X}
    (hl : mul.LeftDistributiveOver add) (hc : mul.Commutative) :
    mul.DistributiveOver add := by
  constructor
  . exact hl
  . intro a b c
    rw [hc (add a b) c, hc a c, hc b c]
    exact hl c a b

end BinaryOperation

-- ## Addition

/-- The class `IsAddAssoc` says that addition is associative. -/
theorem isAddAssoc_iff {X : Type u} [Add X] :
    IsAddAssoc X ↔ (addition X).Associative := by
  constructor
  . intro h
    exact h.add_assoc
  . intro h
    exact ⟨h⟩

/-- The class `IsAddComm` says that addition is commutative. -/
theorem isAddComm_iff {X : Type u} [Add X] :
    IsAddComm X ↔ (addition X).Commutative := by
  constructor
  . intro h
    exact h.add_comm
  . intro h
    exact ⟨h⟩

/-- The class `IsZeroAdd` says that `0` is a left identity of addition. -/
theorem isZeroAdd_iff {X : Type u} [Zero X] [Add X] :
    IsZeroAdd X ↔ (addition X).IsLeftIdentity 0 := by
  constructor
  . intro h
    exact h.zero_add
  . intro h
    exact ⟨h⟩

/-- The class `IsAddZero` says that `0` is a right identity of addition. -/
theorem isAddZero_iff {X : Type u} [Zero X] [Add X] :
    IsAddZero X ↔ (addition X).IsRightIdentity 0 := by
  constructor
  . intro h
    exact h.add_zero
  . intro h
    exact ⟨h⟩

/-- `0` is the identity of addition exactly when both zero laws hold. -/
theorem isIdentity_zero_iff {X : Type u} [Zero X] [Add X] :
    (addition X).IsIdentity 0 ↔ IsZeroAdd X ∧ IsAddZero X := by
  constructor
  . intro h
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  . intro h
    exact ⟨h.1.zero_add, h.2.add_zero⟩

/-- The class `IsAddIdentity` says that `0` is an identity of addition. It
is the law `IsIdentity` of any operation, said of `+`. -/
theorem isAddIdentity_iff {X : Type u} [Zero X] [Add X] :
    IsAddIdentity X ↔ (addition X).IsIdentity 0 := by
  constructor
  . intro h
    exact ⟨h.zero_add, h.add_zero⟩
  . intro h
    exact { zero_add := h.1, add_zero := h.2 }

/-- The additive identity is unique: any identity of addition is `0`. -/
theorem eq_zero_of_isIdentity {X : Type u} [Zero X] [Add X]
    [IsZeroAdd X] [IsAddZero X] {e : X}
    (he : (addition X).IsIdentity e) : e = 0 := by
  have hzero : (addition X).IsIdentity 0 :=
    isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  exact he.unique hzero

-- ## Multiplication

/-- The class `IsMulAssoc` says that multiplication is associative. -/
theorem isMulAssoc_iff {X : Type u} [Mul X] :
    IsMulAssoc X ↔ (multiplication X).Associative := by
  constructor
  . intro h
    exact h.mul_assoc
  . intro h
    exact ⟨h⟩

/-- The class `IsMulComm` says that multiplication is commutative. -/
theorem isMulComm_iff {X : Type u} [Mul X] :
    IsMulComm X ↔ (multiplication X).Commutative := by
  constructor
  . intro h
    exact h.mul_comm
  . intro h
    exact ⟨h⟩

/-- The class `IsOneMul` says that `1` is a left identity of
multiplication. -/
theorem isOneMul_iff {X : Type u} [One X] [Mul X] :
    IsOneMul X ↔ (multiplication X).IsLeftIdentity 1 := by
  constructor
  . intro h
    exact h.one_mul
  . intro h
    exact ⟨h⟩

/-- The class `IsMulOne` says that `1` is a right identity of
multiplication. -/
theorem isMulOne_iff {X : Type u} [One X] [Mul X] :
    IsMulOne X ↔ (multiplication X).IsRightIdentity 1 := by
  constructor
  . intro h
    exact h.mul_one
  . intro h
    exact ⟨h⟩

/-- `1` is the identity of multiplication exactly when both one laws
hold. -/
theorem isIdentity_one_iff {X : Type u} [One X] [Mul X] :
    (multiplication X).IsIdentity 1 ↔ IsOneMul X ∧ IsMulOne X := by
  constructor
  . intro h
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  . intro h
    exact ⟨h.1.one_mul, h.2.mul_one⟩

/-- The class `IsMulIdentity` says that `1` is an identity of
multiplication. It is the law `IsIdentity` of any operation, said of `*`:
the same law as `IsAddIdentity`, of another operation. -/
theorem isMulIdentity_iff {X : Type u} [One X] [Mul X] :
    IsMulIdentity X ↔ (multiplication X).IsIdentity 1 := by
  constructor
  . intro h
    exact ⟨h.one_mul, h.mul_one⟩
  . intro h
    exact { one_mul := h.1, mul_one := h.2 }

/-- The multiplicative identity is unique: any identity of multiplication
is `1`. -/
theorem eq_one_of_isIdentity {X : Type u} [One X] [Mul X]
    [IsOneMul X] [IsMulOne X] {e : X}
    (he : (multiplication X).IsIdentity e) : e = 1 := by
  have hone : (multiplication X).IsIdentity 1 :=
    isIdentity_one_iff.mpr ⟨inferInstance, inferInstance⟩
  exact he.unique hone

/-- The class `IsZeroMul` says that `0` is a left absorbing element of
multiplication. -/
theorem isZeroMul_iff {X : Type u} [Zero X] [Mul X] :
    IsZeroMul X ↔ (multiplication X).IsLeftAbsorbing 0 := by
  constructor
  . intro h
    exact h.zero_mul
  . intro h
    exact ⟨h⟩

/-- The class `IsMulZero` says that `0` is a right absorbing element of
multiplication. -/
theorem isMulZero_iff {X : Type u} [Zero X] [Mul X] :
    IsMulZero X ↔ (multiplication X).IsRightAbsorbing 0 := by
  constructor
  . intro h
    exact h.mul_zero
  . intro h
    exact ⟨h⟩

/-- `0` is the absorbing element of multiplication exactly when both zero
laws of multiplication hold. -/
theorem isAbsorbing_zero_iff {X : Type u} [Zero X] [Mul X] :
    (multiplication X).IsAbsorbing 0 ↔ IsZeroMul X ∧ IsMulZero X := by
  constructor
  . intro h
    exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
  . intro h
    exact ⟨h.1.zero_mul, h.2.mul_zero⟩

/-- The class `IsMulAbsorbing` says that `0` is an absorbing element of
multiplication. -/
theorem isMulAbsorbing_iff {X : Type u} [Zero X] [Mul X] :
    IsMulAbsorbing X ↔ (multiplication X).IsAbsorbing 0 := by
  constructor
  . intro h
    exact ⟨h.zero_mul, h.mul_zero⟩
  . intro h
    exact { zero_mul := h.1, mul_zero := h.2 }

/-- The absorbing element of multiplication is unique: any absorbing
element of multiplication is `0`. -/
theorem eq_zero_of_isAbsorbing {X : Type u} [Zero X] [Mul X]
    [IsZeroMul X] [IsMulZero X] {z : X}
    (hz : (multiplication X).IsAbsorbing z) : z = 0 := by
  have hzero : (multiplication X).IsAbsorbing 0 :=
    isAbsorbing_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  exact hz.unique hzero

/-- Where `0` and `1` are different, the identity of multiplication is not
its absorbing element. -/
theorem not_isAbsorbing_one {X : Type u} [Zero X] [One X] [Mul X]
    [IsZeroMul X] [IsMulZero X] [IsZeroNeOne X] :
    ¬ (multiplication X).IsAbsorbing 1 := by
  intro h
  have heq : (1 : X) = 0 := eq_zero_of_isAbsorbing h
  exact IsZeroNeOne.zero_ne_one heq.symm

-- ## Addition and multiplication together

/-- The class `IsMulAdd` says that multiplication distributes over addition
from the left. -/
theorem isMulAdd_iff {X : Type u} [Add X] [Mul X] :
    IsMulAdd X ↔
      (multiplication X).LeftDistributiveOver (addition X) := by
  constructor
  . intro h
    exact h.mul_add
  . intro h
    exact ⟨h⟩

/-- The class `IsAddMul` says that multiplication distributes over addition
from the right. -/
theorem isAddMul_iff {X : Type u} [Add X] [Mul X] :
    IsAddMul X ↔
      (multiplication X).RightDistributiveOver (addition X) := by
  constructor
  . intro h
    exact h.add_mul
  . intro h
    exact ⟨h⟩

/-- The class `IsDistrib` says that multiplication distributes over
addition, from the left and from the right. -/
theorem isDistrib_iff {X : Type u} [Add X] [Mul X] :
    IsDistrib X ↔
      (multiplication X).DistributiveOver (addition X) := by
  constructor
  . intro h
    exact ⟨h.mul_add, h.add_mul⟩
  . intro h
    exact { mul_add := h.1, add_mul := h.2 }

end Aim
