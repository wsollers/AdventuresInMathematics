/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Multiplication.Multiplication
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Structures.Magma
import Aim.Algebra.Elements.Theorems.IdentityElement
import Aim.Algebra.Elements.Theorems.AbsorbingElement

/-!
# Properties of multiplication

`multiplication X` is the binary operation supplied by `Mul X`: it sends `a`
and `b` to `a * b`. Each theorem ending in `_iff` states that a class of
`Aim/Algebra/Laws/Operation.lean` and a general law of `multiplication X`
are the same statement.

| Class | General law |
|---|---|
| `IsMulAssoc X` | `(multiplication X).Associative` |
| `IsMulComm X` | `(multiplication X).Commutative` |
| `IsOneMul X` | `(multiplication X).IsLeftIdentity 1` |
| `IsMulOne X` | `(multiplication X).IsRightIdentity 1` |
| `IsMulIdentity X` | `(multiplication X).IsIdentity 1` |
| `IsZeroMul X` | `(multiplication X).IsLeftAbsorbing 0` |
| `IsMulZero X` | `(multiplication X).IsRightAbsorbing 0` |
| `IsMulAbsorbing X` | `(multiplication X).IsAbsorbing 0` |

Each of these proofs has the same two steps. From the class to the general
law, the field of the class is the general law once `multiplication` is
unfolded, and `exact` unfolds it. From the general law to the class, `⟨h⟩`
builds the class from its one field.

From these: `1` is the only identity of multiplication
(`eq_one_of_isIdentity`), `0` is the only absorbing element of
multiplication (`eq_zero_of_isAbsorbing`), and where `0 ≠ 1` the identity of
multiplication is not its absorbing element (`not_isAbsorbing_one`).

A proof that rewrites cites the class law (`mul_one`), not the general law:
`rw` does not find `multiplication X a 1` in a goal written `a * 1`. To use
a general law in such a goal, restate it first:
`have h1 : a * 1 = a := h a`.

Each statement asks for the structure it works over, and no more.

| Statements | Structure | Binder |
|---|---|---|
| the theorems ending in `_iff` | a magma, with `1` or `0` where the law names it | `[Mul X]`, `[One X] [Mul X]`, `[Zero X] [Mul X]` |
| `eq_one_of_isIdentity` | a unital magma | `[UnitalMagma X]` |
| `eq_zero_of_isAbsorbing` | a magma with zero | `[MagmaWithZero X]` |
| `not_isAbsorbing_one` | a magma with zero, an element `1`, and `0 ≠ 1` | `[MagmaWithZero X] [One X] [IsZeroNeOne X]` |

A theorem ending in `_iff` is a statement about one law class, so it
assumes only the operation. The unital magma is in
`Aim/Algebra/Structures/Magma.lean`, and so is the magma with zero, which
Mathlib calls `MulZeroClass`. `not_isAbsorbing_one` does not use that `1` is
an identity, so it asks for the element `1` and the law `0 ≠ 1` beside the
magma with zero, and for no monoid.

Every proof in this file is written.
-/

namespace Aim

universe u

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
theorem isOneMul_iff {X : Type u} [One X] [Mul X] :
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
theorem isMulOne_iff {X : Type u} [One X] [Mul X] :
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
theorem isIdentity_one_iff {X : Type u} [One X] [Mul X] :
    (multiplication X).IsIdentity 1 ↔ IsOneMul X ∧ IsMulOne X := by
    constructor
    .
        intro h
        exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
    .
        intro h
        exact ⟨h.1.one_mul, h.2.mul_one⟩

/-- The class `IsMulIdentity` says that `1` is an identity of
multiplication. It is the law `IsIdentity` of any operation, said of `*`:
the same law as `IsAddIdentity`, of another operation. -/
theorem isMulIdentity_iff {X : Type u} [One X] [Mul X] :
    IsMulIdentity X ↔ (multiplication X).IsIdentity 1 := by
    constructor
    .
        intro h
        exact ⟨h.one_mul, h.mul_one⟩
    .
        intro h
        exact { one_mul := h.1, mul_one := h.2 }

/-- The multiplicative identity is unique: any identity of multiplication
is `1`. -/
theorem eq_one_of_isIdentity {X : Type u} [UnitalMagma X] {e : X}
    (he : (multiplication X).IsIdentity e) : e = 1 := by
    have hone : (multiplication X).IsIdentity 1 :=
        isIdentity_one_iff.mpr ⟨inferInstance, inferInstance⟩
    exact he.unique hone

/-- The class `IsZeroMul` says that `0` is a left absorbing element of
multiplication. -/
theorem isZeroMul_iff {X : Type u} [Zero X] [Mul X] :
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
theorem isMulZero_iff {X : Type u} [Zero X] [Mul X] :
    IsMulZero X ↔ (multiplication X).IsRightAbsorbing 0 := by
    constructor
    .
        intro h
        exact h.mul_zero
    .
        intro h
        exact ⟨h⟩

/-- `0` is the absorbing element of multiplication exactly when both zero
laws of multiplication hold. -/
theorem isAbsorbing_zero_iff {X : Type u} [Zero X] [Mul X] :
    (multiplication X).IsAbsorbing 0 ↔ IsZeroMul X ∧ IsMulZero X := by
    constructor
    .
        intro h
        exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
    .
        intro h
        exact ⟨h.1.zero_mul, h.2.mul_zero⟩

/-- The class `IsMulAbsorbing` says that `0` is an absorbing element of
multiplication. -/
theorem isMulAbsorbing_iff {X : Type u} [Zero X] [Mul X] :
    IsMulAbsorbing X ↔ (multiplication X).IsAbsorbing 0 := by
    constructor
    .
        intro h
        exact ⟨h.zero_mul, h.mul_zero⟩
    .
        intro h
        exact { zero_mul := h.1, mul_zero := h.2 }

/-- The absorbing element of multiplication is unique: any absorbing
element of multiplication is `0`. -/
theorem eq_zero_of_isAbsorbing {X : Type u} [MagmaWithZero X] {z : X}
    (hz : (multiplication X).IsAbsorbing z) : z = 0 := by
    have hzero : (multiplication X).IsAbsorbing 0 :=
        isAbsorbing_zero_iff.mpr ⟨inferInstance, inferInstance⟩
    exact hz.unique hzero

/-- Where `0` and `1` are different, the identity of multiplication is not
its absorbing element. -/
theorem not_isAbsorbing_one {X : Type u} [MagmaWithZero X] [One X]
    [IsZeroNeOne X] :
    ¬ (multiplication X).IsAbsorbing 1 := by
    intro h
    have heq : (1 : X) = 0 := eq_zero_of_isAbsorbing h
    exact IsZeroNeOne.zero_ne_one heq.symm

end Aim
