/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Common.Common
import Aim.Algebra.Arithmetic.Multiplication.Properties
import Aim.Algebra.Structures.Monoid

/-!
# Identity and distributivity for abstract multiplication

Each statement asks for the structure it works over, and no more.

| Kind | Statements | It asks for |
|---|---|---|
| a law | `mul_assoc`, `mul_comm`, `one_mul`, `mul_one`, `mul_add`, `add_mul` | its own class |
| a derivation: one law proved from others, followed by the instance | `mul_one_of_mul_comm`, `add_mul_of_mul_comm` | exactly the laws its proof uses |
| a derived lemma | `one_unique`, `one_unique_left` | a unital magma, `[UnitalMagma R]` |

The short name of a law asks for the law's class and nothing else, so it
holds in every structure that has the law, however the structure came to
have it. The names are Mathlib's.

A derivation is named for what it is derived from. Its instance cites it, so
no instance is defined through a name that needs the instance.

The lemmas of `x⁻¹` and `a / b` are in `Aim/Algebra/Arithmetic/Division/`.
-/

namespace Aim

universe u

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
proposition one_unique {R : Type u} [UnitalMagma R]
  (e : R) : (∀ x, x * e = x) → e = 1 := by
  intro h
  have hx1 := h 1
  rw [IsOneMul.one_mul] at hx1
  exact hx1

-- | `proposition` | `one_unique_left` | `(∀ x, e * x = x) → e = 1` | `one_unique` | Z b.1° |
proposition one_unique_left {R : Type u} [UnitalMagma R]
  (e : R) : (∀ x, e * x = x) → e = 1 := by
  intro h
  have hx1 := h 1
  rw [mul_one] at hx1
  exact hx1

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
