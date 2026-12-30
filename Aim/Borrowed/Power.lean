/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Common.AimTactic

/-!
# Borrowed: powers with an exponent in Lean's `Nat`

`x ^ n` for `x` in a type with a `1` and a multiplication, where the
exponent `n` is an element of Lean's own `Nat`: `1` multiplied by `x`,
`n` times. With it `x ^ 2` can be written for an element `x` of a field.

**What is borrowed.** Lean's `Nat`, as the type of the exponent. No
statement is left open: the power is defined by recursion and its three
theorems are proved. This is the device of `Aim/Algebra/Numerals.lean`,
where Lean's `Nat` carries the digits of a literal. In `x ^ 2` Lean reads
the `2` as an element of its own `Nat` without being told.

**What is built on it.** `pow_zero` and `pow_succ` are the two equations
that define the power; `pow_two` is `x ^ 2 = x * x`. Cite these three and
do not unfold `leanNatPow`.

**What repays it.** Exponentiation on the project's natural numbers
(`NaturalNumbers N`), then the power `x ^ n` with `n : N`, and one theorem
that the two powers agree through the cast `↑` of
`Aim/NumberSystems/NaturalNumbers/Theorems/LeanNatCast.lean`. Whether a
literal exponent then stays on Lean's `Nat`, as a numeral does, is not
decided.

**Not here.** `x ^ (m + n) = x ^ m * x ^ n`, `(x ^ m) ^ n = x ^ (m * n)`
and `(x * y) ^ n = x ^ n * y ^ n`. They are to be proved for the project's
natural numbers, not for Lean's.

Throughout, `X` is a type with a `1` and a multiplication, `x` is an
element of `X`, and `n` is an element of Lean's `Nat`.
-/

namespace Aim

universe u

/-- `leanNatPow x n` is `1` multiplied by `x`, `n` times:
`leanNatPow x 0 = 1`, `leanNatPow x 1 = 1 * x`, and so on. -/
def leanNatPow {X : Type u} [One X] [Mul X] (x : X) : Nat → X
  | 0 => 1
  | n + 1 => leanNatPow x n * x

/-- `x ^ n`, for `n` in Lean's `Nat`, is `leanNatPow x n`.

The priority is low so that a type with its own power, such as Lean's
`Nat`, keeps it. -/
instance (priority := low) {X : Type u} [One X] [Mul X] : NatPow X :=
  ⟨leanNatPow⟩

/-- `x ^ 0 = 1`. -/
theorem pow_zero {X : Type u} [One X] [Mul X] (x : X) : x ^ 0 = 1 := by
  rfl

/-- `x ^ (n + 1) = x ^ n * x`. -/
theorem pow_succ {X : Type u} [One X] [Mul X] (x : X) (n : Nat) :
    x ^ (n + 1) = x ^ n * x := by
  rfl

/-- `x ^ 2 = x * x`. This needs `1 * x = x` in `X`. -/
theorem pow_two {X : Type u} [One X] [Mul X] [IsOneMul X] (x : X) :
    x ^ 2 = x * x := by
  rw [pow_succ, pow_succ, pow_zero, IsOneMul.one_mul]

attribute [aim_product] pow_two

end Aim
