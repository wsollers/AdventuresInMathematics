/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Elements.Interface.CancellableElement
import Aim.Algebra.Operations.Theorems.LawOfComposition
import Aim.NumberSystems.NaturalNumbers.Theorems.Multiplication

/-!
# The multiplication of the natural numbers and its general laws

The twin of `Satisfies/NaturalNumberAddition.lean`. This is the one file to
open to see what the multiplication of the natural numbers is and which
general laws it has. `multiplication N` is the `*` of `N` named as a binary
operation (`Aim/Algebra/Arithmetic/Multiplication/Multiplication.lean`).

This file and the class `NaturalNumberMultiplication` have the same name and
are different things. The class, in `Interface/NaturalNumbers.lean`, holds
`*` and the two equations that define it. This file states the laws that
follow.

Statements are exercises for the learner. Most restate, for
`multiplication N`, a law that `Theorems/Multiplication.lean` has for `*`.

| Here | General law | The same law for `*` |
|---|---|---|
| `multiplication_associative` | `(multiplication N).Associative` | `NaturalNumbers.mul_assoc` |
| `multiplication_commutative` | `(multiplication N).Commutative` | `NaturalNumbers.mul_comm` |
| `multiplication_isLeftIdentity_one` | `(multiplication N).IsLeftIdentity 1` | `NaturalNumbers.one_mul` |
| `multiplication_isRightIdentity_one` | `(multiplication N).IsRightIdentity 1` | `NaturalNumbers.mul_one` |
| `multiplication_isIdentity_one` | `(multiplication N).IsIdentity 1` | the two above |
| `multiplication_hasIdentity` | `(multiplication N).HasIdentity` | the one above |
| `multiplication_isAbsorbing_zero` | `(multiplication N).IsAbsorbing 0` | `NaturalNumbers.zero_mul` and the contract's `a * 0 = 0` |
| `multiplication_isCancellable_iff` | `(multiplication N).IsCancellable a ↔ a ≠ 0` | `NaturalNumbers.mul_left_cancel₀`, `NaturalNumbers.mul_right_cancel₀` |

Two things differ from addition. Multiplication has an absorbing element,
`0`. And that element is the only one that cannot be cancelled, while under
addition every element can be.

The distributive laws are about two operations and are not here. They are
`NaturalNumbers.mul_add` and `NaturalNumbers.add_mul`.

Throughout, `N` is a system of natural numbers.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The general laws

/-- The multiplication of the natural numbers is associative. -/
theorem multiplication_associative {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).Associative := by
    sorry

/-- The multiplication of the natural numbers is commutative. -/
theorem multiplication_commutative {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).Commutative := by
    sorry

/-- `1` is a left identity of the multiplication of the natural numbers. -/
theorem multiplication_isLeftIdentity_one {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).IsLeftIdentity 1 := by
    sorry

/-- `1` is a right identity of the multiplication of the natural numbers. -/
theorem multiplication_isRightIdentity_one {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).IsRightIdentity 1 := by
    sorry

/-- `1` is the identity of the multiplication of the natural numbers. -/
theorem multiplication_isIdentity_one {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).IsIdentity 1 := by
    sorry

/-- The multiplication of the natural numbers has an identity. -/
theorem multiplication_hasIdentity {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).HasIdentity := by
    sorry

/-- `0` is the absorbing element of the multiplication of the natural
numbers. -/
theorem multiplication_isAbsorbing_zero {N : Type u} [NaturalNumberMultiplication N] :
    (multiplication N).IsAbsorbing 0 := by
    sorry

/-- A natural number is cancellable under multiplication exactly when it is
not `0`. -/
theorem multiplication_isCancellable_iff {N : Type u} [NaturalNumberMultiplication N] {a : N} :
    (multiplication N).IsCancellable a ↔ a ≠ 0 := by
    sorry

-- ## The operation certificate

/-- Every pair of natural numbers has a product. -/
theorem multiplication_toRelation_total {N : Type u}
    [SetModel ((N × N) × N)] [NaturalNumberMultiplication N] :
    (multiplication N).toRelation.Total := by
    sorry

/-- A pair of natural numbers has only one product. -/
theorem multiplication_toRelation_singleValued {N : Type u}
    [SetModel ((N × N) × N)] [NaturalNumberMultiplication N] :
    (multiplication N).toRelation.SingleValued := by
    sorry

end NaturalNumbers
end Aim
