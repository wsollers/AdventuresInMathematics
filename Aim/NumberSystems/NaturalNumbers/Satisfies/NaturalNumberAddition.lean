/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Operations.Theorems.LawOfComposition
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition

/-!
# The addition of the natural numbers is an addition with the expected laws

This is the one file to open to see what the addition of the natural
numbers is and which general laws it has. `addition N` is the `+` of `N`
named as a binary operation
(`Aim/Algebra/Operations/Interface/BinaryOperation.lean`). It exists
for every system of natural numbers because the class
`NaturalNumberAddition N`, the addition layer of the contract, extends
`Add N`.

This file and that class have the same name and are different things. The
class, in `Interface/NaturalNumbers.lean`, holds `+` and the two equations
that define it. This file states the laws that follow.

Each statement here is a general law of a binary operation, said of
`addition N`. None is proved again. Each law is already an instance, and
the joining theorem of `Aim/Algebra/Theorems/BinaryOperation.lean` turns
the instance into the general law.

| Here | General law | Instance | Theorem behind the instance |
|---|---|---|---|
| `addition_associative` | `(addition N).Associative` | `IsAddAssoc N` | `NaturalNumbers.add_assoc` |
| `addition_commutative` | `(addition N).Commutative` | `IsAddComm N` | `NaturalNumbers.add_comm` |
| `addition_isLeftIdentity_zero` | `(addition N).IsLeftIdentity 0` | `IsZeroAdd N` | `NaturalNumbers.zero_add` |
| `addition_isRightIdentity_zero` | `(addition N).IsRightIdentity 0` | `IsAddZero N` | the contract's equation `a + 0 = a` |
| `addition_isIdentity_zero` | `(addition N).IsIdentity 0` | the two above | |
| `addition_hasIdentity` | `(addition N).HasIdentity` | the one above | |

The last two statements are the operation certificate: read as a relation
from pairs to elements, the addition is total and single-valued. They hold
of every binary operation and are restated here so that this file is
complete.

Not here: cancellation. The natural numbers have `IsAddLeftCancel N` and
`IsAddRightCancel N`, and `isCancellable_iff`
(`Aim/Algebra/Elements/Theorems/CancellableElement.lean`) says that together
they make every element cancellable for `addition N`. The twin of this file
for multiplication is `Satisfies/NaturalNumberMultiplication.lean`.

A construction states none of this. It gives one certificate that it
satisfies the contract, and every statement here is then true of it.

Each statement assumes `[NaturalNumberAddition N]` and not the whole
contract: none uses `*` or the order. It holds of every system of natural
numbers, because `NaturalNumbers N` extends that class.

Throughout, `N` is a system of natural numbers.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The general laws

/-- The addition of the natural numbers is associative. -/
theorem addition_associative {N : Type u} [NaturalNumberAddition N] :
    (addition N).Associative := by
    exact isAddAssoc_iff.mp inferInstance

/-- The addition of the natural numbers is commutative. -/
theorem addition_commutative {N : Type u} [NaturalNumberAddition N] :
    (addition N).Commutative := by
    exact isAddComm_iff.mp inferInstance

/-- `0` is a left identity of the addition of the natural numbers. -/
theorem addition_isLeftIdentity_zero {N : Type u} [NaturalNumberAddition N] :
    (addition N).IsLeftIdentity 0 := by
    exact isZeroAdd_iff.mp inferInstance

/-- `0` is a right identity of the addition of the natural numbers. -/
theorem addition_isRightIdentity_zero {N : Type u} [NaturalNumberAddition N] :
    (addition N).IsRightIdentity 0 := by
    exact isAddZero_iff.mp inferInstance

/-- `0` is the identity of the addition of the natural numbers. -/
theorem addition_isIdentity_zero {N : Type u} [NaturalNumberAddition N] :
    (addition N).IsIdentity 0 := by
    exact ⟨addition_isLeftIdentity_zero, addition_isRightIdentity_zero⟩

/-- The addition of the natural numbers has an identity. -/
theorem addition_hasIdentity {N : Type u} [NaturalNumberAddition N] :
    (addition N).HasIdentity := by
    exact ⟨0, addition_isIdentity_zero⟩

-- ## The operation certificate

/-- Every pair of natural numbers has a sum. -/
theorem addition_toRelation_total {N : Type u}
    [SetModel ((N × N) × N)] [NaturalNumberAddition N] :
    (addition N).toRelation.Total := by
    exact (addition N).toRelation_total

/-- A pair of natural numbers has only one sum. -/
theorem addition_toRelation_singleValued {N : Type u}
    [SetModel ((N × N) × N)] [NaturalNumberAddition N] :
    (addition N).toRelation.SingleValued := by
    exact (addition N).toRelation_singleValued

end NaturalNumbers
end Aim
