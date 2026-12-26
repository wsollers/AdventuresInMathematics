/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.LawOfComposition

/-!
# Stable subsets and induced laws

Bourbaki, *Algebra I*, I, §1, no. 4, Definition 6, p. 6: a subset `A` is
stable under a law when the composition of two elements of `A` belongs to
`A`. The law then restricts to a law on `A`, called the law induced on `A`.

"Stable" is what other books call closed under the operation. The induced
law keeps no value outside `A`. The law on a quotient is a different
construction, in `QuotientLaw.lean`.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `A` is stable under the law: the composition of two elements of `A`
belongs to `A`. -/
def IsStable {X : Type u} [SetModel X] (op : BinaryOperation X) (A : Set X) : Prop :=
    ∀ a b : X, a ∈ A → b ∈ A → op a b ∈ A

/-- The law induced on a stable subset `A`. -/
def inducedLaw {X : Type u} [SetModel X] (op : BinaryOperation X) (A : Set X)
    (A_stable : op.IsStable A) : LawOfComposition {x : X // x ∈ A} :=
    fun a b => ⟨op a.val b.val, A_stable a.val b.val a.property b.property⟩

end BinaryOperation

end Aim
