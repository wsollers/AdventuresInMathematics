/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.InducedLaw
import Aim.Algebra.Operations.Interface.Properties
import Aim.SetTheory.Collection

/-!
# Theorems about stable subsets and induced laws

Bourbaki, *Algebra I*, I, §1, no. 4, p. 6.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `A` is stable exactly when the composition of `A` with itself lies in
`A`. -/
theorem isStable_iff_onSubsets_subset {X : Type u} [SetModel X] {op : BinaryOperation X}
    {A : Set X} : op.IsStable A ↔ op.onSubsets A A ⊆ A := by
    sorry

/-- The intersection of a collection of stable subsets is stable. -/
theorem isStable_sInter {X : Type u} [SetModel X] [SetModel (Set X)] {op : BinaryOperation X}
    {C : Collection X} (members_stable : ∀ A, A ∈ C → op.IsStable A) :
    op.IsStable (⋂₀ C) := by
    sorry

/-- The mapping of the induced law is the mapping of the law restricted to
pairs from `A`: the two have the same graph. -/
theorem graph_inducedLaw {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel ((X × X) × X)]
    (op : BinaryOperation X) (A : Set X) (A_stable : op.IsStable A) :
    (op.inducedLaw A A_stable).toMappingOn.graph = op.toMapping.graph.restrict (A ×ˢ A) := by
    sorry

/-- An associative law induces an associative law. -/
theorem Associative.inducedLaw {X : Type u} [SetModel X] {op : BinaryOperation X}
    (op_associative : op.Associative) (A : Set X) (A_stable : op.IsStable A) :
    (op.inducedLaw A A_stable).Associative := by
    sorry

/-- A commutative law induces a commutative law. -/
theorem Commutative.inducedLaw {X : Type u} [SetModel X] {op : BinaryOperation X}
    (op_commutative : op.Commutative) (A : Set X) (A_stable : op.IsStable A) :
    (op.inducedLaw A A_stable).Commutative := by
    sorry

end BinaryOperation

end Aim
