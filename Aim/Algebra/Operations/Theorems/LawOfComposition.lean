/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.LawOfComposition
import Aim.Relations.Functions.Theorems.Graph

/-!
# Laws of composition and Bourbaki's mapping

A law stored as a function of two arguments and a mapping on pairs carry the
same information. The theorems here say so, for a whole type and for a
specified set (*Algebra I*, I, §1, no. 1, Definition 1, p. 1).

`toRelation_total` and `toRelation_singleValued` are what a textbook checks
before it calls a rule an operation: each pair has an answer, and only one.
For an operation given as a Lean function they hold with nothing to check,
and their proofs are written. The check has content again where an operation
is defined on representatives, as in `QuotientLaw.lean`.
-/

namespace Aim

universe u

namespace BinaryOperation

-- ## The graph of a law

/-- Every binary operation is total: each pair has an answer. -/
theorem toRelation_total {X : Type u} [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.toRelation.Total := by
    exact graph_total (fun p : X × X => op p.1 p.2)

/-- Every binary operation is single-valued: each pair has one answer. -/
theorem toRelation_singleValued {X : Type u} [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.toRelation.SingleValued := by
    exact graph_singleValued (fun p : X × X => op p.1 p.2)

/-- The pair `(a, b)` is related to `c` exactly when `c` is the composition
of `a` and `b`. -/
theorem mem_toRelation_iff {X : Type u} [SetModel ((X × X) × X)] {op : BinaryOperation X}
    {a b c : X} : ((a, b), c) ∈ op.toRelation ↔ c = op a b := by
    sorry

/-- The mapping of a law has the graph of the law. -/
theorem graph_toMapping {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel ((X × X) × X)]
    (op : BinaryOperation X) : op.toMapping.graph = op.toRelation := by
    sorry

-- ## Between laws and mappings

/-- The law read from the mapping of `op` is `op`. -/
theorem ofMapping_toMapping {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    LawOfComposition.ofMapping op.toMapping = op := by
    sorry

/-- The mapping of the law read from `f` is `f`. -/
theorem toMapping_ofMapping {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (f : Mapping (Set.univ : Set (X × X)) (Set.univ : Set X)) :
    (LawOfComposition.ofMapping f).toMapping = f := by
    sorry

/-- On a specified set, the law read from the mapping of `op` is `op`. -/
theorem ofMappingOn_toMappingOn {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] {A : Set X} (op : BinaryOperation {x : X // x ∈ A}) :
    LawOfComposition.ofMappingOn op.toMappingOn = op := by
    sorry

/-- On a specified set, the mapping of the law read from `f` is `f`. -/
theorem toMappingOn_ofMappingOn {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] {A : Set X} (f : Mapping (A ×ˢ A) A) :
    (LawOfComposition.ofMappingOn f).toMappingOn = f := by
    sorry

-- ## The law between subsets

/-- An element belongs to the composition of `A` and `B` exactly when it is
the composition of an element of `A` and an element of `B`. -/
theorem mem_onSubsets_iff {X : Type u} [SetModel X] {op : BinaryOperation X} {A B : Set X}
    {x : X} : x ∈ op.onSubsets A B ↔ ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ op a b = x := by
    sorry

/-- The composition of `A` and `B` is the image of `A ×ˢ B` under the
mapping of the law. -/
theorem onSubsets_eq_image {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (op : BinaryOperation X) (A B : Set X) :
    op.onSubsets A B = op.toMapping.image (A ×ˢ B) := by
    sorry

end BinaryOperation

end Aim
