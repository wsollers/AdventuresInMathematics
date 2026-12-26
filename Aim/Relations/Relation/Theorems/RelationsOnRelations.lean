import Aim.Relations.Relation.Interface.RelationsOnRelations
import Aim.Relations.Relation.Theorems.Properties
import Aim.SetTheory.Theorems.Powerset

/-! # Inclusion and equivalences on collections of relations -/

namespace Aim
namespace Relation

universe u v

section Collections

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    [SetModel (X × Y)] [SetModel (Relation X Y)]

theorem mem_between_iff {R : Relation X Y} {A : Set X} {B : Set Y} :
    R ∈ between A B ↔ R ⊆ A ×ˢ B := by
    sorry

theorem between_univ_univ :
    between (Set.univ : Set X) (Set.univ : Set Y) = Set.univ := by
    sorry

end Collections

section Comparisons

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]
    [SetModel (Relation X Y × Relation X Y)] {R S : Relation X Y}

theorem mem_inclusion_iff : (R, S) ∈ inclusion X Y ↔ R ⊆ S := by
    sorry

theorem mem_sameDomain_iff [SetModel X] :
    (R, S) ∈ sameDomain X Y ↔ R.domain = S.domain := by
    sorry

theorem mem_sameRange_iff [SetModel Y] :
    (R, S) ∈ sameRange X Y ↔ R.range = S.range := by
    sorry

variable [SetModel (Relation X Y)]

theorem inclusion_isPartialOrderOn :
    (inclusion X Y).IsPartialOrderOn Set.univ := by
    sorry

theorem sameDomain_isEquivalenceOn [SetModel X] :
    (sameDomain X Y).IsEquivalenceOn Set.univ := by
    sorry

theorem sameRange_isEquivalenceOn [SetModel Y] :
    (sameRange X Y).IsEquivalenceOn Set.univ := by
    sorry

end Comparisons

section SymmetricClosure

variable {X : Type u} [SetModel (X × X)] {R S : Relation X X}

variable [SetModel (Relation X X × Relation X X)]

theorem mem_sameSymmetricClosure_iff :
    (R, S) ∈ sameSymmetricClosure X ↔ R.symmetricClosure = S.symmetricClosure := by
    sorry

theorem sameSymmetricClosure_isEquivalenceOn [SetModel (Relation X X)] :
    (sameSymmetricClosure X).IsEquivalenceOn Set.univ := by
    sorry

end SymmetricClosure

end Relation
end Aim
