import Aim.Relations.Relation.Interface.Properties
import Aim.SetTheory.Collection
import Aim.SetTheory.Theorems.Membership

/-!
# Equivalence classes and the quotient set

Bourbaki, *Theory of Sets*, II, §6, no. 2, p. 115: the equivalence class of
`x` is the set of all `y` related to `x`, and the quotient set `E/R` is the
set of all classes. The canonical mapping sends each element to its class.

The class of `x` is `R.sectionAt x`, which equals `R.image {x}` by
`Graph.sectionAt_eq_image_singleton`. The predicate
`Relation.IsEquivalenceOn` and its constituent laws are in
`Aim/Relations/Relation/Interface/Properties.lean`.
The examples in `RelationsOnRelations.lean` compare relations by domain,
range and symmetric closure.

The design is in `architecture/relations-functions-maps.md`, under
"Relations on one set" and "Partitions and equivalence relations". Of that
design this file has the classes and the canonical mapping on a whole type.
Partitions are not written yet.

Reading, from `Aim/Relations/READINGS.MD`: Enderton, *Elements of Set
Theory*, chapter 3, "Equivalence relations", from p. 55 (only the section
title and page were read); Givant, *Introduction to Relation Algebras*,
§1.4, p. 13, for the equations of an equivalence relation. In the ranking
order of that guide this is rank 12, after the kinds of relations (rank 9).
-/

namespace Aim

universe u

namespace Relation

/-- The classes of the elements of `A`. When `R` is an equivalence relation
on `A` this is the quotient set, written `A/R`. -/
def classes {X : Type u} [SetModel X] [SetModel (Set X)] [SetModel (X × X)]
    (R : Relation X X) (A : Set X) : Collection X :=
    {C | ∃ a, a ∈ A ∧ C = R.sectionAt a}

/-- The canonical mapping of `X` onto `X/R` sends `a` to its class. -/
def canonicalMap {X : Type u} [SetModel X] [SetModel (Set X)] [SetModel (X × X)]
    (R : Relation X X) (a : X) : {C : Set X // C ∈ R.classes Set.univ} :=
    ⟨R.sectionAt a, Set.mem_setOf_iff.mpr ⟨a, Set.mem_univ, rfl⟩⟩

/-- A set is a class exactly when it is the class of some element of `A`. -/
theorem mem_classes_iff {X : Type u} [SetModel X] [SetModel (Set X)] [SetModel (X × X)]
    {R : Relation X X} {A C : Set X} :
    C ∈ R.classes A ↔ ∃ a, a ∈ A ∧ C = R.sectionAt a := by
    sorry

/-- Two elements are related exactly when they have the same class.
Bourbaki, *Theory of Sets*, II, §6, no. 2, C55, p. 115. -/
theorem canonicalMap_eq_iff {X : Type u} [SetModel X] [SetModel (Set X)]
    [SetModel (X × X)] {R : Relation X X} (R_equivalence : R.IsEquivalenceOn Set.univ)
    {a b : X} : R.canonicalMap a = R.canonicalMap b ↔ (a, b) ∈ R := by
    sorry

/-- Every class is the class of some element. -/
theorem canonicalMap_surjective {X : Type u} [SetModel X] [SetModel (Set X)]
    [SetModel (X × X)] (R : Relation X X) (C : {C : Set X // C ∈ R.classes Set.univ}) :
    ∃ a, R.canonicalMap a = C := by
    sorry

end Relation

end Aim
