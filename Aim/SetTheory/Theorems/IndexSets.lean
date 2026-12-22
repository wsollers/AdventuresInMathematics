import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Predicates

/-!
# Unions and intersections over a set of indices

Statements are exercises for the learner, ordered by dependency. The
membership lemmas `mem_biUnion_iff` and `mem_biInter_iff` are in
`Theorems/Membership.lean`.

`⋃ i, F i` runs over every index of the index type. `⋃ i ∈ J, F i` runs over
the indices in a set `J`. The index may itself be a set, which is how a
statement about a collection is written: `⋃ S ∈ C, Sᶜ` is the union of the
complements of the members of `C`.

Sources: Enderton, *Elements of Set Theory*, chapter 2, the distributive laws
and De Morgan's laws for a collection (pp. 30–31), written there as
`A ∩ ⋃ℬ = ⋃{A ∩ X | X ∈ ℬ}` and `C - ⋃𝒜 = ⋂{C - X | X ∈ 𝒜}`; Halmos, *Naive
Set Theory*, section 5 (p. 20), De Morgan's laws for a collection.

Enderton assumes the collection is nonempty in three of his four laws,
because in ZFC the intersection of the empty collection is not a set. Here
that intersection is `univ`, and only `sdiff_biUnion` and `sdiff_sUnion` still
need the assumption.
-/

namespace Aim
namespace Set

universe u v

variable {X : Type u} [SetModel X]

-- ## Inclusion

/-- Every member with index in `J` lies in the union over `J`. -/
theorem subset_biUnion {I : Type v} [SetModel I] {J : Set I} (F : Family I X) {i : I}
    (hi : i ∈ J) : F i ⊆ (⋃ j ∈ J, F j) := by
  rw [Set.subset_def]
  intro x hxFi
  rw [mem_biUnion_iff]
  exact ⟨i, hi, hxFi⟩

/-- A union over `J` lies in a set exactly when every member with index in `J` does. -/
theorem biUnion_subset_iff {I : Type v} [SetModel I] {J : Set I} {F : Family I X}
    {T : Set X} : (⋃ i ∈ J, F i) ⊆ T ↔ ∀ i, i ∈ J → F i ⊆ T := by
  constructor
  . --
    intro hsub i hiJ
    rw [Set.subset_def] at hsub
    rw [Set.subset_def]
    intro x hxFi
    have himp := (hsub x)
    rw [mem_biUnion_iff] at himp
    have hxT := himp ⟨i, hiJ, hxFi⟩
    exact hxT
  . --
    intro hall
    rw [Set.subset_def]
    intro x hxUnion
    rw [mem_biUnion_iff] at hxUnion
    obtain ⟨i, hboth⟩ := hxUnion
    have hFiT := hall i hboth.left
    rw [Set.subset_def] at hFiT
    have hxT := hFiT x hboth.right
    exact hxT

/-- The intersection over `J` lies in each member with index in `J`. -/
theorem biInter_subset {I : Type v} [SetModel I] {J : Set I} (F : Family I X) {i : I}
    (hi : i ∈ J) : (⋂ j ∈ J, F j) ⊆ F i := by
  rw [Set.subset_def]
  intro x hxInter
  rw [mem_biInter_iff] at hxInter
  have hxFi := hxInter i hi
  exact hxFi

/-- A set lies in an intersection over `J` exactly when it lies in each member
with index in `J`. -/
theorem subset_biInter_iff {I : Type v} [SetModel I] {J : Set I} {F : Family I X}
    {S : Set X} : S ⊆ (⋂ i ∈ J, F i) ↔ ∀ i, i ∈ J → S ⊆ F i := by
  constructor
  . --
    intro hSInter
    intro i hiJ
    rw [Set.subset_def]
    intro x hxS
    rw [Set.subset_def] at hSInter
    have hxInter := hSInter x hxS
    rw [mem_biInter_iff] at hxInter
    have hxFi := hxInter i hiJ
    exact hxFi
  . --

    sorry

-- ## The set of indices

/-- More indices enlarge the union. -/
theorem biUnion_subset_biUnion_of_subset {I : Type v} [SetModel I] {J K : Set I}
    (F : Family I X) (hJK : J ⊆ K) : (⋃ i ∈ J, F i) ⊆ (⋃ i ∈ K, F i) := by
  sorry

/-- More indices shrink the intersection. -/
theorem biInter_subset_biInter_of_subset {I : Type v} [SetModel I] {J K : Set I}
    (F : Family I X) (hJK : J ⊆ K) : (⋂ i ∈ K, F i) ⊆ (⋂ i ∈ J, F i) := by
  sorry

/-- A union over no indices is empty. -/
theorem biUnion_empty {I : Type v} [SetModel I] (F : Family I X) :
    (⋃ i ∈ (∅ : Set I), F i) = ∅ := by
  sorry

/-- An intersection over no indices is universal. -/
theorem biInter_empty {I : Type v} [SetModel I] (F : Family I X) :
    (⋂ i ∈ (∅ : Set I), F i) = univ := by
  sorry

/-- A union over every index is the indexed union. -/
theorem biUnion_univ {I : Type v} [SetModel I] (F : Family I X) :
    (⋃ i ∈ (Set.univ : Set I), F i) = (⋃ i, F i) := by
  sorry

/-- An intersection over every index is the indexed intersection. -/
theorem biInter_univ {I : Type v} [SetModel I] (F : Family I X) :
    (⋂ i ∈ (Set.univ : Set I), F i) = (⋂ i, F i) := by
  sorry

/-- A union over one index is that member. -/
theorem biUnion_singleton {I : Type v} [SetModel I] (F : Family I X) (i : I) :
    (⋃ j ∈ ({i} : Set I), F j) = F i := by
  sorry

/-- An intersection over one index is that member. -/
theorem biInter_singleton {I : Type v} [SetModel I] (F : Family I X) (i : I) :
    (⋂ j ∈ ({i} : Set I), F j) = F i := by
  sorry

/-- A union over two sets of indices is the union of the two unions. -/
theorem biUnion_union {I : Type v} [SetModel I] (J K : Set I) (F : Family I X) :
    (⋃ i ∈ J ∪ K, F i) = (⋃ i ∈ J, F i) ∪ (⋃ i ∈ K, F i) := by
  sorry

/-- An intersection over two sets of indices is the intersection of the two
intersections. -/
theorem biInter_union {I : Type v} [SetModel I] (J K : Set I) (F : Family I X) :
    (⋂ i ∈ J ∪ K, F i) = (⋂ i ∈ J, F i) ∩ (⋂ i ∈ K, F i) := by
  sorry

-- ## Distribution and De Morgan's laws

/-- Intersection distributes over a union over `J`. -/
theorem inter_biUnion {I : Type v} [SetModel I] (S : Set X) (J : Set I) (F : Family I X) :
    S ∩ (⋃ i ∈ J, F i) = (⋃ i ∈ J, S ∩ F i) := by
  sorry

/-- Union distributes over an intersection over `J` (classical). -/
theorem union_biInter {I : Type v} [SetModel I] (S : Set X) (J : Set I) (F : Family I X) :
    S ∪ (⋂ i ∈ J, F i) = (⋂ i ∈ J, S ∪ F i) := by
  sorry

/-- De Morgan: the complement of a union over `J` is the intersection of the
complements. -/
theorem compl_biUnion {I : Type v} [SetModel I] (J : Set I) (F : Family I X) :
    (⋃ i ∈ J, F i)ᶜ = (⋂ i ∈ J, (F i)ᶜ) := by
  sorry

/-- De Morgan: the complement of an intersection over `J` is the union of the
complements (classical). -/
theorem compl_biInter {I : Type v} [SetModel I] (J : Set I) (F : Family I X) :
    (⋂ i ∈ J, F i)ᶜ = (⋃ i ∈ J, (F i)ᶜ) := by
  sorry

/-- De Morgan for a difference: removing a union over `J` leaves the
intersection of the differences. The set of indices must be nonempty: with no
indices the left side is `S` and the right side is `univ`. -/
theorem sdiff_biUnion {I : Type v} [SetModel I] (S : Set X) {J : Set I} (F : Family I X)
    (hJ : J.Nonempty) : S \ (⋃ i ∈ J, F i) = (⋂ i ∈ J, S \ F i) := by
  sorry

/-- De Morgan for a difference: removing an intersection over `J` leaves the
union of the differences (classical). -/
theorem sdiff_biInter {I : Type v} [SetModel I] (S : Set X) (J : Set I) (F : Family I X) :
    S \ (⋂ i ∈ J, F i) = (⋃ i ∈ J, S \ F i) := by
  sorry

-- ## Collections: the index is a set

/-- The union of a collection is the union of its members. -/
theorem sUnion_eq_biUnion [SetModel (Set X)] (C : Collection X) :
    ⋃₀ C = (⋃ S ∈ C, S) := by
  sorry

/-- The intersection of a collection is the intersection of its members. -/
theorem sInter_eq_biInter [SetModel (Set X)] (C : Collection X) :
    ⋂₀ C = (⋂ S ∈ C, S) := by
  sorry

/-- Intersection distributes over the union of a collection. -/
theorem inter_sUnion [SetModel (Set X)] (S : Set X) (C : Collection X) :
    S ∩ ⋃₀ C = (⋃ T ∈ C, S ∩ T) := by
  sorry

/-- Union distributes over the intersection of a collection (classical). -/
theorem union_sInter [SetModel (Set X)] (S : Set X) (C : Collection X) :
    S ∪ ⋂₀ C = (⋂ T ∈ C, S ∪ T) := by
  sorry

/-- De Morgan: the complement of the union of a collection is the intersection
of the complements of its members. -/
theorem compl_sUnion [SetModel (Set X)] (C : Collection X) :
    (⋃₀ C)ᶜ = (⋂ S ∈ C, Sᶜ) := by
  sorry

/-- De Morgan: the complement of the intersection of a collection is the union
of the complements of its members (classical). -/
theorem compl_sInter [SetModel (Set X)] (C : Collection X) :
    (⋂₀ C)ᶜ = (⋃ S ∈ C, Sᶜ) := by
  sorry

/-- De Morgan for a difference: removing the union of a nonempty collection
leaves the intersection of the differences. -/
theorem sdiff_sUnion [SetModel (Set X)] (S : Set X) {C : Collection X} (hC : C.Nonempty) :
    S \ ⋃₀ C = (⋂ T ∈ C, S \ T) := by
  sorry

/-- De Morgan for a difference: removing the intersection of a collection
leaves the union of the differences (classical). -/
theorem sdiff_sInter [SetModel (Set X)] (S : Set X) (C : Collection X) :
    S \ ⋂₀ C = (⋃ T ∈ C, S \ T) := by
  sorry

end Set
end Aim
