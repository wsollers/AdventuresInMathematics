import Aim.SetTheory.Theorems.Difference
import Aim.SetTheory.Predicates

/-!
# Collections

A collection on `X` is a set of subsets of `X`. It is an abbreviation, not a
new type: a collection is a set whose elements are sets, so membership,
inclusion, union, intersection, difference and complement of collections are
the set operations, and every set theorem applies to a collection as stated.

The names under `Collection.` specialize common set laws to sets of sets.
For example, `mem_union_iff` tests a set in the union of two collections,
while `mem_unionAll_iff` tests an element in the union of the members.
Further laws of `unionAll` and `interAll` are in `Theorems/Indexed.lean`.
-/

namespace Aim

universe u

/-- A collection on `X` is a set of subsets of `X`. -/
abbrev Collection (X : Type u) : Type u :=
  Set (Set X)

namespace Collection

/-- The union of all sets in a collection: readable name for `⋃₀ C`. -/
abbrev unionAll {X : Type u} (C : Collection X) : Set X :=
  ⋃₀ C

/-- The intersection of all sets in a collection: readable name for `⋂₀ C`. -/
abbrev interAll {X : Type u} (C : Collection X) : Set X :=
  ⋂₀ C

def IsAlgebra {X : Type u} (C : Collection X) : Prop :=
  (∅ : Set X) ∈ C ∧
  (∀ S ∈ C, Sᶜ ∈ C) ∧
  (∀ S ∈ C, ∀ T ∈ C, S ∪ T ∈ C)

-- ## Membership in the union and intersection of the members

/-- Some member of the collection contains the element. -/
theorem mem_unionAll_iff {X : Type u} {C : Collection X} {x : X} :
    x ∈ ⋃₀ C ↔ ∃ S, S ∈ C ∧ x ∈ S := by
  exact Set.mem_sUnion_iff

/-- Every member of the collection contains the element. -/
theorem mem_interAll_iff {X : Type u} {C : Collection X} {x : X} :
    x ∈ ⋂₀ C ↔ ∀ S, S ∈ C → x ∈ S := by
  exact Set.mem_sInter_iff

-- ## The set operations on collections

abbrev setOf {X : Type u} (P : Set X → Prop) : Collection X := Aim.setOf P
abbrev Mem {X : Type u} (C : Collection X) (S : Set X) : Prop := S ∈ C
abbrev Subset {X : Type u} (C D : Collection X) : Prop := C ⊆ D
abbrev univ {X : Type u} : Collection X := Set.univ
abbrev singleton {X : Type u} (S : Set X) : Collection X := {S}
protected abbrev insert {X : Type u} (S : Set X) (C : Collection X) : Collection X := Set.insert S C
abbrev union {X : Type u} (C D : Collection X) : Collection X := C ∪ D
abbrev inter {X : Type u} (C D : Collection X) : Collection X := C ∩ D
abbrev diff {X : Type u} (C D : Collection X) : Collection X := C \ D
abbrev symmDiff {X : Type u} (C D : Collection X) : Collection X := C ∆ D
abbrev compl {X : Type u} (C : Collection X) : Collection X := Cᶜ
abbrev Nonempty {X : Type u} (C : Collection X) : Prop := Set.Nonempty C
abbrev Disjoint {X : Type u} (C D : Collection X) : Prop := Set.Disjoint C D
abbrev Overlaps {X : Type u} (C D : Collection X) : Prop := Set.Overlaps C D
abbrev PartiallyOverlaps {X : Type u} (C D : Collection X) : Prop := Set.PartiallyOverlaps C D

-- ## Membership and equality

theorem ext {X : Type u} {C D : Collection X} (h : ∀ S, S ∈ C ↔ S ∈ D) : C = D := by
  exact Set.ext h

theorem mem_setOf_iff {X : Type u} {S : Set X} {P : Set X → Prop} :
    S ∈ setOf P ↔ P S := by
  exact Set.mem_setOf_iff

theorem notMem_empty {X : Type u} {S : Set X} : S ∉ (∅ : Collection X) := by
  exact Set.notMem_empty

theorem mem_univ {X : Type u} {S : Set X} : S ∈ Set.univ := by
  exact Set.mem_univ

theorem mem_singleton_iff {X : Type u} {S T : Set X} :
    S ∈ ({T} : Collection X) ↔ S = T := by
  exact Set.mem_singleton_iff

theorem mem_insert_iff {X : Type u} {S T : Set X} {C : Collection X} :
    S ∈ insert T C ↔ S = T ∨ S ∈ C := by
  exact Set.mem_insert_iff

theorem mem_union_iff {X : Type u} {C D : Collection X} {S : Set X} :
    S ∈ C ∪ D ↔ S ∈ C ∨ S ∈ D := by
  exact Set.mem_union_iff

theorem mem_inter_iff {X : Type u} {C D : Collection X} {S : Set X} :
    S ∈ C ∩ D ↔ S ∈ C ∧ S ∈ D := by
  exact Set.mem_inter_iff

theorem mem_sdiff_iff {X : Type u} {C D : Collection X} {S : Set X} :
    S ∈ C \ D ↔ S ∈ C ∧ S ∉ D := by
  exact Set.mem_sdiff_iff

theorem mem_symmDiff_iff {X : Type u} {C D : Collection X} {S : Set X} :
    S ∈ C ∆ D ↔ (S ∈ C ∧ S ∉ D) ∨ (S ∈ D ∧ S ∉ C) := by
  exact Set.mem_symmDiff_iff

theorem mem_compl_iff {X : Type u} {C : Collection X} {S : Set X} :
    S ∈ Cᶜ ↔ S ∉ C := by
  exact Set.mem_compl_iff

-- ## Inclusion

theorem subset_def {X : Type u} {C D : Collection X} :
    C ⊆ D ↔ ∀ S, S ∈ C → S ∈ D := by
  exact Set.subset_def

theorem mem_of_subset_of_mem {X : Type u} {C D : Collection X} {S : Set X}
    (hCD : C ⊆ D) (h : S ∈ C) : S ∈ D := by
  exact Set.mem_of_subset_of_mem hCD h

theorem mem_of_mem_of_subset {X : Type u} {C D : Collection X} {S : Set X}
    (h : S ∈ C) (hCD : C ⊆ D) : S ∈ D := by
  exact Set.mem_of_mem_of_subset h hCD

theorem subset_refl {X : Type u} (C : Collection X) : C ⊆ C := by
  exact Set.subset_refl C

theorem subset_trans {X : Type u} {C D E : Collection X} (hCD : C ⊆ D) (hDE : D ⊆ E) :
    C ⊆ E := by
  exact Set.subset_trans hCD hDE

theorem subset_antisymm {X : Type u} {C D : Collection X} (hCD : C ⊆ D) (hDC : D ⊆ C) :
    C = D := by
  exact Set.subset_antisymm hCD hDC

theorem empty_subset {X : Type u} (C : Collection X) : (∅ : Collection X) ⊆ C := by
  exact Set.empty_subset C

theorem subset_univ {X : Type u} (C : Collection X) : C ⊆ Set.univ := by
  exact Set.subset_univ C

theorem subset_union_left {X : Type u} (C D : Collection X) : C ⊆ C ∪ D := by
  exact Set.subset_union_left C D

theorem subset_union_right {X : Type u} (C D : Collection X) : D ⊆ C ∪ D := by
  exact Set.subset_union_right C D

theorem inter_subset_left {X : Type u} (C D : Collection X) : C ∩ D ⊆ C := by
  exact Set.inter_subset_left C D

theorem inter_subset_right {X : Type u} (C D : Collection X) : C ∩ D ⊆ D := by
  exact Set.inter_subset_right C D

theorem union_mono {X : Type u} {C D E F : Collection X} (hCE : C ⊆ E) (hDF : D ⊆ F) :
    C ∪ D ⊆ E ∪ F := by
  exact Set.union_mono hCE hDF

theorem inter_mono {X : Type u} {C D E F : Collection X} (hCE : C ⊆ E) (hDF : D ⊆ F) :
    C ∩ D ⊆ E ∩ F := by
  exact Set.inter_mono hCE hDF

theorem compl_subset_compl {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    Dᶜ ⊆ Cᶜ := by
  exact Set.compl_subset_compl hCD

theorem sdiff_subset {X : Type u} (C D : Collection X) : C \ D ⊆ C := by
  exact Set.sdiff_subset C D

theorem sdiff_mono {X : Type u} {C D E F : Collection X} (hCE : C ⊆ E) (hFD : F ⊆ D) :
    C \ D ⊆ E \ F := by
  exact Set.sdiff_mono hCE hFD

theorem eq_iff_subset_and_subset {X : Type u} {C D : Collection X} : C = D ↔ C ⊆ D ∧ D ⊆ C := by
  exact Set.eq_iff_subset_and_subset

theorem union_subset_iff {X : Type u} {C D E : Collection X} : C ∪ D ⊆ E ↔ C ⊆ E ∧ D ⊆ E := by
  exact Set.union_subset_iff

theorem subset_inter_iff {X : Type u} {C D E : Collection X} : C ⊆ D ∩ E ↔ C ⊆ D ∧ C ⊆ E := by
  exact Set.subset_inter_iff

-- ## Set laws

theorem union_comm {X : Type u} (C D : Collection X) : C ∪ D = D ∪ C := by
  exact Set.union_comm C D

theorem inter_comm {X : Type u} (C D : Collection X) : C ∩ D = D ∩ C := by
  exact Set.inter_comm C D

theorem union_assoc {X : Type u} (C D E : Collection X) : (C ∪ D) ∪ E = C ∪ (D ∪ E) := by
  exact Set.union_assoc C D E

theorem inter_assoc {X : Type u} (C D E : Collection X) : (C ∩ D) ∩ E = C ∩ (D ∩ E) := by
  exact Set.inter_assoc C D E

theorem union_self {X : Type u} (C : Collection X) : C ∪ C = C := by
  exact Set.union_self C

theorem inter_self {X : Type u} (C : Collection X) : C ∩ C = C := by
  exact Set.inter_self C

theorem union_empty {X : Type u} (C : Collection X) : C ∪ ∅ = C := by
  exact Set.union_empty C

theorem inter_empty {X : Type u} (C : Collection X) : C ∩ ∅ = ∅ := by
  exact Set.inter_empty C

theorem union_univ {X : Type u} (C : Collection X) : C ∪ Set.univ = Set.univ := by
  exact Set.union_univ C

theorem inter_univ {X : Type u} (C : Collection X) : C ∩ Set.univ = C := by
  exact Set.inter_univ C

theorem inter_union_distrib_left {X : Type u} (C D E : Collection X) :
    C ∩ (D ∪ E) = (C ∩ D) ∪ (C ∩ E) := by
  exact Set.inter_union_distrib_left C D E

theorem union_inter_distrib_left {X : Type u} (C D E : Collection X) :
    C ∪ (D ∩ E) = (C ∪ D) ∩ (C ∪ E) := by
  exact Set.union_inter_distrib_left C D E

theorem compl_compl {X : Type u} (C : Collection X) : Cᶜᶜ = C := by
  exact Set.compl_compl C

theorem compl_union {X : Type u} (C D : Collection X) : (C ∪ D)ᶜ = Cᶜ ∩ Dᶜ := by
  exact Set.compl_union C D

theorem compl_inter {X : Type u} (C D : Collection X) : (C ∩ D)ᶜ = Cᶜ ∪ Dᶜ := by
  exact Set.compl_inter C D

theorem sdiff_eq_inter_compl {X : Type u} (C D : Collection X) : C \ D = C ∩ Dᶜ := by
  exact Set.sdiff_eq_inter_compl C D

theorem sdiff_self {X : Type u} (C : Collection X) : C \ C = ∅ := by
  exact Set.sdiff_self C

theorem sdiff_empty {X : Type u} (C : Collection X) : C \ ∅ = C := by
  exact Set.sdiff_empty C

end Collection

end Aim
