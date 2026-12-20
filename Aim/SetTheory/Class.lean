import Aim.SetTheory.Theorems.Difference
import Aim.SetTheory.Predicates

/-!
# Classes

A class is the things satisfying a predicate. Comprehension always produces a
class; whether that class is a set depends on the construction:

* in the typed construction every class is a set, so `Class X` is `Set X`;
* in ZFC a class is a property of sets, and it is a set when some set has
  exactly its members;
* in NBG the classes are the objects, and a set is a class that is a member
  of some class.

`Class` is therefore an abbreviation of `Set`: every set operation and every
set theorem applies to a class as stated. The distinction between a
represented class and a proper class needs a universe whose objects are
themselves sets, that is, a type `V` with membership between its own
elements.

The names under `Class.` specialize common set laws to classes. Only the
operations concerning representation require membership between objects
of the same type.
-/

namespace Aim

universe u

/-- A class of objects of `X`: the things satisfying a predicate on `X`. -/
abbrev Class (X : Type u) : Type u :=
  Set X

namespace Class

/-- The class of members of a foundational object. -/
def extension {V : Type u} [Membership V V] (a : V) : Class V :=
  {x | x ∈ a}

/-- A class is represented when it is the extension of some foundational object. -/
def IsRepresented {V : Type u} [Membership V V] (C : Class V) : Prop :=
  ∃ a : V, extension a = C

/-- A proper class is not represented by any foundational object. -/
def IsProper {V : Type u} [Membership V V] (C : Class V) : Prop :=
  ¬IsRepresented C

-- ## Classes of members and representation

theorem mem_extension_iff {V : Type u} [Membership V V] {a x : V} :
    x ∈ extension a ↔ x ∈ a := by
  exact Set.mem_setOf_iff

theorem isRepresented_iff {V : Type u} [Membership V V] {C : Class V} :
    C.IsRepresented ↔ ∃ a : V, extension a = C := by
  exact Iff.rfl

theorem isProper_iff {V : Type u} [Membership V V] {C : Class V} :
    C.IsProper ↔ ¬C.IsRepresented := by
  exact Iff.rfl

-- ## The set operations on classes

abbrev setOf {X : Type u} (p : X → Prop) : Class X := Aim.setOf p
abbrev Mem {X : Type u} (C : Class X) (x : X) : Prop := x ∈ C
abbrev Subset {X : Type u} (C D : Class X) : Prop := C ⊆ D
abbrev univ {X : Type u} : Class X := Set.univ
abbrev singleton {X : Type u} (x : X) : Class X := {x}
protected abbrev insert {X : Type u} (x : X) (C : Class X) : Class X := Set.insert x C
abbrev union {X : Type u} (C D : Class X) : Class X := C ∪ D
abbrev inter {X : Type u} (C D : Class X) : Class X := C ∩ D
abbrev diff {X : Type u} (C D : Class X) : Class X := C \ D
abbrev symmDiff {X : Type u} (C D : Class X) : Class X := C ∆ D
abbrev compl {X : Type u} (C : Class X) : Class X := Cᶜ
abbrev Nonempty {X : Type u} (C : Class X) : Prop := Set.Nonempty C
abbrev Disjoint {X : Type u} (C D : Class X) : Prop := Set.Disjoint C D
abbrev Overlaps {X : Type u} (C D : Class X) : Prop := Set.Overlaps C D
abbrev PartiallyOverlaps {X : Type u} (C D : Class X) : Prop := Set.PartiallyOverlaps C D

-- ## Membership and equality

theorem ext {X : Type u} {C D : Class X} (h : ∀ x, x ∈ C ↔ x ∈ D) : C = D := by
  exact Set.ext h

theorem mem_setOf_iff {X : Type u} {x : X} {p : X → Prop} :
    x ∈ setOf p ↔ p x := by
  exact Set.mem_setOf_iff

theorem notMem_empty {X : Type u} {x : X} : x ∉ (∅ : Class X) := by
  exact Set.notMem_empty

theorem mem_univ {X : Type u} {x : X} : x ∈ Set.univ := by
  exact Set.mem_univ

theorem mem_singleton_iff {X : Type u} {x a : X} :
    x ∈ ({a} : Class X) ↔ x = a := by
  exact Set.mem_singleton_iff

theorem mem_insert_iff {X : Type u} {x a : X} {C : Class X} :
    x ∈ insert a C ↔ x = a ∨ x ∈ C := by
  exact Set.mem_insert_iff

theorem mem_union_iff {X : Type u} {C D : Class X} {x : X} :
    x ∈ C ∪ D ↔ x ∈ C ∨ x ∈ D := by
  exact Set.mem_union_iff

theorem mem_inter_iff {X : Type u} {C D : Class X} {x : X} :
    x ∈ C ∩ D ↔ x ∈ C ∧ x ∈ D := by
  exact Set.mem_inter_iff

theorem mem_sdiff_iff {X : Type u} {C D : Class X} {x : X} :
    x ∈ C \ D ↔ x ∈ C ∧ x ∉ D := by
  exact Set.mem_sdiff_iff

theorem mem_symmDiff_iff {X : Type u} {C D : Class X} {x : X} :
    x ∈ C ∆ D ↔ (x ∈ C ∧ x ∉ D) ∨ (x ∈ D ∧ x ∉ C) := by
  exact Set.mem_symmDiff_iff

theorem mem_compl_iff {X : Type u} {C : Class X} {x : X} :
    x ∈ Cᶜ ↔ x ∉ C := by
  exact Set.mem_compl_iff

-- ## Inclusion

theorem subset_def {X : Type u} {C D : Class X} :
    C ⊆ D ↔ ∀ x, x ∈ C → x ∈ D := by
  exact Set.subset_def

theorem mem_of_subset_of_mem {X : Type u} {C D : Class X} {x : X}
    (hCD : C ⊆ D) (h : x ∈ C) : x ∈ D := by
  exact Set.mem_of_subset_of_mem hCD h

theorem mem_of_mem_of_subset {X : Type u} {C D : Class X} {x : X}
    (h : x ∈ C) (hCD : C ⊆ D) : x ∈ D := by
  exact Set.mem_of_mem_of_subset h hCD

theorem subset_refl {X : Type u} (C : Class X) : C ⊆ C := by
  exact Set.subset_refl C

theorem subset_trans {X : Type u} {C D E : Class X} (hCD : C ⊆ D) (hDE : D ⊆ E) : C ⊆ E := by
  exact Set.subset_trans hCD hDE

theorem subset_antisymm {X : Type u} {C D : Class X} (hCD : C ⊆ D) (hDC : D ⊆ C) : C = D := by
  exact Set.subset_antisymm hCD hDC

theorem empty_subset {X : Type u} (C : Class X) : (∅ : Class X) ⊆ C := by
  exact Set.empty_subset C

theorem subset_univ {X : Type u} (C : Class X) : C ⊆ Set.univ := by
  exact Set.subset_univ C

theorem subset_union_left {X : Type u} (C D : Class X) : C ⊆ C ∪ D := by
  exact Set.subset_union_left C D

theorem subset_union_right {X : Type u} (C D : Class X) : D ⊆ C ∪ D := by
  exact Set.subset_union_right C D

theorem inter_subset_left {X : Type u} (C D : Class X) : C ∩ D ⊆ C := by
  exact Set.inter_subset_left C D

theorem inter_subset_right {X : Type u} (C D : Class X) : C ∩ D ⊆ D := by
  exact Set.inter_subset_right C D

theorem union_mono {X : Type u} {C D E F : Class X} (hCE : C ⊆ E) (hDF : D ⊆ F) :
    C ∪ D ⊆ E ∪ F := by
  exact Set.union_mono hCE hDF

theorem inter_mono {X : Type u} {C D E F : Class X} (hCE : C ⊆ E) (hDF : D ⊆ F) :
    C ∩ D ⊆ E ∩ F := by
  exact Set.inter_mono hCE hDF

theorem compl_subset_compl {X : Type u} {C D : Class X} (hCD : C ⊆ D) : Dᶜ ⊆ Cᶜ := by
  exact Set.compl_subset_compl hCD

theorem sdiff_subset {X : Type u} (C D : Class X) : C \ D ⊆ C := by
  exact Set.sdiff_subset C D

theorem sdiff_mono {X : Type u} {C D E F : Class X} (hCE : C ⊆ E) (hFD : F ⊆ D) :
    C \ D ⊆ E \ F := by
  exact Set.sdiff_mono hCE hFD

theorem eq_iff_subset_and_subset {X : Type u} {C D : Class X} : C = D ↔ C ⊆ D ∧ D ⊆ C := by
  exact Set.eq_iff_subset_and_subset

theorem union_subset_iff {X : Type u} {C D E : Class X} : C ∪ D ⊆ E ↔ C ⊆ E ∧ D ⊆ E := by
  exact Set.union_subset_iff

theorem subset_inter_iff {X : Type u} {C D E : Class X} : C ⊆ D ∩ E ↔ C ⊆ D ∧ C ⊆ E := by
  exact Set.subset_inter_iff

-- ## Set laws

theorem union_comm {X : Type u} (C D : Class X) : C ∪ D = D ∪ C := by
  exact Set.union_comm C D

theorem inter_comm {X : Type u} (C D : Class X) : C ∩ D = D ∩ C := by
  exact Set.inter_comm C D

theorem union_assoc {X : Type u} (C D E : Class X) : (C ∪ D) ∪ E = C ∪ (D ∪ E) := by
  exact Set.union_assoc C D E

theorem inter_assoc {X : Type u} (C D E : Class X) : (C ∩ D) ∩ E = C ∩ (D ∩ E) := by
  exact Set.inter_assoc C D E

theorem union_self {X : Type u} (C : Class X) : C ∪ C = C := by
  exact Set.union_self C

theorem inter_self {X : Type u} (C : Class X) : C ∩ C = C := by
  exact Set.inter_self C

theorem union_empty {X : Type u} (C : Class X) : C ∪ ∅ = C := by
  exact Set.union_empty C

theorem inter_empty {X : Type u} (C : Class X) : C ∩ ∅ = ∅ := by
  exact Set.inter_empty C

theorem union_univ {X : Type u} (C : Class X) : C ∪ Set.univ = Set.univ := by
  exact Set.union_univ C

theorem inter_univ {X : Type u} (C : Class X) : C ∩ Set.univ = C := by
  exact Set.inter_univ C

theorem inter_union_distrib_left {X : Type u} (C D E : Class X) :
    C ∩ (D ∪ E) = (C ∩ D) ∪ (C ∩ E) := by
  exact Set.inter_union_distrib_left C D E

theorem union_inter_distrib_left {X : Type u} (C D E : Class X) :
    C ∪ (D ∩ E) = (C ∪ D) ∩ (C ∪ E) := by
  exact Set.union_inter_distrib_left C D E

theorem compl_compl {X : Type u} (C : Class X) : Cᶜᶜ = C := by
  exact Set.compl_compl C

theorem compl_union {X : Type u} (C D : Class X) : (C ∪ D)ᶜ = Cᶜ ∩ Dᶜ := by
  exact Set.compl_union C D

theorem compl_inter {X : Type u} (C D : Class X) : (C ∩ D)ᶜ = Cᶜ ∪ Dᶜ := by
  exact Set.compl_inter C D

theorem sdiff_eq_inter_compl {X : Type u} (C D : Class X) : C \ D = C ∩ Dᶜ := by
  exact Set.sdiff_eq_inter_compl C D

theorem sdiff_self {X : Type u} (C : Class X) : C \ C = ∅ := by
  exact Set.sdiff_self C

theorem sdiff_empty {X : Type u} (C : Class X) : C \ ∅ = C := by
  exact Set.sdiff_empty C

end Class

end Aim
