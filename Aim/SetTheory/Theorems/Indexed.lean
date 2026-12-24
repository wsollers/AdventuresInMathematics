import Aim.SetTheory.Theorems.Difference
import Aim.SetTheory.Family

/-!
# Arbitrary unions and intersections

Statements are exercises for the learner, ordered by dependency. A family is
written `F : Family I X` and a collection `C : Collection X`. The membership
lemmas for `⋃`, `⋂`, `⋃₀` and `⋂₀` are in `Theorems/Membership.lean`.
-/

namespace Aim

universe u v

variable {X : Type u} [SetModel X]

namespace Set

/-- Every member lies in the indexed union. -/
theorem subset_iUnion {I : Type v} (F : Family I X) (i : I) :
    F i ⊆ (⋃ j, F j) := by
  rw [Set.subset_def]
  intro x x_mem_Fi
  rw [mem_iUnion_iff]
  refine ⟨i, ?_⟩
  exact x_mem_Fi

/-- An indexed union lies in a set exactly when every member does. -/
theorem iUnion_subset_iff {I : Type v} {F : Family I X} {T : Set X} :
    (⋃ i, F i) ⊆ T ↔ ∀ i, F i ⊆ T := by
  constructor
  . --
    intro union_subset_T
    intro i
    rw [Set.subset_def]
    intro x
    intro x_mem_Fi
    rw [Set.subset_def] at union_subset_T
    have x_mem_T_of_mem_union := (union_subset_T x)
    rw [mem_iUnion_iff] at x_mem_T_of_mem_union
    exact x_mem_T_of_mem_union ⟨i, x_mem_Fi⟩
  . --
    intro each_Fi_subset_T
    rw [Set.subset_def]
    intro x x_mem_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, x_mem_Fi⟩ := x_mem_union
    have Fi_subset_T := each_Fi_subset_T i
    exact Fi_subset_T x_mem_Fi

/-- The indexed intersection lies in each member. -/
theorem iInter_subset {I : Type v} (F : Family I X) (i : I) :
    (⋂ j, F j) ⊆ F i := by
  rw [subset_def]
  intro x x_mem_inter
  rw [mem_iInter_iff] at x_mem_inter
  have x_mem_Fi := x_mem_inter i
  exact x_mem_Fi

/-- A set lies in an indexed intersection exactly when it lies in each member. -/
theorem subset_iInter_iff {I : Type v} {F : Family I X} {S : Set X} :
    S ⊆ (⋂ i, F i) ↔ ∀ i, S ⊆ F i := by
  constructor
  . --
    intro S_subset_inter
    intro i
    rw [Set.subset_def]
    intro x x_mem_S
    rw [Set.subset_def] at S_subset_inter
    have x_mem_inter := S_subset_inter x x_mem_S
    rw [mem_iInter_iff] at x_mem_inter
    have x_mem_Fi := x_mem_inter i
    exact x_mem_Fi
  . --
    intro S_subset_each_Fi
    rw [Set.subset_def]
    intro x x_mem_S
    rw [mem_iInter_iff]
    intro i
    have S_subset_Fi := S_subset_each_Fi i
    rw [Set.subset_def] at S_subset_Fi
    exact S_subset_Fi x x_mem_S


/-- Indexed union preserves pointwise inclusion. -/
theorem iUnion_mono {I : Type v} {F G : Family I X} (hFG : ∀ i, F i ⊆ G i) :
    (⋃ i, F i) ⊆ (⋃ i, G i) := by
  rw [Set.subset_def]
  intro x x_mem_union_F
  rw [mem_iUnion_iff] at x_mem_union_F
  rw [mem_iUnion_iff]
  obtain ⟨i, x_mem_Fi⟩ := x_mem_union_F
  refine ⟨i, ?_⟩
  have Fi_subset_Gi := hFG i
  rw [subset_def] at Fi_subset_Gi
  have x_mem_Gi := (Fi_subset_Gi x) x_mem_Fi
  exact x_mem_Gi

/-- Indexed intersection preserves pointwise inclusion. -/
theorem iInter_mono {I : Type v} {F G : Family I X} (hFG : ∀ i, F i ⊆ G i) :
    (⋂ i, F i) ⊆ (⋂ i, G i) := by
  rw [Set.subset_def]
  intro x x_mem_inter_F
  rw [mem_iInter_iff]
  intro i
  rw [mem_iInter_iff] at x_mem_inter_F
  have x_mem_Fi := x_mem_inter_F i
  have Fi_subset_Gi := hFG i
  rw [Set.subset_def] at Fi_subset_Gi
  have x_mem_Gi := Fi_subset_Gi x x_mem_Fi
  exact x_mem_Gi

/-- A union over an empty index type is empty. -/
theorem iUnion_eq_empty_of_isEmpty {I : Type v} (F : Family I X) (hI : ∀ _i : I, False) :
    (⋃ i, F i) = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, _⟩ := x_mem_union
    exact False.elim (hI i)
  . --
    intro x_mem_empty
    exact False.elim (notMem_empty x_mem_empty)


/-- An intersection over an empty index type is universal. -/
theorem iInter_eq_univ_of_isEmpty {I : Type v} (F : Family I X) (hI : ∀ _i : I, False) :
    (⋂ i, F i) = univ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_inter
    exact mem_univ
  . --
    intro x_mem_univ
    rw [mem_iInter_iff]
    intro i
    have absurdity := hI i
    contradiction

/-- Intersection distributes over arbitrary union. -/
theorem inter_iUnion {I : Type v} (S : Set X) (F : Family I X) :
    S ∩ (⋃ i, F i) = (⋃ i, S ∩ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_S_inter_union
    rw [mem_inter_iff] at x_mem_S_inter_union
    obtain ⟨x_mem_S, x_mem_union⟩ := x_mem_S_inter_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, x_mem_Fi⟩ := x_mem_union
    rw [mem_iUnion_iff]
    refine ⟨i, ?_⟩
    have x_mem_S_and_x_mem_Fi := And.intro x_mem_S x_mem_Fi
    exact mem_inter_iff.mpr x_mem_S_and_x_mem_Fi -- omfg lost too many brain cells trying to remember this identity
  . --
    intro x_mem_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, x_mem_S_inter_Fi⟩ := x_mem_union
    rw [mem_inter_iff] at x_mem_S_inter_Fi
    obtain ⟨x_mem_S, x_mem_Fi⟩ := x_mem_S_inter_Fi
    rw [mem_inter_iff]
    constructor
    . --
      exact x_mem_S
    . --
      rw [mem_iUnion_iff]
      refine ⟨i, ?_⟩
      exact x_mem_Fi

/-- Union distributes over arbitrary intersection (classical). -/
theorem union_iInter {I : Type v} (S : Set X) (F : Family I X) :
    S ∪ (⋂ i, F i) = (⋂ i, S ∪ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_S_union_inter
    rw [mem_union_iff] at x_mem_S_union_inter
    rw [mem_iInter_iff]
    intro i
    rw [Set.mem_union_iff]
    rcases x_mem_S_union_inter with x_mem_S | x_mem_inter
    . --
      left
      exact x_mem_S
    . --
      rw [mem_iInter_iff] at x_mem_inter
      have x_mem_Fi := x_mem_inter i
      right
      exact x_mem_Fi
  . --
    intro x_mem_inter
    rw [mem_union_iff]
    by_cases membership_in_S : x ∈ S
    .
      left
      exact membership_in_S
    .
      right
      rw [mem_iInter_iff]
      intro i
      rw [mem_iInter_iff] at x_mem_inter
      have x_mem_S_union_Fi := x_mem_inter i
      rw [Set.mem_union_iff] at x_mem_S_union_Fi
      rcases x_mem_S_union_Fi with x_mem_S | x_mem_Fi
      . contradiction
      . exact x_mem_Fi


/-- Indexed De Morgan: complement of a union is the intersection of complements. -/
theorem compl_iUnion {I : Type v} (F : Family I X) :
    (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_notMem_union
    rw [mem_iInter_iff]
    intro i
    rw [mem_compl_iff]
    rw [mem_compl_iff] at x_notMem_union
    rw [mem_iUnion_iff] at x_notMem_union
    intro x_mem_Fi -- ¬ allows you to intro
    exact x_notMem_union ⟨i, x_mem_Fi⟩ --pass in the pair to gen the contra
  . --
    intro x_mem_inter_compls
    rw [mem_compl_iff]
    rw [mem_iInter_iff] at x_mem_inter_compls
    intro x_mem_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, x_mem_Fi⟩ := x_mem_union
    exact mem_compl_iff.mp (x_mem_inter_compls i) x_mem_Fi

/-- Indexed De Morgan: complement of an intersection is the union of complements (classical). -/
theorem compl_iInter {I : Type v} (F : Family I X) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_notMem_inter
    rw [Set.mem_iUnion_iff]
    rw [mem_compl_iff] at x_notMem_inter
    rw [mem_iInter_iff] at x_notMem_inter
    obtain ⟨i, x_notMem_Fi⟩ := Classical.not_forall.mp x_notMem_inter
    exact ⟨i, mem_compl_iff.mpr x_notMem_Fi⟩
  . --
    intro x_mem_union_compls
    rw [mem_compl_iff]
    intro x_mem_inter
    rw [mem_iUnion_iff] at x_mem_union_compls
    obtain ⟨i, x_notMem_Fi⟩ := x_mem_union_compls
    rw [mem_compl_iff] at x_notMem_Fi
    rw [mem_iInter_iff] at x_mem_inter
    have x_mem_Fi := x_mem_inter i
    contradiction

/-- Removing an indexed union requires an index to recover membership in S. -/
theorem sdiff_iUnion {I : Type v} (S : Set X) (F : Family I X)
    (hI : _root_.Nonempty I) : S \ (⋃ i, F i) = (⋂ i, S \ F i) := by
  apply Set.ext
  intro x
  simp only [mem_sdiff_iff, mem_iUnion_iff, mem_iInter_iff, not_exists]
  constructor
  · rintro ⟨hxS, h⟩ i
    exact ⟨hxS, h i⟩
  · intro h
    obtain ⟨i⟩ := hI
    exact ⟨(h i).1, fun j => (h j).2⟩

/-- Removing an indexed intersection leaves the union of the differences (classical). -/
theorem sdiff_iInter {I : Type v} (S : Set X) (F : Family I X) :
    S \ (⋂ i, F i) = (⋃ i, S \ F i) := by
  simp only [sdiff_eq_inter_compl, compl_iInter, inter_iUnion]

/-- Every member of a collection lies in its union. -/
theorem subset_sUnion [SetModel (Set X)] {C : Collection X} {S : Set X} (hS : S ∈ C) :
    S ⊆ ⋃₀ C := by
  rw [subset_def]
  intro x x_mem_S
  rw [mem_sUnion_iff]
  exact ⟨S, hS, x_mem_S⟩

/-- A collection union lies in a set exactly when every member does. -/
theorem sUnion_subset_iff [SetModel (Set X)] {C : Collection X} {T : Set X} :
    ⋃₀ C ⊆ T ↔ ∀ S, S ∈ C → S ⊆ T := by
  constructor
  . -- (⇒) a member lies in the union, and the union lies in T
    intro union_subset_T S S_mem_C
    have S_subset_union := subset_sUnion S_mem_C
    exact subset_trans S_subset_union union_subset_T
  . -- (⇐) an element of the union is in some member, and that member lies in T
    intro each_S_subset_T
    rw [subset_def]
    intro x x_mem_union
    rw [mem_sUnion_iff] at x_mem_union
    obtain ⟨S, S_mem_C, x_mem_S⟩ := x_mem_union
    have S_subset_T := each_S_subset_T S S_mem_C
    exact mem_of_mem_of_subset x_mem_S S_subset_T

/-- A collection intersection lies in each member. -/
theorem sInter_subset [SetModel (Set X)] {C : Collection X} {S : Set X} (hS : S ∈ C) :
    ⋂₀ C ⊆ S := by
  rw [subset_def]
  intro x x_mem_inter
  rw [mem_sInter_iff] at x_mem_inter
  exact x_mem_inter S hS

/-- A set lies in a collection intersection exactly when it lies in every member. -/
theorem subset_sInter_iff [SetModel (Set X)] {C : Collection X} {S : Set X} :
    S ⊆ ⋂₀ C ↔ ∀ T, T ∈ C → S ⊆ T := by
  constructor
  . -- (⇒) S lies in the intersection, and the intersection lies in each member
    intro S_subset_inter T T_mem_C
    have inter_subset_T := sInter_subset T_mem_C
    exact subset_trans S_subset_inter inter_subset_T
  . -- (⇐) an element of S is in every member, because S lies in every member
    intro S_subset_each_T
    rw [subset_def]
    intro x x_mem_S
    rw [mem_sInter_iff]
    intro T T_mem_C
    have S_subset_T := S_subset_each_T T T_mem_C
    exact mem_of_mem_of_subset x_mem_S S_subset_T

/-- Adding sets enlarges their union. -/
theorem sUnion_mono [SetModel (Set X)] {C D : Collection X} (hCD : C ⊆ D) :
    ⋃₀ C ⊆ ⋃₀ D := by
  rw [sUnion_subset_iff]
  intro S S_mem_C
  have S_mem_D := mem_of_subset_of_mem hCD S_mem_C
  exact subset_sUnion S_mem_D

/-- Adding sets shrinks their intersection. -/
theorem sInter_anti [SetModel (Set X)] {C D : Collection X} (hCD : C ⊆ D) :
    ⋂₀ D ⊆ ⋂₀ C := by
  rw [subset_sInter_iff]
  intro S S_mem_C
  have S_mem_D := mem_of_subset_of_mem hCD S_mem_C
  exact sInter_subset S_mem_D

/-- The union of the empty collection is empty. -/
theorem sUnion_empty [SetModel (Set X)] :
    ⋃₀ (∅ : Collection X) = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_union
    rw [mem_sUnion_iff] at x_mem_union
    obtain ⟨S, S_mem_empty_and_x_mem_S⟩ := x_mem_union
    exact False.elim (notMem_empty S_mem_empty_and_x_mem_S.left)
  . --
    intro x_mem_empty
    rw [mem_sUnion_iff]
    exact False.elim (notMem_empty x_mem_empty)

/-- The intersection of the empty collection is universal. -/
theorem sInter_empty [SetModel (Set X)] :
    ⋂₀ (∅ : Collection X) = univ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_inter
    exact mem_univ
  . --
    intro x_mem_univ
    rw [mem_sInter_iff]
    intro S S_mem_empty
    exact False.elim (notMem_empty S_mem_empty)

/-- The intersection of the collection whose members are `S` and `T` is
`S ∩ T`. -/
theorem sInter_pair [SetModel (Set X)] (S T : Set X) :
    ⋂₀ ({S, T} : Collection X) = S ∩ T := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_inter
    rw [mem_sInter_iff] at x_mem_inter
    have x_mem_S_of_S_mem_pair := x_mem_inter S
    have x_mem_T_of_T_mem_pair := x_mem_inter T
    rw [Set.mem_inter_iff]
    constructor
    . -- x ∈ S
      apply_assumption
      rw [mem_insert_iff]
      left
      trivial
    . -- x ∈ T
      apply_assumption
      rw [mem_insert_iff]
      right
      rw [mem_singleton_iff]
  . --
    intro x_mem_S_inter_T
    rw [mem_sInter_iff]
    rw [mem_inter_iff] at x_mem_S_inter_T
    intro A
    intro A_mem_pair
    rw [mem_insert_iff] at A_mem_pair
    rcases A_mem_pair with A_eq_S | A_eq_T
    . --
      rw [A_eq_S]
      exact x_mem_S_inter_T.1
    . --
      rw [mem_singleton_iff] at A_eq_T
      rw [A_eq_T]
      exact x_mem_S_inter_T.2


/-- Forgetting the indices preserves the union. -/
theorem sUnion_range [SetModel (Set X)] {I : Type v} (F : Family I X) :
    ⋃₀ (Family.range F) = (⋃ i, F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_union
    rw [mem_sUnion_iff] at x_mem_union
    rw [mem_iUnion_iff]
    obtain ⟨S, S_mem_range_and_x_mem_S⟩ := x_mem_union
    obtain ⟨S_mem_range, x_mem_S⟩ := S_mem_range_and_x_mem_S
    rw [Family.mem_range_iff] at S_mem_range
    obtain ⟨i, Fi_eq_S⟩ := S_mem_range
    refine ⟨i, ?_⟩
    rw [Fi_eq_S]
    exact x_mem_S
  . --
    intro x_mem_union
    rw [mem_sUnion_iff]
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, x_mem_Fi⟩ := x_mem_union
    refine ⟨F i, ?_, ?_⟩
    . -- F i ∈ Family.range F
      rw [Family.mem_range_iff]
      exact ⟨i, rfl⟩ -- F i_1 = F i -> use rfl
    . -- x ∈ F i
      exact x_mem_Fi

/-- Forgetting the indices preserves the intersection. -/
theorem sInter_range [SetModel (Set X)] {I : Type v} (F : Family I X) :
    ⋂₀ (Family.range F) = (⋂ i, F i) := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) x belongs to every indexed set
    intro x_mem_inter
    rw [mem_sInter_iff] at x_mem_inter
    rw [mem_iInter_iff]
    intro i
    apply x_mem_inter (F i)
    rw [Family.mem_range_iff]
    exact ⟨i, rfl⟩
  . -- (⇐) x belongs to every set in the range
    intro x_mem_inter
    rw [mem_sInter_iff]
    intro S S_mem_range
    rw [Family.mem_range_iff] at S_mem_range
    obtain ⟨i, Fi_eq_S⟩ := S_mem_range
    rw [mem_iInter_iff] at x_mem_inter
    rw [← Fi_eq_S]
    exact x_mem_inter i

-- ## Two collections (Enderton, chapter 2, exercises 21 and 22, p. 32)

/-- The union of two collections taken together is the union of their unions. -/
theorem sUnion_union [SetModel (Set X)] (C D : Collection X) :
    ⋃₀ (C ∪ D) = ⋃₀ C ∪ ⋃₀ D := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_union
    rw [mem_sUnion_iff] at x_mem_union
    obtain ⟨S, S_mem_union_and_x_mem_S⟩ := x_mem_union
    rw [Collection.mem_union_iff] at S_mem_union_and_x_mem_S
    rw [Set.mem_union_iff]
    rcases S_mem_union_and_x_mem_S.1 with S_mem_C | S_mem_D
    .
      left
      rw [mem_sUnion_iff]
      refine ⟨S, S_mem_C, S_mem_union_and_x_mem_S.2⟩
    .
      right
      rw [mem_sUnion_iff]
      refine ⟨S, S_mem_D, S_mem_union_and_x_mem_S.2⟩
  . --
    intro x_mem_union_C_or_union_D
    rw [mem_sUnion_iff]
    rw [mem_union_iff] at x_mem_union_C_or_union_D
    rcases x_mem_union_C_or_union_D with x_mem_union_C | x_mem_union_D
    . --
      rw [mem_sUnion_iff] at x_mem_union_C
      obtain ⟨S, S_mem_C, x_mem_S⟩ := x_mem_union_C
      refine ⟨S, ?_, x_mem_S⟩
      rw [Collection.mem_union_iff]
      left
      exact S_mem_C
    . --
      rw [mem_sUnion_iff] at x_mem_union_D
      obtain ⟨S, S_mem_D, x_mem_S⟩ := x_mem_union_D
      refine ⟨S, ?_, x_mem_S⟩
      rw [Collection.mem_union_iff]
      right
      exact S_mem_D

/-- The intersection of two collections taken together is the intersection of
their intersections. -/
theorem sInter_union [SetModel (Set X)] (C D : Collection X) :
    ⋂₀ (C ∪ D) = ⋂₀ C ∩ ⋂₀ D := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_inter
    rw [mem_sInter_iff] at x_mem_inter
    rw [mem_inter_iff]
    constructor
    . --
      rw [mem_sInter_iff]
      intro S S_mem_C
      have x_mem_S_of_S_mem_union := x_mem_inter S
      rw [mem_union_iff] at x_mem_S_of_S_mem_union
      apply x_mem_S_of_S_mem_union
      left
      exact S_mem_C
    . --
      rw [mem_sInter_iff]
      intro S S_mem_D
      have x_mem_S_of_S_mem_union := x_mem_inter S
      apply x_mem_S_of_S_mem_union
      rw [mem_union_iff]
      right
      exact S_mem_D
  . --
    intro x_mem_inter_C_and_inter_D
    rw [mem_sInter_iff]
    intro S S_mem_union
    rw [mem_inter_iff] at x_mem_inter_C_and_inter_D
    rw [mem_sInter_iff] at x_mem_inter_C_and_inter_D
    rw [mem_sInter_iff] at x_mem_inter_C_and_inter_D
    have x_mem_S_of_S_mem_C := x_mem_inter_C_and_inter_D.1 S
    have x_mem_S_of_S_mem_D := x_mem_inter_C_and_inter_D.2 S
    rw [mem_union_iff] at S_mem_union
    rcases S_mem_union with S_mem_C | S_mem_D
    . --
      exact (x_mem_S_of_S_mem_C S_mem_C)
    . --
      exact (x_mem_S_of_S_mem_D S_mem_D)

-- ## Two indices

/-- Two indexed unions can be taken in either order. -/
theorem iUnion_comm {I J : Type v} (F : I → J → Set X) :
    (⋃ i, ⋃ j, F i j) = (⋃ j, ⋃ i, F i j) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨i, x_mem_union_over_j⟩ := x_mem_union
    rw [mem_iUnion_iff] at x_mem_union_over_j
    obtain ⟨j, x_mem_Fij⟩ := x_mem_union_over_j
    rw [mem_iUnion_iff]
    refine ⟨j, ?_⟩
    rw [mem_iUnion_iff]
    refine ⟨i, ?_⟩
    exact x_mem_Fij
  . --
    intro x_mem_union
    rw [mem_iUnion_iff] at x_mem_union
    obtain ⟨j, x_mem_union_over_i⟩ := x_mem_union
    rw [mem_iUnion_iff] at x_mem_union_over_i
    obtain ⟨i, x_mem_Fij⟩ := x_mem_union_over_i
    rw [mem_iUnion_iff]
    refine ⟨i, ?_⟩
    rw [mem_iUnion_iff]
    refine ⟨j, ?_⟩
    exact x_mem_Fij

/-- Two indexed intersections can be taken in either order. -/
theorem iInter_comm {I J : Type v} (F : I → J → Set X) :
    (⋂ i, ⋂ j, F i j) = (⋂ j, ⋂ i, F i j) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro x_mem_inter
    rw [mem_iInter_iff]
    intro j
    rw [mem_iInter_iff]
    intro i
    rw [mem_iInter_iff] at x_mem_inter
    have x_mem_inter_over_j := x_mem_inter i
    rw [mem_iInter_iff] at x_mem_inter_over_j
    have x_mem_Fij := x_mem_inter_over_j j
    exact x_mem_Fij
  . --
    intro x_mem_inter
    rw [mem_iInter_iff]
    intro i
    rw [mem_iInter_iff]
    intro j
    rw [mem_iInter_iff] at x_mem_inter
    have x_mem_inter_over_i := x_mem_inter j
    rw [mem_iInter_iff] at x_mem_inter_over_i
    have x_mem_Fij := x_mem_inter_over_i i
    exact x_mem_Fij

/-- A union of intersections lies in the intersection of the unions. The
reverse inclusion fails in general. -/
theorem iUnion_iInter_subset {I J : Type v} (F : I → J → Set X) :
    (⋃ i, ⋂ j, F i j) ⊆ (⋂ j, ⋃ i, F i j) := by
  intro x
  intro x_mem_union
  rw [mem_iUnion_iff] at x_mem_union
  obtain ⟨i, x_mem_inter_over_j⟩ := x_mem_union
  rw [mem_iInter_iff] at x_mem_inter_over_j

  rw [mem_iInter_iff]
  intro j
  rw [mem_iUnion_iff]
  have x_mem_Fij := x_mem_inter_over_j j
  refine ⟨i, x_mem_Fij⟩

end Set

/-! ## Unions and intersections by namespace

Use the notation in these statements so that `rw` matches it directly.
Each name refers back to the corresponding set theorem above.
-/

namespace Collection

theorem subset_unionAll [SetModel (Set X)] {C : Collection X} {S : Set X} (hS : S ∈ C) :
    S ⊆ ⋃₀ C := by
  exact Set.subset_sUnion hS

theorem unionAll_subset_iff [SetModel (Set X)] {C : Collection X} {T : Set X} :
    ⋃₀ C ⊆ T ↔ ∀ S, S ∈ C → S ⊆ T := by
  exact Set.sUnion_subset_iff

theorem interAll_subset [SetModel (Set X)] {C : Collection X} {S : Set X} (hS : S ∈ C) :
    ⋂₀ C ⊆ S := by
  exact Set.sInter_subset hS

theorem subset_interAll_iff [SetModel (Set X)] {C : Collection X} {T : Set X} :
    T ⊆ ⋂₀ C ↔ ∀ S, S ∈ C → T ⊆ S := by
  exact Set.subset_sInter_iff

theorem unionAll_mono [SetModel (Set X)] {C D : Collection X} (hCD : C ⊆ D) :
    ⋃₀ C ⊆ ⋃₀ D := by
  exact Set.sUnion_mono hCD

theorem interAll_anti [SetModel (Set X)] {C D : Collection X} (hCD : C ⊆ D) :
    ⋂₀ D ⊆ ⋂₀ C := by
  exact Set.sInter_anti hCD

theorem unionAll_empty [SetModel (Set X)] : ⋃₀ (∅ : Collection X) = ∅ := by
  exact Set.sUnion_empty

theorem interAll_empty [SetModel (Set X)] : ⋂₀ (∅ : Collection X) = Set.univ := by
  exact Set.sInter_empty

theorem interAll_pair [SetModel (Set X)] (S T : Set X) : ⋂₀ ({S, T} : Collection X) = S ∩ T := by
  exact Set.sInter_pair S T

theorem unionAll_union [SetModel (Set X)] (C D : Collection X) :
    ⋃₀ (C ∪ D) = ⋃₀ C ∪ ⋃₀ D := by
  exact Set.sUnion_union C D

theorem interAll_union [SetModel (Set X)] (C D : Collection X) :
    ⋂₀ (C ∪ D) = ⋂₀ C ∩ ⋂₀ D := by
  exact Set.sInter_union C D

end Collection

namespace Family

theorem subset_unionAll {I : Type v} (F : Family I X) (i : I) :
    F i ⊆ (⋃ j, F j) := by
  exact Set.subset_iUnion F i

theorem unionAll_subset_iff {I : Type v} {F : Family I X} {T : Set X} :
    (⋃ i, F i) ⊆ T ↔ ∀ i, F i ⊆ T := by
  exact Set.iUnion_subset_iff

theorem interAll_subset {I : Type v} (F : Family I X) (i : I) :
    (⋂ j, F j) ⊆ F i := by
  exact Set.iInter_subset F i

theorem subset_interAll_iff {I : Type v} {F : Family I X} {S : Set X} :
    S ⊆ (⋂ i, F i) ↔ ∀ i, S ⊆ F i := by
  exact Set.subset_iInter_iff

theorem unionAll_mono {I : Type v} {F G : Family I X} (hFG : F ⊆ G) :
    (⋃ i, F i) ⊆ (⋃ i, G i) := by
  exact Set.iUnion_mono hFG

theorem interAll_mono {I : Type v} {F G : Family I X} (hFG : F ⊆ G) :
    (⋂ i, F i) ⊆ (⋂ i, G i) := by
  exact Set.iInter_mono hFG

theorem compl_unionAll {I : Type v} (F : Family I X) :
    (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by
  exact Set.compl_iUnion F

theorem compl_interAll {I : Type v} (F : Family I X) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by
  exact Set.compl_iInter F

theorem unionAll_range [SetModel (Set X)] {I : Type v} (F : Family I X) :
    ⋃₀ (Family.range F) = (⋃ i, F i) := by
  exact Set.sUnion_range F

theorem interAll_range [SetModel (Set X)] {I : Type v} (F : Family I X) :
    ⋂₀ (Family.range F) = (⋂ i, F i) := by
  exact Set.sInter_range F

end Family

end Aim
