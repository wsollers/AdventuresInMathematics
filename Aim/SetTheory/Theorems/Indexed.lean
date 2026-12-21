import Aim.SetTheory.Theorems.Complement
import Aim.SetTheory.Family

/-!
# Arbitrary unions and intersections

Statements are exercises for the learner, ordered by dependency. A family is
written `F : Family I X` and a collection `C : Collection X`. The membership
lemmas for `⋃`, `⋂`, `⋃₀` and `⋂₀` are in `Theorems/Membership.lean`.
-/

namespace Aim

universe u v

namespace Set

/-- Every member lies in the indexed union. -/
theorem subset_iUnion {X : Type u} {I : Type v} (F : Family I X) (i : I) :
    F i ⊆ (⋃ j, F j) := by
  rw [Set.subset_def]
  intro x hxF
  rw [mem_iUnion_iff]
  refine ⟨i, ?_⟩
  exact hxF

/-- An indexed union lies in a set exactly when every member does. -/
theorem iUnion_subset_iff {X : Type u} {I : Type v} {F : Family I X} {T : Set X} :
    (⋃ i, F i) ⊆ T ↔ ∀ i, F i ⊆ T := by
  constructor
  . --
    intro hUT
    intro i
    rw [Set.subset_def]
    intro x
    intro xF
    rw [Set.subset_def] at hUT
    have gg := (hUT x)
    rw [mem_iUnion_iff] at gg
    exact gg ⟨i, xF⟩
  . --
    intro hall
    rw [Set.subset_def]
    intro x hx
    rw [mem_iUnion_iff] at hx
    obtain ⟨i, hxF⟩ := hx
    have hFT := hall i
    exact hFT hxF

/-- The indexed intersection lies in each member. -/
theorem iInter_subset {X : Type u} {I : Type v} (F : Family I X) (i : I) :
    (⋂ j, F j) ⊆ F i := by
  rw [subset_def]
  intro x hxJ
  rw [mem_iInter_iff] at hxJ
  have hF := hxJ i
  exact hF

/-- A set lies in an indexed intersection exactly when it lies in each member. -/
theorem subset_iInter_iff {X : Type u} {I : Type v} {F : Family I X} {S : Set X} :
    S ⊆ (⋂ i, F i) ↔ ∀ i, S ⊆ F i := by
  constructor
  . --
    intro hSF
    intro i
    rw [Set.subset_def]
    intro x hxS
    rw [Set.subset_def] at hSF
    have gg := hSF x hxS
    rw [mem_iInter_iff] at gg
    have hh := gg i
    exact hh
  . --
    intro hSF
    rw [Set.subset_def]
    intro x hxS
    rw [mem_iInter_iff]
    intro i
    have gg := hSF i
    rw [Set.subset_def] at gg
    exact gg x hxS


/-- Indexed union preserves pointwise inclusion. -/
theorem iUnion_mono {X : Type u} {I : Type v} {F G : Family I X} (hFG : ∀ i, F i ⊆ G i) :
    (⋃ i, F i) ⊆ (⋃ i, G i) := by
  rw [Set.subset_def]
  intro x hxF
  rw [mem_iUnion_iff] at hxF
  rw [mem_iUnion_iff]
  obtain ⟨fI, hxF⟩ := hxF
  refine ⟨fI, ?_⟩
  have f := hFG fI
  rw [subset_def] at f
  have fg := (f x) hxF
  exact fg

/-- Indexed intersection preserves pointwise inclusion. -/
theorem iInter_mono {X : Type u} {I : Type v} {F G : Family I X} (hFG : ∀ i, F i ⊆ G i) :
    (⋂ i, F i) ⊆ (⋂ i, G i) := by
  rw [Set.subset_def]
  intro x hxF
  rw [mem_iInter_iff]
  intro i
  rw [mem_iInter_iff] at hxF
  have hxFI := hxF i
  have gg := hFG i
  rw [Set.subset_def] at gg
  have gg := gg x hxFI
  exact gg

/-- A union over an empty index type is empty. -/
theorem iUnion_eq_empty_of_isEmpty {X : Type u} {I : Type v} (F : Family I X) (hI : ∀ i : I, False) :
    (⋃ i, F i) = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxF
    rw [mem_iUnion_iff] at hxF
    obtain ⟨i, _⟩ := hxF
    exact False.elim (hI i)
  . --
    intro hx0
    contradiction -- x / hx0 having a witness and the witness being an element of 0


/-- An intersection over an empty index type is universal. -/
theorem iInter_eq_univ_of_isEmpty {X : Type u} {I : Type v} (F : Family I X) (hI : ∀ i : I, False) :
    (⋂ i, F i) = univ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxFI
    trivial
  . --
    intro x
    rw [mem_iInter_iff]
    intro i
    have hcontra := hI i
    contradiction

/-- Intersection distributes over arbitrary union. -/
theorem inter_iUnion {X : Type u} {I : Type v} (S : Set X) (F : Family I X) :
    S ∩ (⋃ i, F i) = (⋃ i, S ∩ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hSUF
    rw [mem_inter_iff] at hSUF
    obtain ⟨hxS, hxUF⟩ := hSUF
    rw [mem_iUnion_iff] at hxUF
    obtain ⟨i, hxF⟩ := hxUF
    rw [mem_iUnion_iff]
    refine ⟨i, ?_⟩
    have hans := And.intro hxS hxF
    exact hans -- omfg lost too many brain cells trying to remember this identity
  . --
    intro hxSIF
    rw [mem_iUnion_iff] at hxSIF
    obtain ⟨i, hxSF⟩ := hxSIF
    rw [mem_inter_iff] at hxSF
    obtain ⟨hxS, hxF⟩ := hxSF
    rw [mem_inter_iff]
    constructor
    . --
      exact hxS
    . --
      rw [mem_iUnion_iff]
      refine ⟨i, ?_⟩
      exact hxF

/-- Union distributes over arbitrary intersection (classical). -/
theorem union_iInter {X : Type u} {I : Type v} (S : Set X) (F : Family I X) :
    S ∪ (⋂ i, F i) = (⋂ i, S ∪ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hSUF
    rw [mem_union_iff] at hSUF
    rw [mem_iInter_iff]
    intro i
    rw [Set.mem_union_iff]
    rcases hSUF with xS | xF
    . --
      left
      exact xS
    . --
      rw [mem_iInter_iff] at xF
      have gg := xF i
      right
      exact gg
  . --
    intro hxSF
    rw [mem_union_iff]
    by_cases hxS : x ∈ S
    .
      left
      exact hxS
    .
      right
      rw [mem_iInter_iff]
      intro i
      rw [mem_iInter_iff] at hxSF
      have gg := hxSF i
      rw [Set.mem_union_iff] at gg
      rcases gg with hL | hR
      . contradiction
      . exact hR


/-- Indexed De Morgan: complement of a union is the intersection of complements. -/
theorem compl_iUnion {X : Type u} {I : Type v} (F : Family I X) :
    (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxC
    rw [mem_iInter_iff]
    intro i
    rw [mem_compl_iff]
    rw [mem_compl_iff] at hxC
    rw [mem_iUnion_iff] at hxC
    intro hx -- ¬ allows you to intro
    exact hxC ⟨i, hx⟩ --pass in the pair to gen the contra
  . --
    intro hIF
    rw [mem_compl_iff]
    rw [mem_iInter_iff] at hIF
    intro hxUI
    rw [mem_iUnion_iff] at hxUI
    obtain ⟨i, hi⟩ := hxUI
    have gg := hIF i
    contradiction

/-- Indexed De Morgan: complement of an intersection is the union of complements (classical). -/
theorem compl_iInter {X : Type u} {I : Type v} (F : Family I X) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxInComplement
    rw [Set.mem_iUnion_iff]
    rw [mem_compl_iff] at hxInComplement
    rw [mem_iInter_iff] at hxInComplement
    exact Classical.not_forall.mp hxInComplement
  . --
    intro hxIF
    rw [mem_compl_iff]
    intro xIF
    rw [mem_iUnion_iff] at hxIF
    obtain ⟨i, xIFC⟩ := hxIF
    rw [mem_compl_iff] at xIFC
    rw [mem_iInter_iff] at xIF
    have gg := xIF i
    contradiction

/-- Every member of a collection lies in its union. -/
theorem subset_sUnion {X : Type u} {C : Collection X} {S : Set X} (hS : S ∈ C) :
    S ⊆ ⋃₀ C := by
  rw [subset_def]
  intro x hx
  rw [mem_sUnion_iff]
  exact ⟨S, hS, hx⟩

/-- A collection union lies in a set exactly when every member does. -/
theorem sUnion_subset_iff {X : Type u} {C : Collection X} {T : Set X} :
    ⋃₀ C ⊆ T ↔ ∀ S, S ∈ C → S ⊆ T := by
  constructor
  . -- (⇒) a member lies in the union, and the union lies in T
    intro hCT S hS
    have hSC := subset_sUnion hS
    exact subset_trans hSC hCT
  . -- (⇐) an element of the union is in some member, and that member lies in T
    intro hall
    rw [subset_def]
    intro x hx
    rw [mem_sUnion_iff] at hx
    obtain ⟨S, hS, hxS⟩ := hx
    have hST := hall S hS
    exact mem_of_mem_of_subset hxS hST

/-- A collection intersection lies in each member. -/
theorem sInter_subset {X : Type u} {C : Collection X} {S : Set X} (hS : S ∈ C) :
    ⋂₀ C ⊆ S := by
  rw [subset_def]
  intro x hx
  rw [mem_sInter_iff] at hx
  exact hx S hS

/-- A set lies in a collection intersection exactly when it lies in every member. -/
theorem subset_sInter_iff {X : Type u} {C : Collection X} {S : Set X} :
    S ⊆ ⋂₀ C ↔ ∀ T, T ∈ C → S ⊆ T := by
  constructor
  . -- (⇒) S lies in the intersection, and the intersection lies in each member
    intro hSC T hT
    have hCT := sInter_subset hT
    exact subset_trans hSC hCT
  . -- (⇐) an element of S is in every member, because S lies in every member
    intro hall
    rw [subset_def]
    intro x hx
    rw [mem_sInter_iff]
    intro T hT
    have hST := hall T hT
    exact mem_of_mem_of_subset hx hST

/-- Adding sets enlarges their union. -/
theorem sUnion_mono {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    ⋃₀ C ⊆ ⋃₀ D := by
  rw [sUnion_subset_iff]
  intro S hS
  have hSD := mem_of_subset_of_mem hCD hS
  exact subset_sUnion hSD

/-- Adding sets shrinks their intersection. -/
theorem sInter_anti {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    ⋂₀ D ⊆ ⋂₀ C := by
  rw [subset_sInter_iff]
  intro S hS
  have hSD := mem_of_subset_of_mem hCD hS
  exact sInter_subset hSD

/-- The union of the empty collection is empty. -/
theorem sUnion_empty {X : Type u}  :
    ⋃₀ (∅ : Collection X) = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxU0
    rw [mem_sUnion_iff] at hxU0
    obtain ⟨hSX, hh⟩ := hxU0
    have gg := hh.left
    contradiction
  . --
    intro hx0
    rw [mem_sUnion_iff]
    contradiction -- ∃ S, S ∈ 0

/-- The intersection of the empty collection is universal. -/
theorem sInter_empty {X : Type u}  :
    ⋂₀ (∅ : Collection X) = univ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx0
    trivial -- x in univ guaranteed
  . --
    intro hxU
    rw [mem_sInter_iff]
    intro S hS0
    contradiction

/-- The intersection of the collection whose members are `S` and `T` is
`S ∩ T`. -/
theorem sInter_pair {X : Type u} (S T : Set X) :
    ⋂₀ ({S, T} : Collection X) = S ∩ T := by
  apply Set.ext
  intro x
  constructor
  . --
    intro xIn
    rw [mem_sInter_iff] at xIn
    have hs := xIn S
    have ht := xIn T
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
      trivial
  . --
    intro hxST
    rw [mem_sInter_iff]
    rw [mem_inter_iff] at hxST
    intro hS
    intro hhS
    rw [mem_insert_iff] at hhS
    rcases hhS with lhs | rhs
    . --
      rw [lhs]
      exact hxST.1
    . --
      rw [rhs]
      exact hxST.2


/-- Forgetting the indices preserves the union. -/
theorem sUnion_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋃₀ (Family.range F) = (⋃ i, F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro xRan
    rw [mem_sUnion_iff] at xRan
    rw [mem_iUnion_iff]
    obtain ⟨xS, hRanE⟩ := xRan
    obtain ⟨xRan, xE⟩ := hRanE
    rw [Family.mem_range_iff] at xRan
    obtain ⟨i, fI⟩ := xRan
    refine ⟨i, ?_⟩
    rw [fI]
    exact xE
  . --
    intro xUF
    rw [mem_sUnion_iff]
    rw [mem_iUnion_iff] at xUF
    obtain ⟨i, hI⟩ := xUF
    refine ⟨F i, ?_, ?_⟩
    . -- F i ∈ Family.range F
      rw [Family.mem_range_iff]
      exact ⟨i, rfl⟩ -- F i_1 = F i -> use rfl
    . -- x ∈ F i
      exact hI

/-- Forgetting the indices preserves the intersection. -/
theorem sInter_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋂₀ (Family.range F) = (⋂ i, F i) := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) x belongs to every indexed set
    intro xIF
    rw [mem_sInter_iff] at xIF
    rw [mem_iInter_iff]
    intro i
    apply xIF (F i)
    rw [Family.mem_range_iff]
    exact ⟨i, rfl⟩
  . -- (⇐) x belongs to every set in the range
    intro xiFi
    rw [mem_sInter_iff]
    intro S hSF
    rw [Family.mem_range_iff] at hSF
    obtain ⟨i, fiS⟩ := hSF
    rw [mem_iInter_iff] at xiFi
    rw [← fiS]
    exact xiFi i

-- ## Two collections (Enderton, chapter 2, exercises 21 and 22, p. 32)

/-- The union of two collections taken together is the union of their unions. -/
theorem sUnion_union {X : Type u} (C D : Collection X) :
    ⋃₀ (C ∪ D) = ⋃₀ C ∪ ⋃₀ D := by
  apply Set.ext
  intro x
  constructor
  . --
    intro xCuD
    rw [mem_sUnion_iff] at xCuD
    obtain ⟨hS, hSU⟩ := xCuD
    rw [Collection.mem_union_iff] at hSU
    rw [Set.mem_union_iff]
    rcases hSU.1 with lhs | rhs
    .
      left
      rw [mem_sUnion_iff]
      refine ⟨hS, lhs, hSU.2⟩
    .
      right
      rw [mem_sUnion_iff]
      refine ⟨hS, rhs, hSU.2⟩
  . --
    intro xUCuUD
    rw [mem_sUnion_iff]
    rw [mem_union_iff] at xUCuUD
    rcases xUCuUD with hC | hD
    . --
      rw [mem_sUnion_iff] at hC
      obtain ⟨S, hSC, hxS⟩ := hC
      refine ⟨S, ?_, hxS⟩
      rw [Collection.mem_union_iff]
      left
      exact hSC
    . --
      rw [mem_sUnion_iff] at hD
      obtain ⟨S, hSD, hxS⟩ := hD
      refine ⟨S, ?_, hxS⟩
      rw [Collection.mem_union_iff]
      right
      exact hSD

/-- The intersection of two collections taken together is the intersection of
their intersections. -/
theorem sInter_union {X : Type u} (C D : Collection X) :
    ⋂₀ (C ∪ D) = ⋂₀ C ∩ ⋂₀ D := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxCD
    rw [mem_sInter_iff] at hxCD
    rw [mem_inter_iff]
    constructor
    . --
      rw [mem_sInter_iff]
      intro S hSC
      have gg := hxCD S
      rw [mem_union_iff] at gg
      apply gg
      left
      exact hSC
    . --
      rw [mem_sInter_iff]
      intro S hSD
      have gg := hxCD S
      apply gg
      rw [mem_union_iff]
      right
      exact hSD
  . --
    intro hCiD
    rw [mem_sInter_iff]
    intro S hSCUD
    rw [mem_inter_iff] at hCiD
    rw [mem_sInter_iff] at hCiD
    rw [mem_sInter_iff] at hCiD
    have lhs := hCiD.1 S
    have rhs := hCiD.2 S
    rw [mem_union_iff] at hSCUD
    rcases hSCUD with left | right
    . --
      exact (lhs left)
    . --
      exact (rhs right)

-- ## Two indices

/-- Two indexed unions can be taken in either order. -/
theorem iUnion_comm {X : Type u} {I J : Type v} (F : I → J → Set X) :
    (⋃ i, ⋃ j, F i j) = (⋃ j, ⋃ i, F i j) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hU
    rw [mem_iUnion_iff] at hU
    obtain ⟨i, hJF⟩ := hU
    rw [mem_iUnion_iff] at hJF
    obtain ⟨j, hF⟩ := hJF
    rw [mem_iUnion_iff]
    refine ⟨j, ?_⟩
    rw [mem_iUnion_iff]
    refine ⟨i, ?_⟩
    exact hF
  . --
    intro hU
    rw [mem_iUnion_iff] at hU
    obtain ⟨j, hIF⟩ := hU
    rw [mem_iUnion_iff] at hIF
    obtain ⟨i, hF⟩ := hIF
    rw [mem_iUnion_iff]
    refine ⟨i, ?_⟩
    rw [mem_iUnion_iff]
    refine ⟨j, ?_⟩
    exact hF

/-- Two indexed intersections can be taken in either order. -/
theorem iInter_comm {X : Type u} {I J : Type v} (F : I → J → Set X) :
    (⋂ i, ⋂ j, F i j) = (⋂ j, ⋂ i, F i j) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hU
    rw [mem_iInter_iff]
    intro j
    rw [mem_iInter_iff]
    intro i
    rw [mem_iInter_iff] at hU
    have hU := hU i
    rw [mem_iInter_iff] at hU
    have hU := hU j
    exact hU
  . --
    intro hU
    rw [mem_iInter_iff]
    intro j
    rw [mem_iInter_iff]
    intro i
    rw [mem_iInter_iff] at hU
    have hU := hU i
    rw [mem_iInter_iff] at hU
    have hU := hU j
    exact hU

/-- A union of intersections lies in the intersection of the unions. The
reverse inclusion fails in general. -/
theorem iUnion_iInter_subset {X : Type u} {I J : Type v} (F : I → J → Set X) :
    (⋃ i, ⋂ j, F i j) ⊆ (⋂ j, ⋃ i, F i j) := by
  intro x
  intro h
  rw [mem_iUnion_iff] at h
  obtain ⟨i, hJ⟩ := h
  rw [mem_iInter_iff] at hJ

  rw [mem_iInter_iff]
  intro j
  rw [mem_iUnion_iff]
  have gg := hJ j
  refine ⟨i, gg⟩

end Set

/-! ## Unions and intersections by namespace

Use the notation in these statements so that `rw` matches it directly.
Each name refers back to the corresponding set theorem above.
-/

namespace Collection

theorem subset_unionAll {X : Type u} {C : Collection X} {S : Set X} (hS : S ∈ C) :
    S ⊆ ⋃₀ C := by
  exact Set.subset_sUnion hS

theorem unionAll_subset_iff {X : Type u} {C : Collection X} {T : Set X} :
    ⋃₀ C ⊆ T ↔ ∀ S, S ∈ C → S ⊆ T := by
  exact Set.sUnion_subset_iff

theorem interAll_subset {X : Type u} {C : Collection X} {S : Set X} (hS : S ∈ C) :
    ⋂₀ C ⊆ S := by
  exact Set.sInter_subset hS

theorem subset_interAll_iff {X : Type u} {C : Collection X} {T : Set X} :
    T ⊆ ⋂₀ C ↔ ∀ S, S ∈ C → T ⊆ S := by
  exact Set.subset_sInter_iff

theorem unionAll_mono {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    ⋃₀ C ⊆ ⋃₀ D := by
  exact Set.sUnion_mono hCD

theorem interAll_anti {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    ⋂₀ D ⊆ ⋂₀ C := by
  exact Set.sInter_anti hCD

theorem unionAll_empty {X : Type u} : ⋃₀ (∅ : Collection X) = ∅ := by
  exact Set.sUnion_empty

theorem interAll_empty {X : Type u} : ⋂₀ (∅ : Collection X) = Set.univ := by
  exact Set.sInter_empty

theorem interAll_pair {X : Type u} (S T : Set X) : ⋂₀ ({S, T} : Collection X) = S ∩ T := by
  exact Set.sInter_pair S T

theorem unionAll_union {X : Type u} (C D : Collection X) :
    ⋃₀ (C ∪ D) = ⋃₀ C ∪ ⋃₀ D := by
  exact Set.sUnion_union C D

theorem interAll_union {X : Type u} (C D : Collection X) :
    ⋂₀ (C ∪ D) = ⋂₀ C ∩ ⋂₀ D := by
  exact Set.sInter_union C D

end Collection

namespace Family

theorem subset_unionAll {X : Type u} {I : Type v} (F : Family I X) (i : I) :
    F i ⊆ (⋃ j, F j) := by
  exact Set.subset_iUnion F i

theorem unionAll_subset_iff {X : Type u} {I : Type v} {F : Family I X} {T : Set X} :
    (⋃ i, F i) ⊆ T ↔ ∀ i, F i ⊆ T := by
  exact Set.iUnion_subset_iff

theorem interAll_subset {X : Type u} {I : Type v} (F : Family I X) (i : I) :
    (⋂ j, F j) ⊆ F i := by
  exact Set.iInter_subset F i

theorem subset_interAll_iff {X : Type u} {I : Type v} {F : Family I X} {S : Set X} :
    S ⊆ (⋂ i, F i) ↔ ∀ i, S ⊆ F i := by
  exact Set.subset_iInter_iff

theorem unionAll_mono {X : Type u} {I : Type v} {F G : Family I X} (hFG : F ⊆ G) :
    (⋃ i, F i) ⊆ (⋃ i, G i) := by
  exact Set.iUnion_mono hFG

theorem interAll_mono {X : Type u} {I : Type v} {F G : Family I X} (hFG : F ⊆ G) :
    (⋂ i, F i) ⊆ (⋂ i, G i) := by
  exact Set.iInter_mono hFG

theorem compl_unionAll {X : Type u} {I : Type v} (F : Family I X) :
    (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by
  exact Set.compl_iUnion F

theorem compl_interAll {X : Type u} {I : Type v} (F : Family I X) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by
  exact Set.compl_iInter F

theorem unionAll_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋃₀ (Family.range F) = (⋃ i, F i) := by
  exact Set.sUnion_range F

theorem interAll_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋂₀ (Family.range F) = (⋂ i, F i) := by
  exact Set.sInter_range F

end Family

end Aim
