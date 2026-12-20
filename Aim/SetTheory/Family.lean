import Aim.SetTheory.Collection

/-!
# Families

An indexed family assigns a set to each index. Pointwise operations keep
the indices. The operations `unionAll` and `interAll` combine the sets across
indices, and `range` collects the sets that occur. Further laws of these
operations are in `Theorems/Indexed.lean`.
-/

namespace Aim

universe u v w

/-- An `I`-indexed family of subsets of `X`. -/
def Family (I : Type v) (X : Type u) : Type (max u v) :=
  I → Aim.Set X

namespace Family

/-- Two families are equal when they agree at every index. -/
theorem ext {I : Type v} {X : Type u} {F G : Family I X}
    (h : ∀ i, F i = G i) : F = G := by
  funext i
  exact h i

/-- The family containing the empty set at every index. -/
instance {I : Type v} {X : Type u} : EmptyCollection (Family I X) :=
  ⟨fun _ => ∅⟩

/-- Pointwise inclusion of indexed families. -/
protected def Subset {I : Type v} {X : Type u}
    (F G : Family I X) : Prop :=
  ∀ i, F i ⊆ G i

instance {I : Type v} {X : Type u} : HasSubset (Family I X) :=
  ⟨Family.Subset⟩

/-- Pointwise union of indexed families. -/
protected def union {I : Type v} {X : Type u}
    (F G : Family I X) : Family I X :=
  fun i => F i ∪ G i

instance {I : Type v} {X : Type u} : Union (Family I X) :=
  ⟨Family.union⟩

/-- Pointwise intersection of indexed families. -/
protected def inter {I : Type v} {X : Type u}
    (F G : Family I X) : Family I X :=
  fun i => F i ∩ G i

instance {I : Type v} {X : Type u} : Inter (Family I X) :=
  ⟨Family.inter⟩

/-- Pointwise difference of indexed families. -/
protected def diff {I : Type v} {X : Type u}
    (F G : Family I X) : Family I X :=
  fun i => F i \ G i

instance {I : Type v} {X : Type u} : SDiff (Family I X) :=
  ⟨Family.diff⟩

/-- The family containing the universal set at every index. -/
def univ {I : Type v} {X : Type u} : Family I X :=
  fun _ => Aim.Set.univ

/-- Pointwise complement of an indexed family. -/
def compl {I : Type v} {X : Type u} (F : Family I X) : Family I X :=
  fun i => (F i)ᶜ

/-- Symmetric difference at each index. -/
def symmDiff {X : Type u} {I : Type v} (F G : Family I X) : Family I X :=
  fun i => F i ∆ G i

/-- Forget the indices and retain the sets occurring in a family. -/
def range {I : Type v} {X : Type u}
    (F : Family I X) : Aim.Collection X :=
  {S | ∃ i, F i = S}

/-- A set belongs to the range of a family exactly when it occurs at some index. -/
theorem mem_range_iff {X : Type u} {I : Type v}
    {F : Family I X} {S : Set X} :
    S ∈ Family.range F ↔ ∃ i, F i = S := by
  sorry

/-- The union of all sets in an indexed family: readable name for `⋃ i, F i`. -/
abbrev unionAll {I : Type v} {X : Type u} (F : Family I X) : Aim.Set X :=
  ⋃ i, F i

/-- The intersection of all sets in an indexed family: readable name for `⋂ i, F i`. -/
abbrev interAll {I : Type v} {X : Type u} (F : Family I X) : Aim.Set X :=
  ⋂ i, F i

-- ## Membership at one index

theorem notMem_empty {X : Type u} {I : Type v} {i : I} {x : X} :
    x ∉ (∅ : Family I X) i := by
  exact Set.notMem_empty

theorem mem_univ {X : Type u} {I : Type v} {i : I} {x : X} :
    x ∈ univ (X := X) i := by
  exact Set.mem_univ

theorem mem_union_iff {X : Type u} {I : Type v} {F G : Family I X} {i : I} {x : X} :
    x ∈ (F ∪ G) i ↔ x ∈ F i ∨ x ∈ G i := by
  exact Set.mem_union_iff

theorem mem_inter_iff {X : Type u} {I : Type v} {F G : Family I X} {i : I} {x : X} :
    x ∈ (F ∩ G) i ↔ x ∈ F i ∧ x ∈ G i := by
  exact Set.mem_inter_iff

theorem mem_sdiff_iff {X : Type u} {I : Type v} {F G : Family I X} {i : I} {x : X} :
    x ∈ (F \ G) i ↔ x ∈ F i ∧ x ∉ G i := by
  exact Set.mem_sdiff_iff

theorem mem_symmDiff_iff {X : Type u} {I : Type v} {F G : Family I X} {i : I} {x : X} :
    x ∈ symmDiff F G i ↔ (x ∈ F i ∧ x ∉ G i) ∨ (x ∈ G i ∧ x ∉ F i) := by
  exact Set.mem_symmDiff_iff

theorem mem_compl_iff {X : Type u} {I : Type v} {F : Family I X} {i : I} {x : X} :
    x ∈ compl F i ↔ x ∉ F i := by
  exact Set.mem_compl_iff

-- ## Membership across indices

/-- The element belongs to the set at some index. -/
theorem mem_unionAll_iff {X : Type u} {I : Type v} {F : Family I X} {x : X} :
    x ∈ (⋃ i, F i) ↔ ∃ i, x ∈ F i := by
  exact Set.mem_iUnion_iff

/-- The element belongs to the set at every index. -/
theorem mem_interAll_iff {X : Type u} {I : Type v} {F : Family I X} {x : X} :
    x ∈ (⋂ i, F i) ↔ ∀ i, x ∈ F i := by
  exact Set.mem_iInter_iff

theorem mem_biUnion_iff {X : Type u} {I : Type v} {F : Family I X} {J : Set I} {x : X} :
    x ∈ (⋃ i ∈ J, F i) ↔ ∃ i, i ∈ J ∧ x ∈ F i := by
  exact Set.mem_biUnion_iff

theorem mem_biInter_iff {X : Type u} {I : Type v} {F : Family I X} {J : Set I} {x : X} :
    x ∈ (⋂ i ∈ J, F i) ↔ ∀ i, i ∈ J → x ∈ F i := by
  exact Set.mem_biInter_iff

-- ## Reindexing

/-- The new index j selects the old index f j. Indices can repeat or be omitted. -/
def reindex {X : Type u} {I : Type v} {J : Type w} (F : Family I X) (f : J → I) :
    Family J X :=
  fun j => F (f j)

theorem reindex_apply {X : Type u} {I : Type v} {J : Type w}
    (F : Family I X) (f : J → I) (j : J) : F.reindex f j = F (f j) := by
  rfl

theorem mem_range_reindex_iff {X : Type u} {I : Type v} {J : Type w}
    {F : Family I X} {f : J → I} {S : Set X} :
    S ∈ (F.reindex f).range ↔ ∃ j, F (f j) = S := by
  exact mem_range_iff (F := F.reindex f)

theorem mem_unionAll_reindex_iff {X : Type u} {I : Type v} {J : Type w}
    {F : Family I X} {f : J → I} {x : X} :
    x ∈ (F.reindex f).unionAll ↔ ∃ j, x ∈ F (f j) := by
  exact mem_unionAll_iff (F := F.reindex f)

theorem mem_interAll_reindex_iff {X : Type u} {I : Type v} {J : Type w}
    {F : Family I X} {f : J → I} {x : X} :
    x ∈ (F.reindex f).interAll ↔ ∀ j, x ∈ F (f j) := by
  exact mem_interAll_iff (F := F.reindex f)

-- ## Pointwise inclusion

theorem subset_def {X : Type u} {I : Type v} {F G : Family I X} :
    F ⊆ G ↔ ∀ i, F i ⊆ G i := by
  exact Iff.rfl

theorem mem_of_subset_of_mem {X : Type u} {I : Type v} {F G : Family I X}
    {i : I} {x : X} (hFG : F ⊆ G) (hx : x ∈ F i) : x ∈ G i := by
  exact Set.mem_of_subset_of_mem (hFG i) hx

theorem mem_of_mem_of_subset {X : Type u} {I : Type v} {F G : Family I X}
    {i : I} {x : X} (hx : x ∈ F i) (hFG : F ⊆ G) : x ∈ G i := by
  exact Set.mem_of_mem_of_subset hx (hFG i)

theorem subset_refl {X : Type u} {I : Type v} (F : Family I X) : F ⊆ F := by
  exact fun i => Set.subset_refl (F i)

theorem subset_trans {X : Type u} {I : Type v} {F G H : Family I X} (hFG : F ⊆ G) (hGH : G ⊆ H) :
    F ⊆ H := by
  exact fun i => Set.subset_trans (hFG i) (hGH i)

theorem subset_antisymm {X : Type u} {I : Type v} {F G : Family I X} (hFG : F ⊆ G) (hGF : G ⊆ F) :
    F = G := by
  exact ext fun i => Set.subset_antisymm (hFG i) (hGF i)

theorem empty_subset {X : Type u} {I : Type v} (F : Family I X) : (∅ : Family I X) ⊆ F := by
  exact fun i => Set.empty_subset (F i)

theorem subset_univ {X : Type u} {I : Type v} (F : Family I X) : F ⊆ univ := by
  exact fun i => Set.subset_univ (F i)

theorem subset_union_left {X : Type u} {I : Type v} (F G : Family I X) : F ⊆ F ∪ G := by
  exact fun i => Set.subset_union_left (F i) (G i)

theorem subset_union_right {X : Type u} {I : Type v} (F G : Family I X) : G ⊆ F ∪ G := by
  exact fun i => Set.subset_union_right (F i) (G i)

theorem inter_subset_left {X : Type u} {I : Type v} (F G : Family I X) : F ∩ G ⊆ F := by
  exact fun i => Set.inter_subset_left (F i) (G i)

theorem inter_subset_right {X : Type u} {I : Type v} (F G : Family I X) : F ∩ G ⊆ G := by
  exact fun i => Set.inter_subset_right (F i) (G i)

theorem union_mono {X : Type u} {I : Type v} {F G H K : Family I X} (hFH : F ⊆ H) (hGK : G ⊆ K) :
    F ∪ G ⊆ H ∪ K := by
  exact fun i => Set.union_mono (hFH i) (hGK i)

theorem inter_mono {X : Type u} {I : Type v} {F G H K : Family I X} (hFH : F ⊆ H) (hGK : G ⊆ K) :
    F ∩ G ⊆ H ∩ K := by
  exact fun i => Set.inter_mono (hFH i) (hGK i)

theorem compl_subset_compl {X : Type u} {I : Type v} {F G : Family I X} (hFG : F ⊆ G) :
    compl G ⊆ compl F := by
  exact fun i => Set.compl_subset_compl (hFG i)

theorem sdiff_subset {X : Type u} {I : Type v} (F G : Family I X) : F \ G ⊆ F := by
  exact fun i => Set.sdiff_subset (F i) (G i)

theorem sdiff_mono {X : Type u} {I : Type v} {F G H K : Family I X} (hFH : F ⊆ H) (hKG : K ⊆ G) :
    F \ G ⊆ H \ K := by
  exact fun i => Set.sdiff_mono (hFH i) (hKG i)

-- ## Pointwise set laws

theorem union_comm {X : Type u} {I : Type v} (F G : Family I X) : F ∪ G = G ∪ F := by
  exact ext fun i => Set.union_comm (F i) (G i)

theorem inter_comm {X : Type u} {I : Type v} (F G : Family I X) : F ∩ G = G ∩ F := by
  exact ext fun i => Set.inter_comm (F i) (G i)

theorem union_assoc {X : Type u} {I : Type v} (F G H : Family I X) :
    (F ∪ G) ∪ H = F ∪ (G ∪ H) := by
  exact ext fun i => Set.union_assoc (F i) (G i) (H i)

theorem inter_assoc {X : Type u} {I : Type v} (F G H : Family I X) :
    (F ∩ G) ∩ H = F ∩ (G ∩ H) := by
  exact ext fun i => Set.inter_assoc (F i) (G i) (H i)

theorem union_self {X : Type u} {I : Type v} (F : Family I X) : F ∪ F = F := by
  exact ext fun i => Set.union_self (F i)

theorem inter_self {X : Type u} {I : Type v} (F : Family I X) : F ∩ F = F := by
  exact ext fun i => Set.inter_self (F i)

theorem union_empty {X : Type u} {I : Type v} (F : Family I X) : F ∪ ∅ = F := by
  exact ext fun i => Set.union_empty (F i)

theorem inter_empty {X : Type u} {I : Type v} (F : Family I X) : F ∩ ∅ = ∅ := by
  exact ext fun i => Set.inter_empty (F i)

theorem union_univ {X : Type u} {I : Type v} (F : Family I X) : F ∪ univ = univ := by
  exact ext fun i => Set.union_univ (F i)

theorem inter_univ {X : Type u} {I : Type v} (F : Family I X) : F ∩ univ = F := by
  exact ext fun i => Set.inter_univ (F i)

theorem inter_union_distrib_left {X : Type u} {I : Type v} (F G H : Family I X) :
    F ∩ (G ∪ H) = (F ∩ G) ∪ (F ∩ H) := by
  exact ext fun i => Set.inter_union_distrib_left (F i) (G i) (H i)

theorem union_inter_distrib_left {X : Type u} {I : Type v} (F G H : Family I X) :
    F ∪ (G ∩ H) = (F ∪ G) ∩ (F ∪ H) := by
  exact ext fun i => Set.union_inter_distrib_left (F i) (G i) (H i)

theorem compl_compl {X : Type u} {I : Type v} (F : Family I X) : compl (compl F) = F := by
  exact ext fun i => Set.compl_compl (F i)

theorem compl_union {X : Type u} {I : Type v} (F G : Family I X) :
    compl (F ∪ G) = compl F ∩ compl G := by
  exact ext fun i => Set.compl_union (F i) (G i)

theorem compl_inter {X : Type u} {I : Type v} (F G : Family I X) :
    compl (F ∩ G) = compl F ∪ compl G := by
  exact ext fun i => Set.compl_inter (F i) (G i)

theorem sdiff_eq_inter_compl {X : Type u} {I : Type v} (F G : Family I X) :
    F \ G = F ∩ compl G := by
  exact ext fun i => Set.sdiff_eq_inter_compl (F i) (G i)

theorem sdiff_self {X : Type u} {I : Type v} (F : Family I X) : F \ F = ∅ := by
  exact ext fun i => Set.sdiff_self (F i)

theorem sdiff_empty {X : Type u} {I : Type v} (F : Family I X) : F \ ∅ = F := by
  exact ext fun i => Set.sdiff_empty (F i)

end Family

end Aim
