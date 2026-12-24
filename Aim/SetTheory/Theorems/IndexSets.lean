import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Predicates
import Aim.Common.Tactics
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
  intro x x_mem_Fi
  rw [mem_biUnion_iff]
  exact ⟨i, hi, x_mem_Fi⟩

/-- A union over `J` lies in a set exactly when every member with index in `J` does. -/
theorem biUnion_subset_iff {I : Type v} [SetModel I] {J : Set I} {F : Family I X}
    {T : Set X} : (⋃ i ∈ J, F i) ⊆ T ↔ ∀ i, i ∈ J → F i ⊆ T := by
  constructor
  . --
    intro union_subset_T i i_mem_J
    rw [Set.subset_def] at union_subset_T
    rw [Set.subset_def]
    intro x x_mem_Fi
    have x_mem_T_of_mem_union := (union_subset_T x)
    rw [mem_biUnion_iff] at x_mem_T_of_mem_union
    have x_mem_T := x_mem_T_of_mem_union ⟨i, i_mem_J, x_mem_Fi⟩
    exact x_mem_T
  . --
    intro each_Fi_subset_T
    rw [Set.subset_def]
    intro x x_mem_union
    rw [mem_biUnion_iff] at x_mem_union
    obtain ⟨i, i_mem_J_and_x_mem_Fi⟩ := x_mem_union
    have Fi_subset_T := each_Fi_subset_T i i_mem_J_and_x_mem_Fi.left
    rw [Set.subset_def] at Fi_subset_T
    have x_mem_T := Fi_subset_T x i_mem_J_and_x_mem_Fi.right
    exact x_mem_T

/-- The intersection over `J` lies in each member with index in `J`. -/
theorem biInter_subset {I : Type v} [SetModel I] {J : Set I} (F : Family I X) {i : I}
    (hi : i ∈ J) : (⋂ j ∈ J, F j) ⊆ F i := by
  rw [Set.subset_def]
  intro x x_mem_inter
  rw [mem_biInter_iff] at x_mem_inter
  have x_mem_Fi := x_mem_inter i hi
  exact x_mem_Fi

/-- A set lies in an intersection over `J` exactly when it lies in each member
with index in `J`. -/
theorem subset_biInter_iff {I : Type v} [SetModel I] {J : Set I} {F : Family I X}
    {S : Set X} : S ⊆ (⋂ i ∈ J, F i) ↔ ∀ i, i ∈ J → S ⊆ F i := by
  constructor
  . --
    intro S_subset_inter
    intro i i_mem_J
    rw [Set.subset_def]
    intro x x_mem_S
    rw [Set.subset_def] at S_subset_inter
    have x_mem_inter := S_subset_inter x x_mem_S
    rw [mem_biInter_iff] at x_mem_inter
    have x_mem_Fi := x_mem_inter i i_mem_J
    exact x_mem_Fi
  . --
    intro h
    rw [Set.subset_def]
    intro x xs
    rw [mem_biInter_iff]
    intro i hI
    have hans := h i hI
    rw [Set.subset_def] at hans
    have hans := hans x xs
    exact hans

-- ## The set of indices

/-- More indices enlarge the union. -/
theorem biUnion_subset_biUnion_of_subset {I : Type v} [SetModel I] {J K : Set I}
    (F : Family I X) (hJK : J ⊆ K) : (⋃ i ∈ J, F i) ⊆ (⋃ i ∈ K, F i) := by
  rw [Set.subset_def]
  intro x hx
  rw [mem_biUnion_iff]
  rw [Set.subset_def] at hJK
  rw [mem_biUnion_iff] at hx
  obtain ⟨i, hij, xfi⟩ := hx
  refine ⟨i, ?_⟩
  --have hjk := hJK x
  have gg := hJK i hij
  have hans := And.intro gg xfi
  exact hans

/-- More indices shrink the intersection. -/
theorem biInter_subset_biInter_of_subset {I : Type v} [SetModel I] {J K : Set I}
    (F : Family I X) (hJK : J ⊆ K) : (⋂ i ∈ K, F i) ⊆ (⋂ i ∈ J, F i) := by
  rw [Set.subset_def] at hJK
  rw [Set.subset_def]
  intro x hx
  rw [mem_biInter_iff]
  intro i hij
  rw [mem_biInter_iff] at hx
  have gg := hx i
  have hh := hJK i hij
  have gg := gg hh
  exact gg

/-- A union over no indices is empty. -/
theorem biUnion_empty {I : Type v} [SetModel I] (F : Family I X) :
    (⋃ i ∈ (∅ : Set I), F i) = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_biUnion_iff] at hx
    obtain ⟨i, hi, xfi⟩ := hx
    have hnot := Set.notMem_empty (x := i)
    contradiction
  . --
    intro x0
    rw [mem_biUnion_iff]
    have hnot := Set.notMem_empty (x := x)
    contradiction

/-- An intersection over no indices is universal. -/
theorem biInter_empty {I : Type v} [SetModel I] (F : Family I X) :
    (⋂ i ∈ (∅ : Set I), F i) = univ := by
  apply Set.ext
  intro x
  constructor
  . intro hI
    unfold Set.univ
    rw [Set.mem_setOf_iff]
    trivial
  . --
    intro huniv
    rw [mem_biInter_iff]
    intro i hi0
    have hnot := Set.notMem_empty (x := i)
    contradiction

/-- A union over every index is the indexed union. -/
theorem biUnion_univ {I : Type v} [SetModel I] (F : Family I X) :
    (⋃ i ∈ (Set.univ : Set I), F i) = (⋃ i, F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro huniv
    rw [mem_iUnion_iff]
    rw [mem_biUnion_iff] at huniv
    obtain ⟨i, hi⟩ := huniv
    exact ⟨i, hi.right⟩
  . --
    intro hx
    rw [mem_biUnion_iff]
    rw [mem_iUnion_iff] at hx
    obtain ⟨i, hxf⟩ := hx
    exact ⟨i, Set.mem_univ, hxf⟩

/-- An intersection over every index is the indexed intersection. -/
theorem biInter_univ {I : Type v} [SetModel I] (F : Family I X) :
    (⋂ i ∈ (Set.univ : Set I), F i) = (⋂ i, F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro huniv
    rw [mem_iInter_iff]
    intro i
    rw [mem_biInter_iff] at huniv
    have hans := huniv i Set.mem_univ
    exact hans
  . --
    intro hF
    rw [mem_iInter_iff] at hF
    rw [mem_biInter_iff]
    intro i hu
    have hans := hF i
    exact hans

/-- A union over one index is that member. -/
theorem biUnion_singleton {I : Type v} [SetModel I] (F : Family I X) (i : I) :
    (⋃ j ∈ ({i} : Set I), F j) = F i := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_biUnion_iff] at hx
    obtain ⟨j, hj, xfj⟩ := hx
    rw [mem_singleton_iff] at hj
    rw [hj] at xfj
    exact xfj
  . --
    intro hxf
    rw [mem_biUnion_iff]
    refine ⟨i, ?_, hxf⟩
    rw [mem_singleton_iff]

/-- An intersection over one index is that member. -/
theorem biInter_singleton {I : Type v} [SetModel I] (F : Family I X) (i : I) :
    (⋂ j ∈ ({i} : Set I), F j) = F i := by
  apply Set.ext
  intro x
  constructor
  . --
    intro xf
    rw [mem_biInter_iff] at xf
    have hans := xf i
    rw [mem_singleton_iff] at hans
    apply hans
    rfl
  . --
    intro hxf
    rw [mem_biInter_iff]
    intro ii
    rw [mem_singleton_iff]
    intro hii
    rw [hii]
    exact hxf

/-- A union over two sets of indices is the union of the two unions. -/
theorem biUnion_union {I : Type v} [SetModel I] (J K : Set I) (F : Family I X) :
    (⋃ i ∈ J ∪ K, F i) = (⋃ i ∈ J, F i) ∪ (⋃ i ∈ K, F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [Set.mem_union_iff]
    rw [mem_biUnion_iff]
    rw [mem_biUnion_iff]
    rw [mem_biUnion_iff] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Set.mem_union_iff] at hi
    obtain ⟨hleft, hright⟩ := hi
    rcases hleft with lhs | rhs
    . left
      exact ⟨i, lhs, hright⟩
    . right
      exact ⟨i, rhs, hright⟩
  . --
    intro hx
    rw [mem_biUnion_iff]
    rw [Set.mem_union_iff] at hx
    rw [mem_biUnion_iff] at hx
    rw [mem_biUnion_iff] at hx
    rcases hx with lhs | rhs
    . --
      obtain ⟨i, hi⟩ := lhs
      refine ⟨i, ?_, hi.right⟩
      rw [Set.mem_union_iff]
      left
      exact hi.left
    . --
      obtain ⟨i, hi⟩ := rhs
      refine ⟨i, ?_, hi.right⟩
      rw [Set.mem_union_iff]
      right
      exact hi.left

/-- An intersection over two sets of indices is the intersection of the two
intersections. -/
theorem biInter_union {I : Type v} [SetModel I] (J K : Set I) (F : Family I X) :
    (⋂ i ∈ J ∪ K, F i) = (⋂ i ∈ J, F i) ∩ (⋂ i ∈ K, F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [Set.mem_inter_iff]
    rw [mem_biInter_iff] at hx
    constructor
    . --
      rw [mem_biInter_iff]
      intro i hj
      have hx := (hx i)
      rw [Set.mem_union_iff] at hx
      apply hx
      left
      exact hj
    . --
      rw [mem_biInter_iff]
      intro i hk
      have hx := hx i
      rw [Set.mem_union_iff] at hx
      apply hx
      right
      exact hk
  . --
    intro hx
    rw [mem_biInter_iff]
    intro i hj
    rw [Set.mem_union_iff] at hj
    rw [Set.mem_inter_iff] at hx
    obtain ⟨hJ, hK⟩ := hx
    rw [mem_biInter_iff] at hJ
    rw [mem_biInter_iff] at hK
    have hJ := hJ i
    have hK := hK i
    --apply hK
    rcases hj with lhs | rhs
    . --
      have hj := hJ lhs
      exact hj
    . --
      have hk := hK rhs
      exact hk

-- ## Distribution and De Morgan's laws

/-- Intersection distributes over a union over `J`. -/
theorem inter_biUnion {I : Type v} [SetModel I] (S : Set X) (J : Set I) (F : Family I X) :
    S ∩ (⋃ i ∈ J, F i) = (⋃ i ∈ J, S ∩ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [Set.mem_inter_iff] at hx
    rw [mem_biUnion_iff] at hx
    rw [mem_biUnion_iff]
    obtain ⟨hxs, i, hin⟩ := hx
    obtain ⟨hi, hf⟩ := hin
    refine ⟨i, ?_⟩
    constructor
    . --
      exact hi
    . --
      rw [Set.mem_inter_iff]
      have hans := And.intro hxs hf
      exact hans
  . --
    intro hx
    rw [Set.mem_inter_iff]
    rw [mem_biUnion_iff]
    rw [mem_biUnion_iff] at hx
    obtain ⟨i, hij, hs⟩ := hx
    rw [mem_inter_iff] at hs
    obtain ⟨hs, hfi⟩ := hs
    constructor
    . --
      exact hs
    . --
      have hans := And.intro hij hfi
      refine ⟨i, hans⟩

/-- Union distributes over an intersection over `J` (classical). -/
theorem union_biInter {I : Type v} [SetModel I] (S : Set X) (J : Set I) (F : Family I X) :
    S ∪ (⋂ i ∈ J, F i) = (⋂ i ∈ J, S ∪ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hfi
    rw [mem_biInter_iff]
    intro i hij
    rw [mem_union_iff]
    rw [mem_union_iff] at hfi
    rcases hfi with lhs | rhs
    . --
      left
      exact lhs
    . --
      rw [mem_biInter_iff] at rhs
      have rhs := rhs i hij
      right
      exact rhs
  . --
    intro hx
    rw [mem_union_iff]
    rw [mem_biInter_iff]
    rw [mem_biInter_iff] at hx
    by_cases hs : x ∈ S
    . --
      left
      exact hs
    . --
      right
      intro i hj
      have hans := hx i hj
      rw [mem_union_iff] at hans
      rcases hans with lhs | rhs
      . --
        contradiction
      . --
        exact rhs

/-- De Morgan: the complement of a union over `J` is the intersection of the
complements. -/
theorem compl_biUnion {I : Type v} [SetModel I] (J : Set I) (F : Family I X) :
    (⋃ i ∈ J, F i)ᶜ = (⋂ i ∈ J, (F i)ᶜ) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [Set.mem_compl_iff] at hx
    rw [mem_biInter_iff]
    intro i hi
    rw [Set.mem_compl_iff]
    intro hf
    rw [mem_biUnion_iff] at hx
    exact hx ⟨i, hi, hf⟩
  . --
    intro hx
    rw [Set.mem_compl_iff]
    intro hc
    rw [mem_biUnion_iff] at hc
    rw [mem_biInter_iff] at hx
    obtain ⟨i, hj, hf⟩ := hc
    have hx := hx i hj
    rw [Set.mem_compl_iff] at hx
    contradiction

/-- De Morgan: the complement of an intersection over `J` is the union of the
complements (classical). -/
theorem compl_biInter {I : Type v} [SetModel I] (J : Set I) (F : Family I X) :
    (⋂ i ∈ J, F i)ᶜ = (⋃ i ∈ J, (F i)ᶜ) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [Set.mem_compl_iff] at hx
    rw [mem_biUnion_iff]
    rw [mem_biInter_iff] at hx
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hx
    obtain ⟨hij, hnot⟩ := Classical.not_imp.mp hi
    exact ⟨i, hij, Set.mem_compl_iff.mpr hnot⟩
  . --
    intro hx
    rw [mem_compl_iff]
    intro hc
    rw [mem_biInter_iff] at hc
    rw [mem_biUnion_iff] at hx
    obtain ⟨i, hi, hco⟩ := hx
    rw [Set.mem_compl_iff] at hco
    have hans := hc i hi
    contradiction

/-- De Morgan for a difference: removing a union over `J` leaves the
intersection of the differences. The set of indices must be nonempty: with no
indices the left side is `S` and the right side is `univ`. -/
theorem sdiff_biUnion {I : Type v} [SetModel I] (S : Set X) {J : Set I} (F : Family I X)
    (hJ : J.Nonempty) : S \ (⋃ i ∈ J, F i) = (⋂ i ∈ J, S \ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_biInter_iff]
    intro i hj
    rw [mem_sdiff_iff] at hx
    obtain ⟨lhs, rhs⟩ := hx
    rw [mem_sdiff_iff]
    constructor
    . --
      exact lhs
    . --
      intro xf
      rw [mem_biUnion_iff] at rhs
      push_neg at rhs
      have rhs := rhs i hj
      contradiction
  . --
    intro hx
    rw [mem_sdiff_iff]
    rw [mem_biUnion_iff]
    rw [mem_biInter_iff] at hx
    constructor
    . --
      rw [Set.Nonempty] at hJ
      obtain ⟨i, xj⟩ := hJ
      have hans := hx i xj
      rw [mem_sdiff_iff] at hans
      obtain ⟨lhs, rhs⟩ := hans
      exact lhs
    . --
      intro hc
      obtain ⟨ii, hconj⟩ := hc
      obtain ⟨l, r⟩ := hconj
      have hans := hx ii l
      rw [mem_sdiff_iff] at hans
      obtain ⟨lhs, rhs⟩ := hans
      contradiction

/-- De Morgan for a difference: removing an intersection over `J` leaves the
union of the differences (classical). -/
theorem sdiff_biInter {I : Type v} [SetModel I] (S : Set X) (J : Set I) (F : Family I X) :
    S \ (⋂ i ∈ J, F i) = (⋃ i ∈ J, S \ F i) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_biUnion_iff]
    rw [mem_sdiff_iff] at hx
    obtain ⟨hs, hr⟩ := hx
    rw [mem_biInter_iff] at hr
    rw [Classical.not_forall] at hr
    obtain ⟨i, hi⟩ := hr
    rw [Classical.not_imp] at hi
    refine ⟨i, hi.1, ?_⟩
    rw [mem_sdiff_iff]
    have hans := And.intro hs hi.2
    exact hans
  . --
    intro hx
    rw [mem_biUnion_iff] at hx
    rw [mem_sdiff_iff]
    obtain ⟨i, hi⟩ := hx
    rw [mem_sdiff_iff] at hi
    rw [mem_biInter_iff]
    constructor
    . --
      exact hi.right.left
    . --
      push_neg
      refine ⟨i, hi.left, hi.right.right⟩

-- ## Collections: the index is a set

/-- The union of a collection is the union of its members. -/
theorem sUnion_eq_biUnion [SetModel (Set X)] (C : Collection X) :
    ⋃₀ C = (⋃ S ∈ C, S) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_sUnion_iff] at hx
    rw [mem_biUnion_iff]
    exact hx -- alpha euqivalance :::: names of the bound variables do not matter
  . --
    intro hx
    rw [mem_sUnion_iff]
    rw [mem_biUnion_iff] at hx
    exact hx

/-- The intersection of a collection is the intersection of its members. -/
theorem sInter_eq_biInter [SetModel (Set X)] (C : Collection X) :
    ⋂₀ C = (⋂ S ∈ C, S) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_biInter_iff]
    rw [mem_sInter_iff] at hx
    exact hx
  . --
    intro hx
    rw [mem_biInter_iff] at hx
    rw [mem_sInter_iff]
    exact hx

/-- Intersection distributes over the union of a collection. -/
theorem inter_sUnion [SetModel (Set X)] (S : Set X) (C : Collection X) :
    S ∩ ⋃₀ C = (⋃ T ∈ C, S ∩ T) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_biUnion_iff]
    rw [mem_inter_iff] at hx
    rw [mem_sUnion_iff] at hx
    have h1 := hx.1
    have h2 := hx.2
    obtain ⟨hxS, T, hTC, hxT⟩ := hx
    refine ⟨T, hTC, ?_⟩
    rw [mem_inter_iff]
    exact ⟨hxS, hxT⟩
  . --
    intro hx
    rw [mem_inter_iff, mem_sUnion_iff]
    rw [mem_biUnion_iff] at hx
    obtain ⟨T, hTC, hxST⟩ := hx
    rw [mem_inter_iff] at hxST
    obtain ⟨hxS, hxT⟩ := hxST
    exact ⟨hxS, T, hTC, hxT⟩

/-- Union distributes over the intersection of a collection (classical). -/
theorem union_sInter [SetModel (Set X)] (S : Set X) (C : Collection X) :
    S ∪ ⋂₀ C = (⋂ T ∈ C, S ∪ T) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_union_iff] at hx
    rw [mem_sInter_iff] at hx
    rw [mem_biInter_iff]
    intro xS xsC
    rw [mem_union_iff]
    rcases hx with lhs | rhs
    .
      left
      exact lhs
    .
      right
      exact rhs xS xsC
  . --
    intro hx
    rw [mem_biInter_iff] at hx
    --rw [Set.mem_union_iff] at hx
    rw [Set.mem_union_iff]
    rw [mem_sInter_iff]
    by_cases hxS : x ∈ S
    ·
      left
      exact hxS
    ·
      right
      intro i hi
      have gg := hx i hi
      rw [Set.mem_union_iff] at gg
      rcases gg with lhs | rhs
      .
        contradiction
      .
        exact rhs

/-- De Morgan: the complement of the union of a collection is the intersection
of the complements of its members. -/
theorem compl_sUnion [SetModel (Set X)] (C : Collection X) :
    (⋃₀ C)ᶜ = (⋂ S ∈ C, Sᶜ) := by
  DeMorgan

/-- De Morgan: the complement of the intersection of a collection is the union
of the complements of its members (classical). -/
theorem compl_sInter [SetModel (Set X)] (C : Collection X) :
    (⋂₀ C)ᶜ = (⋃ S ∈ C, Sᶜ) := by
  DeMorgan

/-- De Morgan for a difference: removing the union of a nonempty collection
leaves the intersection of the differences. -/
theorem sdiff_sUnion [SetModel (Set X)] (S : Set X) {C : Collection X} (hC : C.Nonempty) :
    S \ ⋃₀ C = (⋂ T ∈ C, S \ T) := by
  DeMorgan

/-- De Morgan for a difference: removing the intersection of a collection
leaves the union of the differences (classical). -/
theorem sdiff_sInter [SetModel (Set X)] (S : Set X) (C : Collection X) :
    S \ ⋂₀ C = (⋃ T ∈ C, S \ T) := by
  DeMorgan

end Set
end Aim
