import Aim.SetTheory.Set

/-!
# Membership Lemmas

One lemma per set operation, saying what it means to be an element of the
result. Together they are the contract for `Set`: a proof that cites these
lemmas never needs to know that a set is represented as a predicate.

The lemma for set-builder, `mem_setOf_iff`, is the law of comprehension. It
is supplied by the certificate of the selected model.

Each statement below is given in English and in quantified form, followed
by its Lean statement and proof.

Throughout, `X` is a type, `S` and `T` are sets of elements of `X`, and `x`
and `a` are elements of `X`.
-/

namespace Aim

namespace Set

universe u v

variable {X : Type u} [SetModel X]

-- ## Equality by membership

/-- Two sets are equal exactly when they have the same elements.

    ∀ S T : Set X, S = T ↔ ∀ x : X, x ∈ S ↔ x ∈ T -/
theorem ext_iff {S T : Set X} :
    S = T ↔ ∀ x : X, x ∈ S ↔ x ∈ T := by
    constructor
    . --
        intro hST x
        constructor
        . --
            intro hS
            rw [← hST]
            exact hS
        . --
            intro hT
            rw [← hST.symm]
            exact hT
    . --
        intro hST
        apply Set.ext
        intro x
        constructor
        . --
            intro hS
            rw [← hST]
            exact hS
        . --
            intro hT
            have hans := (hST x).mpr hT
            exact hans

/-- A fixed membership condition determines at most one set.

    ∀ p : X → Prop, ∀ S T : Set X,
        (∀ x, x ∈ S ↔ p x) → (∀ x, x ∈ T ↔ p x) → S = T -/
theorem eq_of_same_mem_spec {S T : Set X} {p : X → Prop}
    (hS : ∀ x, x ∈ S ↔ p x) (hT : ∀ x, x ∈ T ↔ p x) :
    S = T := by
    apply Set.ext
    intro x
    constructor
    . --
        intro hXS
        have hS := (hS x)
        have hP := hS.mp hXS
        have hT := (hT x)
        have hP2 := hT.mpr hP
        exact hP2
    . --
        intro hXT
        have hT := (hT x)
        have hS := (hS x)
        have hP := hT.mp hXT
        have hP2 := hS.mpr hP
        exact hP2

-- ## Subset

/-
`subset_def`

`S` is a subset of `T` if and only if every element of `S` is an element
of `T`.

    ∀ S T : Set X,  S ⊆ T ↔ ∀ x : X, x ∈ S → x ∈ T
-/
theorem subset_def
    {S T : Set X} : S ⊆ T ↔ ∀ x : X, x ∈ S → x ∈ T := by
    constructor
    . -- (⇒) a subset carries each of its elements across
        intro hST
        intro x hxS
        show x ∈ T
        exact hST hxS
    . -- (⇐) carrying each element across is the definition of subset
        intro hall
        exact hall

-- ## The empty set and the universal set

/-
`notMem_empty`

No element belongs to the empty set.

    ∀ x : X,  x ∉ ∅
-/
theorem notMem_empty
    {x : X} : x ∉ (∅ : Set X) := by
    exact (mem_setOf_iff (p := fun _ : X => False) (x := x)).mp

/-
`mem_univ`

Every element belongs to the universal set.

    ∀ x : X,  x ∈ univ
-/
theorem mem_univ
    {x : X} : x ∈ univ := by
    exact (mem_setOf_iff (p := fun _ : X => True) (x := x)).mpr True.intro

/-
`mem_singleton_iff`

An element `x` belongs to the singleton `{a}` if and only if `x` equals `a`.

    ∀ a x : X,  x ∈ {a} ↔ x = a
-/
theorem mem_singleton_iff
    {a x : X} : x ∈ ({a} : Set X) ↔ x = a := by
    exact mem_setOf_iff

/-
`mem_insert_iff`

An element `x` belongs to the set obtained by inserting `a` into `S` if and
only if `x` equals `a` or `x` belongs to `S`.

    ∀ a x : X, ∀ S : Set X,  x ∈ insert a S ↔ x = a ∨ x ∈ S
-/
theorem mem_insert_iff
    {a x : X} {S : Set X} : x ∈ insert a S ↔ x = a ∨ x ∈ S := by
    exact mem_setOf_iff

/-
`mem_union_iff`

An element belongs to the union of `S` and `T` if and only if it belongs to
`S` or it belongs to `T`.

    ∀ S T : Set X, ∀ x : X,  x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T
-/
theorem mem_union_iff
    {S T : Set X} {x : X} : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T := by
    exact mem_setOf_iff

/-
`mem_inter_iff`

An element belongs to the intersection of `S` and `T` if and only if it
belongs to `S` and it belongs to `T`.

    ∀ S T : Set X, ∀ x : X,  x ∈ S ∩ T ↔ x ∈ S ∧ x ∈ T
-/
theorem mem_inter_iff
    {S T : Set X} {x : X} : x ∈ S ∩ T ↔ x ∈ S ∧ x ∈ T := by
    exact mem_setOf_iff

/-
`mem_sdiff_iff`

An element belongs to the difference `S \ T` if and only if it belongs to
`S` and does not belong to `T`.

    ∀ S T : Set X, ∀ x : X,  x ∈ S \ T ↔ x ∈ S ∧ x ∉ T
-/
theorem mem_sdiff_iff
    {S T : Set X} {x : X} : x ∈ S \ T ↔ x ∈ S ∧ x ∉ T := by
    exact mem_setOf_iff

/-
`mem_symmDiff_iff`

An element belongs to the symmetric difference of `S` and `T` if and only if
it belongs to exactly one of them: to `S` and not to `T`, or to `T` and not
to `S`.

    ∀ S T : Set X, ∀ x : X,  x ∈ S ∆ T ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)

The notation `S ∆ T` denotes `Set.symmDiff S T`.
-/
theorem mem_symmDiff_iff
    {S T : Set X} {x : X} : x ∈ S ∆ T ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := by
    exact mem_setOf_iff

/-
`mem_compl_iff`

An element belongs to the complement of `S` if and only if it does not
belong to `S`.

    ∀ S : Set X, ∀ x : X,  x ∈ Sᶜ ↔ x ∉ S

The notation `Sᶜ` denotes `Set.compl S`.
-/
theorem mem_compl_iff
    {S : Set X} {x : X} : x ∈ Sᶜ ↔ x ∉ S := by
    exact mem_setOf_iff

/-
`mem_iUnion_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`. An
element belongs to the union of the family if and only if it belongs to
`S i` for at least one index `i`.

    ∀ S : I → Set X, ∀ x : X,  x ∈ ⋃ i, S i ↔ ∃ i : I, x ∈ S i

The notation `⋃ i, S i` denotes `Set.iUnion S`.
-/
theorem mem_iUnion_iff {I : Type v}
    {S : I → Set X} {x : X} : x ∈ Set.iUnion S ↔ ∃ i : I, x ∈ S i := by
    exact mem_setOf_iff

/-
`mem_iInter_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`. An
element belongs to the intersection of the family if and only if it belongs
to `S i` for every index `i`.

    ∀ S : I → Set X, ∀ x : X,  x ∈ ⋂ i, S i ↔ ∀ i : I, x ∈ S i

The notation `⋂ i, S i` denotes `Set.iInter S`.
-/
theorem mem_iInter_iff {I : Type v}
    {S : I → Set X} {x : X} : x ∈ Set.iInter S ↔ ∀ i : I, x ∈ S i := by
    exact mem_setOf_iff

/-
`mem_biUnion_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`, and
let `J` be a set of indices. An element belongs to the union of the family
over `J` if and only if it belongs to `S i` for at least one index `i` in `J`.

    ∀ J : Set I, ∀ S : I → Set X, ∀ x : X,
        x ∈ ⋃ i ∈ J, S i ↔ ∃ i : I, i ∈ J ∧ x ∈ S i

The notation `⋃ i ∈ J, S i` denotes `Set.biUnion J S`.
-/
theorem mem_biUnion_iff {I : Type v} [SetModel I]
    {J : Set I} {S : I → Set X} {x : X} :
    x ∈ Set.biUnion J S ↔ ∃ i : I, i ∈ J ∧ x ∈ S i := by
    exact mem_setOf_iff

/-
`mem_biInter_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`, and
let `J` be a set of indices. An element belongs to the intersection of the
family over `J` if and only if it belongs to `S i` for every index `i` in `J`.

    ∀ J : Set I, ∀ S : I → Set X, ∀ x : X,
        x ∈ ⋂ i ∈ J, S i ↔ ∀ i : I, i ∈ J → x ∈ S i

The notation `⋂ i ∈ J, S i` denotes `Set.biInter J S`.
-/
theorem mem_biInter_iff {I : Type v} [SetModel I]
    {J : Set I} {S : I → Set X} {x : X} :
    x ∈ Set.biInter J S ↔ ∀ i : I, i ∈ J → x ∈ S i := by
    exact mem_setOf_iff

/-
`mem_sUnion_iff`

Let `C` be a set of sets of elements of `X`. An element belongs to the union
of `C` if and only if it belongs to at least one member of `C`.

    ∀ C : Set (Set X), ∀ x : X,  x ∈ ⋃₀ C ↔ ∃ S : Set X, S ∈ C ∧ x ∈ S

The notation `⋃₀ C` denotes `Set.sUnion C`.
-/
theorem mem_sUnion_iff [SetModel (Set X)]
    {C : Set (Set X)} {x : X} : x ∈ ⋃₀ C ↔ ∃ S : Set X, S ∈ C ∧ x ∈ S := by
    exact mem_setOf_iff

/-
`mem_sInter_iff`

Let `C` be a set of sets of elements of `X`. An element belongs to the
intersection of `C` if and only if it belongs to every member of `C`.

    ∀ C : Set (Set X), ∀ x : X,  x ∈ ⋂₀ C ↔ ∀ S : Set X, S ∈ C → x ∈ S

The notation `⋂₀ C` denotes `Set.sInter C`.
-/
theorem mem_sInter_iff [SetModel (Set X)]
    {C : Set (Set X)} {x : X} : x ∈ ⋂₀ C ↔ ∀ S : Set X, S ∈ C → x ∈ S := by
    exact mem_setOf_iff

end Set

end Aim
