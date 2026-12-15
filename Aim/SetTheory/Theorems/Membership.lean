import Aim.SetTheory.Set

/-!
# Membership Lemmas

One lemma per set operation, saying what it means to be an element of the
result. Together they are the contract for `Set`: a proof that cites these
lemmas never needs to know that a set is represented as a predicate.

The lemma for set-builder, `mem_setOf_iff`, is the law of comprehension. It
is a primitive of the typed construction and is proved there, in
`Aim/SetTheory/Constructions/TypedSet/TypedSet.lean`.

Each statement below is given in English and in quantified form, followed
by its Lean statement and proof.

Throughout, `X` is a type, `S` and `T` are sets of elements of `X`, and `x`
and `a` are elements of `X`.
-/

namespace Aim

namespace Set

universe u v

-- ## Subset

/-
`subset_def`

`S` is a subset of `T` if and only if every element of `S` is an element
of `T`.

  ∀ S T : Set X,  S ⊆ T ↔ ∀ x : X, x ∈ S → x ∈ T
-/
theorem subset_def {X : Type u}
  {S T : Set X}: S ⊆ T ↔ ∀ x : X, x ∈ S → x ∈ T := by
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
theorem notMem_empty {X : Type u}
  {x : X} : x ∉ (∅ : Set X) := by
  intro hn
  change False at hn
  exact hn

/-
`mem_univ`

Every element belongs to the universal set.

  ∀ x : X,  x ∈ univ
-/
theorem mem_univ {X : Type u}
  {x : X} : x ∈ univ := by
  unfold univ
  trivial

-- ## Singleton and insertion

/-
`mem_singleton_iff`

An element `x` belongs to the singleton `{a}` if and only if `x` equals `a`.

  ∀ a x : X,  x ∈ {a} ↔ x = a
-/
theorem mem_singleton_iff {X : Type u}
  {a x : X} : x ∈ ({a} : Set X) ↔ x = a := by
  constructor
  . -- (⇒) unfold membership in {a}
    intro hxa
    conv at hxa => whnf -- unfolds everything till it reaches a plain logical statement
    change x = a at hxa
    exact hxa
  . -- (⇐) x = a is membership in {a}
    intro hxa
    exact hxa

/-
`mem_insert_iff`

An element `x` belongs to the set obtained by inserting `a` into `S` if and
only if `x` equals `a` or `x` belongs to `S`.

  ∀ a x : X, ∀ S : Set X,  x ∈ insert a S ↔ x = a ∨ x ∈ S
-/
theorem mem_insert_iff {X : Type u}
  {a x : X} {S : Set X} : x ∈ insert a S ↔ x = a ∨ x ∈ S := by
  constructor
  . -- (⇒) unfold membership in insert a S
    intro hins
    conv at hins => whnf
    exact hins
  . -- (⇐) the condition is membership in insert a S
    intro hins
    exact hins

-- ## Binary operations

/-
`mem_union_iff`

An element belongs to the union of `S` and `T` if and only if it belongs to
`S` or it belongs to `T`.

  ∀ S T : Set X, ∀ x : X,  x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T
-/
theorem mem_union_iff {X : Type u}
  {S T : Set X} {x : X} : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T := by
  constructor
  . -- (⇒) unfold membership in the union
    intro hinu
    rw [Union.union] at hinu
    conv at hinu => whnf
    exact hinu
  . -- (⇐) the condition is membership in the union
    intro hxin
    exact hxin

/-
`mem_inter_iff`

An element belongs to the intersection of `S` and `T` if and only if it
belongs to `S` and it belongs to `T`.

  ∀ S T : Set X, ∀ x : X,  x ∈ S ∩ T ↔ x ∈ S ∧ x ∈ T
-/
theorem mem_inter_iff {X : Type u}
  {S T : Set X} {x : X} : x ∈ S ∩ T ↔ x ∈ S ∧ x ∈ T := by
  constructor
  . -- (⇒) unfold membership in the intersection
    intro hx
    conv at hx => whnf
    exact hx
  . -- (⇐) the condition is membership in the intersection
    intro hxin
    exact hxin

/-
`mem_sdiff_iff`

An element belongs to the difference `S \ T` if and only if it belongs to
`S` and does not belong to `T`.

  ∀ S T : Set X, ∀ x : X,  x ∈ S \ T ↔ x ∈ S ∧ x ∉ T
-/
theorem mem_sdiff_iff {X : Type u}
  {S T : Set X} {x : X} : x ∈ S \ T ↔ x ∈ S ∧ x ∉ T := by
  constructor
  . -- (⇒) unfold membership in the difference
    intro h
    conv at h => whnf
    exact h
  . -- (⇐) the condition is membership in the difference
    intro h
    exact h

/-
`mem_symmDiff_iff`

An element belongs to the symmetric difference of `S` and `T` if and only if
it belongs to exactly one of them: to `S` and not to `T`, or to `T` and not
to `S`.

  ∀ S T : Set X, ∀ x : X,  x ∈ S ∆ T ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)

The notation `S ∆ T` denotes `Set.symmDiff S T`.
-/
theorem mem_symmDiff_iff {X : Type u}
  {S T : Set X} {x : X} : x ∈ S ∆ T ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := by
  unfold Set.symmDiff
  constructor
  . -- (⇒) membership in the symmetric difference is the condition
    intro hx
    exact hx
  . -- (⇐) the condition is membership in the symmetric difference
    intro hx
    exact hx

/-
`mem_compl_iff`

An element belongs to the complement of `S` if and only if it does not
belong to `S`.

  ∀ S : Set X, ∀ x : X,  x ∈ Sᶜ ↔ x ∉ S

The notation `Sᶜ` denotes `Set.compl S`.
-/
theorem mem_compl_iff {X : Type u}
  {S : Set X} {x : X} : x ∈ Sᶜ ↔ x ∉ S := by
  constructor
  · intro h
    change x ∉ S at h
    exact h
  · intro h
    exact h

-- ## Indexed and unindexed families

/-
`mem_iUnion_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`. An
element belongs to the union of the family if and only if it belongs to
`S i` for at least one index `i`.

  ∀ S : I → Set X, ∀ x : X,  x ∈ ⋃ i, S i ↔ ∃ i : I, x ∈ S i

The notation `⋃ i, S i` denotes `Set.iUnion S`.
-/
theorem mem_iUnion_iff {X : Type u} {I : Type v}
  {S : I → Set X} {x : X} : x ∈ Set.iUnion S ↔ ∃ i : I, x ∈ S i := by
  constructor
  · intro h
    change ∃ i : I, x ∈ S i at h
    exact h
  · intro h
    exact h

/-
`mem_iInter_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`. An
element belongs to the intersection of the family if and only if it belongs
to `S i` for every index `i`.

  ∀ S : I → Set X, ∀ x : X,  x ∈ ⋂ i, S i ↔ ∀ i : I, x ∈ S i

The notation `⋂ i, S i` denotes `Set.iInter S`.
-/
theorem mem_iInter_iff {X : Type u} {I : Type v}
  {S : I → Set X} {x : X} : x ∈ Set.iInter S ↔ ∀ i : I, x ∈ S i := by
  constructor
  · intro h
    change ∀ i : I, x ∈ S i at h
    exact h
  · intro h
    exact h

/-
`mem_biUnion_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`, and
let `J` be a set of indices. An element belongs to the union of the family
over `J` if and only if it belongs to `S i` for at least one index `i` in `J`.

  ∀ J : Set I, ∀ S : I → Set X, ∀ x : X,
    x ∈ ⋃ i ∈ J, S i ↔ ∃ i : I, i ∈ J ∧ x ∈ S i

The notation `⋃ i ∈ J, S i` denotes `Set.biUnion J S`.
-/
theorem mem_biUnion_iff {X : Type u} {I : Type v}
  {J : Set I} {S : I → Set X} {x : X} :
  x ∈ Set.biUnion J S ↔ ∃ i : I, i ∈ J ∧ x ∈ S i := by
  constructor
  . -- (⇒) membership in the union over J is the condition
    intro hx
    exact hx
  . -- (⇐) the condition is membership in the union over J
    intro h
    exact h

/-
`mem_biInter_iff`

Let `(S i)` be a family of sets of elements of `X`, indexed by `i : I`, and
let `J` be a set of indices. An element belongs to the intersection of the
family over `J` if and only if it belongs to `S i` for every index `i` in `J`.

  ∀ J : Set I, ∀ S : I → Set X, ∀ x : X,
    x ∈ ⋂ i ∈ J, S i ↔ ∀ i : I, i ∈ J → x ∈ S i

The notation `⋂ i ∈ J, S i` denotes `Set.biInter J S`.
-/
theorem mem_biInter_iff {X : Type u} {I : Type v}
  {J : Set I} {S : I → Set X} {x : X} :
  x ∈ Set.biInter J S ↔ ∀ i : I, i ∈ J → x ∈ S i := by
  constructor
  . -- (⇒) an element of the intersection over J is in each S i
    intro hx
    intro i hi
    have hxSi := hx i  hi
    exact hxSi
  . -- (⇐) an element of each S i is in the intersection over J
    intro hall i hiJ
    have hxSi := hall i hiJ
    exact hxSi

/-
`mem_sUnion_iff`

Let `C` be a set of sets of elements of `X`. An element belongs to the union
of `C` if and only if it belongs to at least one member of `C`.

  ∀ C : Set (Set X), ∀ x : X,  x ∈ ⋃₀ C ↔ ∃ S : Set X, S ∈ C ∧ x ∈ S

The notation `⋃₀ C` denotes `Set.sUnion C`.
-/
theorem mem_sUnion_iff {X : Type u}
  {C : Set (Set X)} {x : X} : x ∈ ⋃₀ C ↔ ∃ S : Set X, S ∈ C ∧ x ∈ S := by
  constructor
  · intro h
    change ∃ S : Set X, S ∈ C ∧ x ∈ S at h
    exact h
  · intro h
    exact h

/-
`mem_sInter_iff`

Let `C` be a set of sets of elements of `X`. An element belongs to the
intersection of `C` if and only if it belongs to every member of `C`.

  ∀ C : Set (Set X), ∀ x : X,  x ∈ ⋂₀ C ↔ ∀ S : Set X, S ∈ C → x ∈ S

The notation `⋂₀ C` denotes `Set.sInter C`.
-/
theorem mem_sInter_iff {X : Type u}
  {C : Set (Set X)} {x : X} : x ∈ ⋂₀ C ↔ ∀ S : Set X, S ∈ C → x ∈ S := by
  constructor
  . -- (⇒) an element of ⋂₀ C is in each member of C
    intro hx
    intro S hSC
    have hxS := hx S hSC
    exact hxS
  . -- (⇐) an element of each member of C is in ⋂₀ C
    intro hall S hSC
    have hxS := hall S hSC
    exact hxS

end Set

end Aim
