/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.SetTheory.Interface.Collection
import Aim.SetTheory.Theorems.Subset
import Aim.OrderTheory.Comparability
import Aim.OrderTheory.Bounds

/-!
# Chains and Antichains

A chain is a set in which every two elements are comparable. An antichain is
a set in which no two different elements are comparable. They are the two
extremes: a set that is both has at most one element.

Both are properties of a set `S` of elements of an ordered type `X`, with the
order that `S` inherits from `X`. They need only a relation `≤` on `X`; a
theorem that needs a law of order says which one.

The file has two parts.

* **Definitions.**
* **Theorems**: chains, antichains, sets that are both, total orders, and
  then the elements that `Bounds.lean` names. In a chain a maximal element
  is the greatest element. In an antichain every element is maximal and
  minimal.

Statements are exercises for the learner, ordered by dependency. Those marked
classical need the law of the excluded middle.

Not here, because each needs more than an order:

* A finite nonempty chain has a greatest element, and the width and height
  of an ordered set. These need finite sets.
* Zorn's lemma and the Hausdorff maximal principle. These need the axiom of
  choice. `isChain_sUnion` below is the step their proofs use.

Source: Davey and Priestley, *Introduction to Lattices and Order*, 1.3 (p. 3)
for chains and antichains, and 1.23 (p. 16) for maximal elements.
-/

namespace Aim

universe u

-- # Part 1. Definitions

/-- `S` is a chain: every two elements of `S` are comparable.

  IsChain S  :⟺  ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → Comparable a b -/
def IsChain {X : Type u} [LE X]
  (S : Set X) : Prop :=
  ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → Comparable a b

/-- `S` is an antichain: `a ≤ b` holds between elements of `S` only when
`a = b`.

  IsAntichain S  :⟺  ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a ≤ b → a = b

`isAntichain_iff_incomparable` gives the other usual form: different elements
of `S` are incomparable. -/
def IsAntichain {X : Type u} [LE X]
  (S : Set X) : Prop :=
  ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a ≤ b → a = b

-- # Part 2. Theorems

-- ## 1. Chains

/-- The empty set is a chain.

  IsChain ∅ -/
lemma isChain_empty {X : Type u} [LE X] :
  IsChain (∅ : Set X) := by
  sorry

/-- A set with one element is a chain.

  ∀ a : X,  IsChain {a} -/
lemma isChain_singleton {X : Type u} [LE X] [IsLERefl X]
  (a : X) : IsChain ({a} : Set X) := by
  sorry

/-- A subset of a chain is a chain.

  ∀ S T : Set X,  IsChain T → S ⊆ T → IsChain S -/
lemma IsChain.subset {X : Type u} [LE X]
  {S T : Set X} (hT : IsChain T) (h : S ⊆ T) : IsChain S := by
  sorry

/-- A set with two elements is a chain exactly when they are comparable.

  ∀ a b : X,  IsChain {a, b} ↔ Comparable a b -/
proposition isChain_pair_iff {X : Type u} [LE X] [IsLERefl X]
  {a b : X} : IsChain ({a, b} : Set X) ↔ Comparable a b := by
  sorry

/-- Adding `a` to `S` gives a chain exactly when `S` is a chain and `a` is
comparable with every element of `S`.

  ∀ S : Set X, ∀ a : X,
    IsChain (insert a S) ↔ IsChain S ∧ ∀ b : X, b ∈ S → Comparable a b -/
proposition isChain_insert_iff {X : Type u} [LE X] [IsLERefl X]
  {S : Set X} {a : X} :
  IsChain (insert a S) ↔ IsChain S ∧ ∀ b : X, b ∈ S → Comparable a b := by
  sorry

/-- The union of two sets is a chain exactly when each is a chain and every
element of the first is comparable with every element of the second.

  ∀ S T : Set X,
    IsChain (S ∪ T) ↔
      IsChain S ∧ IsChain T ∧ ∀ a : X, a ∈ S → ∀ b : X, b ∈ T → Comparable a b -/
proposition isChain_union_iff {X : Type u} [LE X]
  {S T : Set X} :
  IsChain (S ∪ T) ↔
    IsChain S ∧ IsChain T ∧ ∀ a : X, a ∈ S → ∀ b : X, b ∈ T → Comparable a b := by
  sorry

/-- The union of a nested collection of chains is a chain. A collection is
nested when, of any two of its members, one is a subset of the other.

  ∀ C : Collection X,
    (∀ S : Set X, S ∈ C → IsChain S) →
    (∀ S : Set X, S ∈ C → ∀ T : Set X, T ∈ C → S ⊆ T ∨ T ⊆ S) →
    IsChain (⋃₀ C) -/
theorem isChain_sUnion {X : Type u} [LE X]
  {C : Collection X} (hC : ∀ S : Set X, S ∈ C → IsChain S)
  (hnested : ∀ S : Set X, S ∈ C → ∀ T : Set X, T ∈ C → S ⊆ T ∨ T ⊆ S) :
  IsChain (⋃₀ C) := by
  sorry

/-- In a partial order, any two elements of a chain satisfy trichotomy.

  ∀ S : Set X, ∀ a b : X,  IsChain S → a ∈ S → b ∈ S → a < b ∨ a = b ∨ b < a -/
proposition IsChain.lt_trichotomy {X : Type u} [PartialOrder X]
  {S : Set X} {a b : X} (hS : IsChain S) (ha : a ∈ S) (hb : b ∈ S) :
  a < b ∨ a = b ∨ b < a := by
  sorry

-- ## 2. Antichains

/-- The empty set is an antichain.

  IsAntichain ∅ -/
lemma isAntichain_empty {X : Type u} [LE X] :
  IsAntichain (∅ : Set X) := by
  sorry

/-- A set with one element is an antichain.

  ∀ a : X,  IsAntichain {a} -/
lemma isAntichain_singleton {X : Type u} [LE X]
  (a : X) : IsAntichain ({a} : Set X) := by
  sorry

/-- A subset of an antichain is an antichain.

  ∀ S T : Set X,  IsAntichain T → S ⊆ T → IsAntichain S -/
lemma IsAntichain.subset {X : Type u} [LE X]
  {S T : Set X} (hT : IsAntichain T) (h : S ⊆ T) : IsAntichain S := by
  sorry

/-- A set is an antichain exactly when its different elements are
incomparable (classical).

  ∀ S : Set X,
    IsAntichain S ↔ ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a ≠ b → a ∥ b -/
theorem isAntichain_iff_incomparable {X : Type u} [LE X]
  {S : Set X} :
  IsAntichain S ↔ ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a ≠ b → a ∥ b := by
  sorry

/-- A set with two elements is an antichain exactly when they are equal or
incomparable (classical).

  ∀ a b : X,  IsAntichain {a, b} ↔ a = b ∨ a ∥ b -/
proposition isAntichain_pair_iff {X : Type u} [LE X]
  {a b : X} : IsAntichain ({a, b} : Set X) ↔ a = b ∨ a ∥ b := by
  sorry

-- ## 3. Chains and antichains together
--
-- The two notions meet only in sets with at most one element.

/-- A set that is a chain and an antichain has at most one element.

  ∀ S : Set X, ∀ a b : X,  IsChain S → IsAntichain S → a ∈ S → b ∈ S → a = b -/
theorem IsChain.eq_of_isAntichain {X : Type u} [LE X]
  {S : Set X} {a b : X} (hc : IsChain S) (ha : IsAntichain S)
  (haS : a ∈ S) (hbS : b ∈ S) : a = b := by
  sorry

/-- A set with at most one element is a chain.

  ∀ S : Set X,  (∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a = b) → IsChain S -/
lemma isChain_of_forall_eq {X : Type u} [LE X] [IsLERefl X]
  {S : Set X} (h : ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a = b) : IsChain S := by
  sorry

/-- A set with at most one element is an antichain.

  ∀ S : Set X,  (∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a = b) → IsAntichain S -/
lemma isAntichain_of_forall_eq {X : Type u} [LE X]
  {S : Set X} (h : ∀ a : X, a ∈ S → ∀ b : X, b ∈ S → a = b) : IsAntichain S := by
  sorry

-- ## 4. Total orders

/-- The whole type is a chain if and only if the order is total.

  IsChain Set.univ ↔ IsLETotal X -/
theorem isChain_univ_iff_isLETotal {X : Type u} [LE X] :
  IsChain (Set.univ : Set X) ↔ IsLETotal X := by
  sorry

/-- In a total order, every set is a chain.

  ∀ S : Set X,  IsChain S -/
corollary isChain_of_total {X : Type u} [LE X] [IsLETotal X]
  (S : Set X) : IsChain S := by
  sorry

/-- In a total order, an antichain has at most one element.

  ∀ S : Set X, ∀ a b : X,  IsAntichain S → a ∈ S → b ∈ S → a = b -/
corollary IsAntichain.eq_of_total {X : Type u} [LE X] [IsLETotal X]
  {S : Set X} {a b : X} (hS : IsAntichain S) (ha : a ∈ S) (hb : b ∈ S) :
  a = b := by
  sorry

-- ## 5. Maximal and greatest elements of a chain
--
-- In general a greatest element is maximal and the converse fails. In a
-- chain the converse holds, and it needs no law of order.

/-- A maximal element of a chain is its greatest element.

  ∀ S : Set X, ∀ a : X,  IsChain S → IsMaximal S a → IsGreatest S a -/
theorem IsChain.isGreatest_of_isMaximal {X : Type u} [LE X]
  {S : Set X} {a : X} (hS : IsChain S) (ha : IsMaximal S a) : IsGreatest S a := by
  sorry

/-- A minimal element of a chain is its least element.

  ∀ S : Set X, ∀ a : X,  IsChain S → IsMinimal S a → IsLeast S a -/
theorem IsChain.isLeast_of_isMinimal {X : Type u} [LE X]
  {S : Set X} {a : X} (hS : IsChain S) (ha : IsMinimal S a) : IsLeast S a := by
  sorry

/-- In a chain, maximal and greatest are the same.

  ∀ S : Set X, ∀ a : X,  IsChain S → (IsMaximal S a ↔ IsGreatest S a) -/
corollary IsChain.isMaximal_iff_isGreatest {X : Type u} [LE X] [IsLEAntisymm X]
  {S : Set X} {a : X} (hS : IsChain S) : IsMaximal S a ↔ IsGreatest S a := by
  sorry

/-- In a chain, minimal and least are the same.

  ∀ S : Set X, ∀ a : X,  IsChain S → (IsMinimal S a ↔ IsLeast S a) -/
corollary IsChain.isMinimal_iff_isLeast {X : Type u} [LE X] [IsLEAntisymm X]
  {S : Set X} {a : X} (hS : IsChain S) : IsMinimal S a ↔ IsLeast S a := by
  sorry

-- ## 6. Maximal and minimal elements and antichains

/-- A set is an antichain exactly when each of its elements is maximal in it.

  ∀ S : Set X,  IsAntichain S ↔ ∀ a : X, a ∈ S → IsMaximal S a -/
theorem isAntichain_iff_forall_isMaximal {X : Type u} [LE X]
  {S : Set X} : IsAntichain S ↔ ∀ a : X, a ∈ S → IsMaximal S a := by
  sorry

/-- A set is an antichain exactly when each of its elements is minimal in it.

  ∀ S : Set X,  IsAntichain S ↔ ∀ a : X, a ∈ S → IsMinimal S a -/
theorem isAntichain_iff_forall_isMinimal {X : Type u} [LE X]
  {S : Set X} : IsAntichain S ↔ ∀ a : X, a ∈ S → IsMinimal S a := by
  sorry

/-- The maximal elements of a set form an antichain.

  ∀ S : Set X,  IsAntichain {a | IsMaximal S a} -/
theorem isAntichain_setOf_isMaximal {X : Type u} [LE X]
  (S : Set X) : IsAntichain {a | IsMaximal S a} := by
  sorry

/-- The minimal elements of a set form an antichain.

  ∀ S : Set X,  IsAntichain {a | IsMinimal S a} -/
theorem isAntichain_setOf_isMinimal {X : Type u} [LE X]
  (S : Set X) : IsAntichain {a | IsMinimal S a} := by
  sorry

end Aim
