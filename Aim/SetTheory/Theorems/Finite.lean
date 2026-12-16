import Aim.SetTheory.Theorems.Membership
import Aim.SetTheory.Theorems.Subset
import Aim.SetTheory.Theorems.Difference
import Aim.SetTheory.Predicates
import Aim.SetTheory.Collection
import Aim.SetTheory.Finite

/-!
# Finite and infinite sets

Statements are exercises for the learner, ordered by dependency.

The method for most of them is induction on a finite set. With
`hS : S.Finite`, the tactic `induction hS` gives two goals: the statement
for `∅`, and the statement for `insert a S` with the statement for `S` as
the induction hypothesis. In each goal the set is rewritten until one of
the two rules of the definition applies. Section 3 states the method as a
theorem.

The statements of sections 5 and 7 marked "classical" ask whether an
element belongs to a set, or use that a statement which is not false is
true. They need `Classical.em` or `Classical.byContradiction`.

Names. Where Mathlib has the statement the name is Mathlib's, with one
regular change: a statement that is an "if and only if" ends in `_iff`.

| Here | Mathlib |
|---|---|
| `finite_insert_iff` | `Set.finite_insert` |
| `finite_union_iff` | `Set.finite_union` |
| `not_infinite_iff` | `Set.not_infinite` |
| `infinite_union_iff` | `Set.infinite_union` |

`Finite.induction_on` is Mathlib's with the property `P` a property of the
set alone.

Throughout, `X` is a type, `S` and `T` are sets of elements of `X`, `C` is
a collection on `X`, `a` and `x` are elements of `X`, and `P` is a property
of sets of elements of `X`.
-/

namespace Aim

universe u

namespace Set

-- ## 1. A fact about sets that this file uses

/-- Adding `a` to the empty set gives the singleton `{a}`. -/
theorem insert_empty_eq {X : Type u} (a : X) :
    insert a (∅ : Set X) = {a} := by
  sorry

-- ## 2. The first finite sets

/-- The empty set is finite. This is the first rule of the definition,
under the name Mathlib gives it. -/
theorem finite_empty {X : Type u} :
    (∅ : Set X).Finite := by
  sorry

/-- A singleton is finite. -/
theorem finite_singleton {X : Type u} (a : X) :
    ({a} : Set X).Finite := by
  sorry

-- ## 3. Induction on finite sets

/-- Induction on finite sets. A property that holds of `∅`, and holds of
`insert a T` whenever `T` is finite, `a ∉ T` and it holds of `T`, holds of
every finite set.

The tactic `induction hS` gives the same two goals without `a ∉ T`. Here
the element added is new, which is what a proof that counts needs
(classical: the proof asks whether `a ∈ T`). -/
theorem Finite.induction_on {X : Type u} {P : Set X → Prop} {S : Set X}
    (hS : S.Finite) (hempty : P ∅)
    (hinsert : ∀ (a : X) (T : Set X), a ∉ T → T.Finite → P T → P (insert a T)) :
    P S := by
  sorry

-- ## 4. Unions

/-- The union of two finite sets is finite. -/
theorem Finite.union {X : Type u} {S T : Set X}
    (hS : S.Finite) (hT : T.Finite) : (S ∪ T).Finite := by
  sorry

-- ## 5. Subsets

/-- A subset of a finite set is finite (classical).

By induction on `T`, for every `S` at once: start with
`induction hT generalizing S`. -/
theorem Finite.subset {X : Type u} {S T : Set X}
    (hT : T.Finite) (hST : S ⊆ T) : S.Finite := by
  sorry

/-- The intersection of a finite set with any set is finite. -/
theorem Finite.inter_of_left {X : Type u} {S : Set X}
    (hS : S.Finite) (T : Set X) : (S ∩ T).Finite := by
  sorry

/-- The intersection of any set with a finite set is finite. -/
theorem Finite.inter_of_right {X : Type u} {S : Set X}
    (hS : S.Finite) (T : Set X) : (T ∩ S).Finite := by
  sorry

/-- The difference of a finite set and any set is finite. -/
theorem Finite.sdiff {X : Type u} {S T : Set X}
    (hS : S.Finite) : (S \ T).Finite := by
  sorry

/-- A set with one element added is finite exactly when the set is. -/
theorem finite_insert_iff {X : Type u} {a : X} {S : Set X} :
    (insert a S).Finite ↔ S.Finite := by
  sorry

/-- A union of two sets is finite exactly when both sets are. -/
theorem finite_union_iff {X : Type u} {S T : Set X} :
    (S ∪ T).Finite ↔ S.Finite ∧ T.Finite := by
  sorry

-- ## 6. The union of a finite collection

/-- The union of a finite collection of finite sets is finite.

By induction on the collection `C`. -/
theorem Finite.sUnion {X : Type u} {C : Collection X}
    (hC : C.Finite) (h : ∀ S, S ∈ C → S.Finite) : (⋃₀ C).Finite := by
  sorry

-- ## 7. Infinite sets

/-- A set is not infinite exactly when it is finite (classical). -/
theorem not_infinite_iff {X : Type u} {S : Set X} :
    ¬ S.Infinite ↔ S.Finite := by
  sorry

/-- Every set is finite or infinite (classical). -/
theorem finite_or_infinite {X : Type u} (S : Set X) :
    S.Finite ∨ S.Infinite := by
  sorry

/-- A set that contains an infinite set is infinite. -/
theorem Infinite.mono {X : Type u} {S T : Set X}
    (hST : S ⊆ T) (hS : S.Infinite) : T.Infinite := by
  sorry

/-- An infinite set has an element (classical). -/
theorem Infinite.nonempty {X : Type u} {S : Set X}
    (hS : S.Infinite) : S.Nonempty := by
  sorry

/-- An infinite set with a finite set taken away is infinite (classical). -/
theorem Infinite.sdiff {X : Type u} {S T : Set X}
    (hS : S.Infinite) (hT : T.Finite) : (S \ T).Infinite := by
  sorry

/-- A union of two sets is infinite exactly when one of them is
(classical). -/
theorem infinite_union_iff {X : Type u} {S T : Set X} :
    (S ∪ T).Infinite ↔ S.Infinite ∨ T.Infinite := by
  sorry

end Set

end Aim
