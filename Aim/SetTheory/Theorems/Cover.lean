import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Cover

/-!
# Covers

Statements are exercises for the learner, ordered by dependency.

One lemma speaks of elements: `covers_iff`. The rest are stated with `⊆`,
`⋃₀` and `Covers`, and are proved from the lemmas about `⋃₀` in
`Theorems/Indexed.lean` (`subset_sUnion`, `sUnion_subset_iff`, `sUnion_mono`,
`sUnion_union`, `sUnion_range`).

Finite subcovers need finite sets and are not here (CARD-001).

Throughout, `X` is a type, `C` and `D` are collections on `X`, `S` and `T`
are sets of elements of `X`, and `x` is an element of `X`.
-/

namespace Aim

universe u v

namespace Collection

-- ## 1. The definition, with elements

/-- A collection covers a set exactly when every element of the set belongs
to some member of the collection.

  ∀ C : Collection X, ∀ S : Set X,
    C.Covers S ↔ ∀ x, x ∈ S → ∃ T, T ∈ C ∧ x ∈ T -/
theorem covers_iff {X : Type u} {C : Collection X} {S : Set X} :
    C.Covers S ↔ ∀ x, x ∈ S → ∃ T, T ∈ C ∧ x ∈ T := by
  sorry

-- ## 2. What every collection covers

/-- A collection covers its own union. -/
theorem covers_sUnion {X : Type u} (C : Collection X) :
    C.Covers (⋃₀ C) := by
  sorry

/-- A collection covers each of its members. -/
theorem covers_of_mem {X : Type u} {C : Collection X} {S : Set X}
    (hS : S ∈ C) : C.Covers S := by
  sorry

/-- Every collection covers the empty set. -/
theorem covers_empty {X : Type u} (C : Collection X) :
    C.Covers ∅ := by
  sorry

/-- A collection covers the whole type exactly when its union is the
universal set. -/
theorem covers_univ_iff {X : Type u} {C : Collection X} :
    C.Covers Set.univ ↔ ⋃₀ C = Set.univ := by
  sorry

-- ## 3. More sets in the collection, fewer elements to cover

/-- A larger collection covers what a smaller one covers. In particular a
collection covers what any of its subcovers covers. -/
theorem Covers.mono {X : Type u} {C D : Collection X} {S : Set X}
    (hC : C.Covers S) (hCD : C ⊆ D) : D.Covers S := by
  sorry

/-- A collection that covers a set covers each of its subsets. -/
theorem Covers.subset {X : Type u} {C : Collection X} {S T : Set X}
    (hT : C.Covers T) (hST : S ⊆ T) : C.Covers S := by
  sorry

-- ## 4. Putting covers together

/-- Two covers taken together cover the union of the two sets. -/
theorem Covers.union {X : Type u} {C D : Collection X} {S T : Set X}
    (hS : C.Covers S) (hT : D.Covers T) : (C ∪ D).Covers (S ∪ T) := by
  sorry

/-- If `C` covers `S` and `D` covers every member of `C`, then `D` covers
`S`. -/
theorem Covers.trans {X : Type u} {C D : Collection X} {S : Set X}
    (hC : C.Covers S) (hD : ∀ T, T ∈ C → D.Covers T) : D.Covers S := by
  sorry

-- ## 5. Families

/-- The sets of a family cover `S` exactly when `S` lies in the union of the
family. -/
theorem covers_range_iff {X : Type u} {I : Type v} (F : Family I X) {S : Set X} :
    (Family.range F).Covers S ↔ S ⊆ (⋃ i, F i) := by
  sorry

end Collection

end Aim
