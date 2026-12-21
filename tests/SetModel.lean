import Aim.SetTheory.SetTheoryAggregator

/-! The same operations and theorem names work before, during and after
a ZFC section. Check the carriers by definitional equality so fallback to
the typed instance cannot silently satisfy the tests. -/

open Aim
open scoped Aim

universe u v

example {X : Type u} : Set X = TypedSet X := by rfl

example {X : Type u} [SetModel X] (S T : Set X) : S ∪ T = T ∪ S := by
  rw [Set.union_comm]

example {X : Type u} [SetModel X] [SetModel (Set X)] (S : Set X) :
    S ∈ 𝒫 S := by
  exact Set.mem_powerset_self S

section
open scoped Aim.ZFCSet

variable (A B : ZFCSet)

local notation "X₁" => ZFCSet.Members A
local notation "X₂" => ZFCSet.Members B

example : Set X₁ = ZFCSet.Subsets X₁ := by rfl
example : Collection X₁ = ZFCSet.Subsets (Set X₁) := by rfl
example : Set (Collection X₁) = ZFCSet.Subsets (Collection X₁) := by rfl
example : Set (X₁ × X₂) = ZFCSet.Subsets (X₁ × X₂) := by rfl
example : Set (X₁ × Set X₂) = ZFCSet.Subsets (X₁ × Set X₂) := by rfl
example : Class ZFCSet = TypedSet ZFCSet := by rfl
example : Set Nat = TypedSet Nat := by rfl

example (x : X₁) (S : Set X₁) : x ∈ S ↔ x.val ∈ S.val := by rfl

example (S : Set X₁) (C : Collection X₁) : S ∈ C ↔ S.val ∈ C.val := by rfl

example (x : X₁) (y : X₂) (P : Set (X₁ × X₂)) :
    (x, y) ∈ P ↔ ZFCSet.orderedPair x.val y.val ∈ P.val := by rfl

example (S T : Set X₁) : S ∪ T = T ∪ S := by
  exact Set.union_comm S T

example (C D : Collection X₁) : C ∩ D = D ∩ C := by
  rw [Collection.inter_comm]

example (S T : Set X₁) : S ∈ 𝒫 T ↔ S ⊆ T := by
  rw [Set.mem_powerset_iff]

example (S : Set X₁) : Sᶜᶜ = S := by
  exact S.compl_compl

example (x : X₁) (p : X₁ → Prop) : x ∈ {y | p y} ↔ p x := by
  rw [Set.mem_setOf_iff]

example (F : Family X₂ X₁) (J : Set X₂) (x : X₁) :
    x ∈ (⋃ i ∈ J, F i) ↔ ∃ i, i ∈ J ∧ x ∈ F i := by
  rw [Set.mem_biUnion_iff]

example {I : Type v} (F : Family I X₁) : ⋃₀ F.range = ⋃ i, F i := by
  exact Family.unionAll_range F

example (S : Set X₁) (T : Set X₂) (x : X₁) (y : X₂) :
    (x, y) ∈ S ×ˢ T ↔ x ∈ S ∧ y ∈ T := by
  rw [Set.mem_prod_iff]

end

example (A : ZFCSet) : Set (ZFCSet.Members A) = TypedSet (ZFCSet.Members A) := by rfl
