import Aim.SetTheory.Theorems.Powerset
import Aim.SetTheory.Theorems.IndexSets
import Aim.SetTheory.Theorems.SymmetricDifference
import Aim.SetTheory.Interface.Class

/-! Notation checks: inferred and explicit binders, nesting, scope, precedence,
separation, and how goals are displayed. The last part checks that a
collection and a class are sets, so the set lemmas apply to them as stated.
These check syntax against definitions, not learner theorem exercises. -/

open scoped Aim

-- ## Indexed union and intersection

example {X I : Type} (F : I → Aim.Set X) :
    (⋃ i, F i) = Aim.Set.iUnion F := by
  rfl

example {X I : Type} (F : I → Aim.Set X) :
    (⋂ (i : I), F i) = Aim.Set.iInter F := by
  rfl

example {X I : Type} (F : I → Aim.Set X) :
    (⋃ (i : I), F i) = Aim.Set.iUnion F := by
  rfl

example {X I : Type} (F : I → Aim.Set X) :
    (⋂ i, F i) = Aim.Set.iInter F := by
  rfl

example {X I J : Type} (F : I → J → Aim.Set X) :
    (⋃ i, ⋂ j, F i j) = Aim.Set.iUnion (fun i => Aim.Set.iInter (F i)) := by
  rfl

-- The body of `⋃ i,` extends to the right: it takes the whole intersection.
example {X I : Type} (F : I → Aim.Set X) (S : Aim.Set X) :
    (⋃ i, F i ∩ S) = Aim.Set.iUnion (fun i => F i ∩ S) := by
  rfl

example {X I : Type} (F : I → Aim.Set X) (x : X) :
    x ∈ (⋃ i, F i) ↔ ∃ i, x ∈ F i := by
  rw [Aim.Set.mem_iUnion_iff]

-- ## Union and intersection over a set of indices

example {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X) :
    (⋃ i ∈ J, F i) = Aim.Set.biUnion J F := by
  rfl

example {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X) :
    (⋂ i ∈ J, F i) = Aim.Set.biInter J F := by
  rfl

-- The set of indices is a whole term, and the body extends to the right.
example {X I : Type} (J K : Aim.Set I) (F : I → Aim.Set X) (S : Aim.Set X) :
    (⋃ i ∈ J ∪ K, F i ∩ S) = Aim.Set.biUnion (J ∪ K) (fun i => F i ∩ S) := by
  rfl

-- The index may be a set.
example {X : Type} (C : Aim.Collection X) :
    (⋂ S ∈ C, Sᶜ) = Aim.Set.biInter C (fun S => Sᶜ) := by
  rfl

example {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X) (x : X) (i : I)
    (hi : i ∈ J) (hx : x ∈ F i) : x ∈ (⋃ j ∈ J, F j) := by
  rw [Aim.Set.mem_biUnion_iff]
  exact ⟨i, hi, hx⟩

/-- info: ∀ {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X) (T : Aim.Set X), (⋃ i ∈ J, F i) ⊆ T : Prop -/
#guard_msgs in
#check ∀ {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X) (T : Aim.Set X), (⋃ i ∈ J, F i) ⊆ T

-- A named family is displayed with a bound index.
/-- info: ∀ {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X), (⋃ i ∈ J, F i) = ⋂ i ∈ J, F i : Prop -/
#guard_msgs in
#check ∀ {X I : Type} (J : Aim.Set I) (F : I → Aim.Set X), Aim.Set.biUnion J F = Aim.Set.biInter J F

/-- info: ∀ {X : Type} (C : Aim.Collection X), (⋃₀ C)ᶜ = ⋂ S ∈ C, Sᶜ : Prop -/
#guard_msgs in
#check ∀ {X : Type} (C : Aim.Collection X), (⋃₀ C)ᶜ = (⋂ S ∈ C, Sᶜ)

-- ## Union and intersection of a collection, and complement

-- `⋃₀` binds tighter than `∩` and `⊆`; `ᶜ` binds tighter than everything.
example {X : Type} (C : Aim.Set (Aim.Set X)) (S : Aim.Set X) :
    ⋃₀ C ∩ S = (Aim.Set.sUnion C) ∩ S := by
  rfl

example {X : Type} (C : Aim.Set (Aim.Set X)) (T : Aim.Set X) :
    (⋂₀ C ⊆ T) = (Aim.Set.sInter C ⊆ T) := by
  rfl

example {X : Type} (C : Aim.Set (Aim.Set X)) :
    (⋂₀ C)ᶜ = Aim.Set.compl (Aim.Set.sInter C) := by
  rfl

example {X : Type} (S T : Aim.Set X) :
    S ∩ Tᶜ = S ∩ (Aim.Set.compl T) := by
  rfl

example {X : Type} (S : Aim.Set X) :
    Sᶜᶜ = Aim.Set.compl (Aim.Set.compl S) := by
  rfl

-- ## Symmetric difference and power set

example {X : Type} (S T : Aim.Set X) :
    S ∆ T = Aim.Set.symmDiff S T := by
  rfl

-- `∩` binds tighter than `∆`, as a product binds tighter than a sum.
example {X : Type} (S T U : Aim.Set X) :
    S ∩ T ∆ U = (S ∩ T) ∆ U := by
  rfl

example {X : Type} (S T U : Aim.Set X) :
    S ∆ T ∩ U = S ∆ (T ∩ U) := by
  rfl

example {X : Type} (S T : Aim.Set X) :
    S ∆ Tᶜ = Aim.Set.symmDiff S (Aim.Set.compl T) := by
  rfl

example {X : Type} (S : Aim.Set X) :
    𝒫 S = Aim.Set.powerset S := by
  rfl

-- `𝒫` binds tighter than `∩`, and nests with `⋃₀` without parentheses.
example {X : Type} (S T : Aim.Set X) :
    𝒫 S ∩ 𝒫 T = (Aim.Set.powerset S) ∩ (Aim.Set.powerset T) := by
  rfl

example {X : Type} (S : Aim.Set X) :
    ⋃₀ 𝒫 S = Aim.Set.sUnion (Aim.Set.powerset S) := by
  rfl

example {X : Type} (C : Aim.Collection X) :
    𝒫 ⋃₀ C = Aim.Set.powerset (Aim.Set.sUnion C) := by
  rfl

/-- info: ∀ {X : Type} (S T : Aim.Set X), 𝒫 (S ∆ T) ⊆ 𝒫 (S ∪ T) : Prop -/
#guard_msgs in
#check ∀ {X : Type} (S T : Aim.Set X), 𝒫 (S ∆ T) ⊆ 𝒫 (S ∪ T)

-- ## Set-builder, separation, and finite sets

example {X : Type} (p : X → Prop) :
    {x | p x} = Aim.setOf p := by
  rfl

example {X : Type} (A : Aim.Set X) (p : X → Prop) :
    {x ∈ A | p x} = {x | x ∈ A ∧ p x} := by
  rfl

example {X : Type} (A : Aim.Set X) (p : X → Prop) (x : X) :
    x ∈ {y ∈ A | p y} ↔ x ∈ A ∧ p x := by
  rw [Aim.Set.mem_setOf_iff]

example {X : Type} (a b : X) :
    a ∈ ({a, b} : Aim.Set X) := by
  rw [Aim.Set.mem_insert_iff]
  left
  rfl

-- ## Display

/-- info: ∀ {X I : Type} (F : I → Aim.Set X) (T : Aim.Set X), (⋃ i, F i) ⊆ T : Prop -/
#guard_msgs in
#check ∀ {X I : Type} (F : I → Aim.Set X) (T : Aim.Set X), (⋃ i, F i) ⊆ T

-- A named family is displayed with a bound index.
/-- info: ∀ {X I : Type} (F : I → Aim.Set X), (⋃ i, F i) = ⋂ i, F i : Prop -/
#guard_msgs in
#check ∀ {X I : Type} (F : I → Aim.Set X), Aim.Set.iUnion F = Aim.Set.iInter F

/-- info: ∀ {X : Type} (A : Aim.Set X) (p : X → Prop), {x ∈ A | p x} ⊆ {x | p x} : Prop -/
#guard_msgs in
#check ∀ {X : Type} (A : Aim.Set X) (p : X → Prop), {x ∈ A | p x} ⊆ {x | p x}

/-- info: ∀ {X : Type} (C : Aim.Set (Aim.Set X)) (S : Aim.Set X), ⋃₀ C ∩ Sᶜ ⊆ ⋂₀ C : Prop -/
#guard_msgs in
#check ∀ {X : Type} (C : Aim.Set (Aim.Set X)) (S : Aim.Set X), ⋃₀ C ∩ Sᶜ ⊆ ⋂₀ C

-- ## A collection and a class are sets

-- A hypothesis about membership in a collection rewrites a goal produced by
-- a set lemma.
example {X : Type} (C : Aim.Collection X) (S T : Aim.Set X) (x : X) (hx : x ∈ S)
    (h : S ∈ C ↔ S = T) (hS : S = T) : x ∈ C.unionAll := by
  rw [Aim.Set.mem_sUnion_iff]
  refine ⟨S, ?_, hx⟩
  rw [h]
  exact hS

example {X : Type} (C D : Aim.Collection X) (h : C ⊆ D) :
    ∀ S, S ∈ C → S ∈ D := by
  rw [Aim.Set.subset_def] at h
  exact h

example {X : Type} (C D : Aim.Collection X) :
    C ∪ D = D ∪ C := by
  exact Aim.Set.union_comm C D

example {X I : Type} (F : Aim.Family I X) (x : X) (i : I) (hx : x ∈ F i) :
    x ∈ F.unionAll := by
  rw [Aim.Set.mem_iUnion_iff]
  exact ⟨i, hx⟩

example {X : Type} (C D : Aim.Class X) :
    C ∩ D = D ∩ C := by
  exact Aim.Set.inter_comm C D

example {V : Type} [Membership V V] (a x : V) :
    x ∈ Aim.Class.extension a ↔ x ∈ a := by
  unfold Aim.Class.extension
  rw [Aim.Set.mem_setOf_iff]
