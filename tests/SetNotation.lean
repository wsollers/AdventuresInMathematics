import Aim.SetTheory.Theorems.Indexed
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
