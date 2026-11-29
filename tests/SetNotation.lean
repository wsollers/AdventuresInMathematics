import Aim.SetTheory.Theorems.Membership

/-! Notation checks: inferred and explicit binders, nesting, scope, and precedence.
These check syntax against definitions, not learner theorem exercises. -/

open scoped Aim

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

example {X : Type} (C : Aim.Set (Aim.Set X)) (S : Aim.Set X) :
    (⋃₀ C) ∩ S = Aim.Set.sUnion C ∩ S := by
  rfl

example {X : Type} (C : Aim.Set (Aim.Set X)) :
    (⋂₀ C)ᶜ = Aim.Set.compl (Aim.Set.sInter C) := by
  rfl

example {X I : Type} (F : I → Aim.Set X) (x : X) :
    x ∈ (⋃ i, F i) ↔ ∃ i, x ∈ F i := by
  rw [Aim.Set.mem_iUnion_iff]
