import Aim.Induction.GeneratedSet
import Aim.Induction.GeneratedFrom

/-! Checks for generated sets: what `generatedSet` denotes, and that the two
definitions have the shape their statements use. These check definitions,
not learner theorem exercises. -/

open scoped Aim

universe u

-- The generated set is the intersection of the sets closed under `F`.
example {X : Type u} (F : Aim.Set X → Aim.Set X) :
    Aim.generatedSet F = ⋂₀ {S | F S ⊆ S} := by
  rfl

-- An operator that ignores its argument is monotone.
example {X : Type u} (T : Aim.Set X) (F : Aim.Set X → Aim.Set X)
    (hF : ∀ S : Aim.Set X, F S = T) :
    Aim.IsMonotoneOperator F := by
  intro S S' _
  rw [hF S, hF S']
  exact Aim.Set.subset_refl T

-- The identity operator is monotone.
example {X : Type u} (F : Aim.Set X → Aim.Set X) (hF : ∀ S : Aim.Set X, F S = S) :
    Aim.IsMonotoneOperator F := by
  intro S T hST
  rw [hF S, hF T]
  exact hST

-- The generated set is a set of elements of the same type.
example {X : Type u} (F : Aim.Set X → Aim.Set X) : Aim.Set X :=
  Aim.generatedSet F

-- ## Generated from a start along a step

-- The set generated from `a` along `R` is a generated set: its operator is
-- one step from a set.
example {X : Type u} (a : X) (R : Aim.Relation X X) :
    Aim.generatedFrom a R = Aim.generatedSet (Aim.stepFrom a R) := by
  rfl

-- One step from `S` is the start together with what `R` reaches from `S`.
example {X : Type u} (a : X) (R : Aim.Relation X X) (S : Aim.Set X) :
    Aim.stepFrom a R S = {y | y = a ∨ ∃ x : X, x ∈ S ∧ (x, y) ∈ R} := by
  rfl
