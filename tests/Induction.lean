import Aim.Induction.GeneratedSet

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
