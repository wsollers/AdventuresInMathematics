import Aim.SetTheory.Set
import Mathlib.Data.Set.Basic
import Mathlib.Order.SetNotation

/-!
# Set Validation

Compare the certified default implementation with Mathlib. The indexed
operations are compared by membership to allow different definitions.
-/

namespace AimMathlibValidation.Set

universe u v

/-- Regard a project set as a Mathlib set. -/
def toMathlib {X : Type u} (S : Aim.Set X) : _root_.Set X :=
  S

/-- Regard a Mathlib set as a project set. -/
def fromMathlib {X : Type u} (S : _root_.Set X) : Aim.Set X :=
  S

theorem fromMathlib_toMathlib {X : Type u} (S : Aim.Set X) :
    fromMathlib (toMathlib S) = S := by
  rfl

theorem toMathlib_fromMathlib {X : Type u} (S : _root_.Set X) :
    toMathlib (fromMathlib S) = S := by
  rfl

variable {X : Type u} {I : Type v}

theorem mem_toMathlib (S : Aim.Set X) (x : X) :
    x ∈ toMathlib S ↔ x ∈ S := by
  rfl

theorem subset_iff (S T : Aim.Set X) :
    toMathlib S ⊆ toMathlib T ↔ S ⊆ T := by
  rfl

theorem empty : toMathlib (∅ : Aim.Set X) = ∅ := by
  rfl

theorem univ : toMathlib (Aim.Set.univ : Aim.Set X) = Set.univ := by
  rfl

theorem union (S T : Aim.Set X) :
    toMathlib (S ∪ T) = toMathlib S ∪ toMathlib T := by
  rfl

theorem inter (S T : Aim.Set X) :
    toMathlib (S ∩ T) = toMathlib S ∩ toMathlib T := by
  rfl

theorem diff (S T : Aim.Set X) :
    toMathlib (S \ T) = toMathlib S \ toMathlib T := by
  rfl

theorem compl (S : Aim.Set X) :
    toMathlib (Aim.Set.compl S) = (toMathlib S)ᶜ := by
  rfl

theorem iUnion (F : I → Aim.Set X) :
    toMathlib (Aim.Set.iUnion F) = ⋃ i, toMathlib (F i) := by
  apply Set.ext
  intro x
  rw [Set.mem_iUnion]
  rfl

theorem iInter (F : I → Aim.Set X) :
    toMathlib (Aim.Set.iInter F) = ⋂ i, toMathlib (F i) := by
  apply Set.ext
  intro x
  rw [Set.mem_iInter]
  rfl

theorem biUnion (J : Aim.Set I) (F : I → Aim.Set X) :
    toMathlib (Aim.Set.biUnion J F) = ⋃ i ∈ toMathlib J, toMathlib (F i) := by
  apply Set.ext
  intro x
  simp only [Set.mem_iUnion, exists_prop]
  rfl

theorem biInter (J : Aim.Set I) (F : I → Aim.Set X) :
    toMathlib (Aim.Set.biInter J F) = ⋂ i ∈ toMathlib J, toMathlib (F i) := by
  apply Set.ext
  intro x
  simp only [Set.mem_iInter]
  rfl

/-- Transport both levels of membership. -/
def collection (C : Aim.Set (Aim.Set X)) : Set (Set X) :=
  {S | fromMathlib S ∈ C}

theorem sUnion (C : Aim.Set (Aim.Set X)) :
    toMathlib (Aim.Set.sUnion C) = ⋃₀ collection C := by
  apply Set.ext
  intro x
  rw [Set.mem_sUnion]
  rfl

theorem sInter (C : Aim.Set (Aim.Set X)) :
    toMathlib (Aim.Set.sInter C) = ⋂₀ collection C := by
  apply Set.ext
  intro x
  rw [Set.mem_sInter]
  rfl

end AimMathlibValidation.Set
