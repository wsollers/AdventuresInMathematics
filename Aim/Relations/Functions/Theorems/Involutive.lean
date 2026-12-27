import Aim.Relations.Functions.Interface.Involutive

/-!
# Involutions of a type

The statement about certified bijections is in Mappings/Theorems/Mapping.
-/

namespace Aim

universe u

variable {X : Type u} {f : X → X}

/-- An involution is its own inverse under composition. -/
theorem involutive_iff_comp_self : Involutive f ↔ f ∘ f = id := by
    sorry

/-- An involution takes distinct inputs to distinct outputs. -/
theorem Involutive.injective (hf : Involutive f) {a b : X} (h : f a = f b) :
    a = b := by
    sorry

/-- Every element is a value of an involution. -/
theorem Involutive.surjective (hf : Involutive f) (y : X) :
    ∃ x : X, f x = y := by
    sorry

end Aim
