/-!
# Involutions

This file has no imports. A bare self-map needs no set model, graph or
certified mapping. Set theory states double complement directly.
-/

namespace Aim

universe u

/-- A function is an involution when applying it twice returns the input. -/
def Involutive {X : Type u} (f : X → X) : Prop :=
    ∀ x : X, f (f x) = x

end Aim
