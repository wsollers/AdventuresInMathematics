/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.VectorOperations
import Aim.Relations.Functions.Interface.Function

/-!
# Translations in the plane

Translating a figure moves every point by the same vector. The membership
tests recover the original point by subtracting the shift.
-/

namespace Aim

universe u

variable {F : Type u} [Field F] [SetModel (Vector F 2)]
variable [SetModel (Vector F 2 × Vector F 2)]

/-- Move each point of `S` by the vector `d`. -/
def translateBy (d : Vector F 2) (S : Set (Vector F 2)) : Set (Vector F 2) :=
    image (fun p => p + d) S

/-- Move `(x, y)` to `(x + h, y)`. Positive `h` moves the figure right. -/
def horizontalTranslation (h : F) (S : Set (Vector F 2)) : Set (Vector F 2) :=
    translateBy (Vector.mk2 h 0) S

/-- Move `(x, y)` to `(x, y + k)`. Positive `k` moves the figure up. -/
def verticalTranslation (k : F) (S : Set (Vector F 2)) : Set (Vector F 2) :=
    translateBy (Vector.mk2 0 k) S

theorem mem_translateBy_iff (d p : Vector F 2) (S : Set (Vector F 2)) :
    p ∈ translateBy d S ↔ p - d ∈ S := by
    sorry

theorem mem_horizontalTranslation_iff (h x y : F) (S : Set (Vector F 2)) :
    Vector.mk2 x y ∈ horizontalTranslation h S ↔ Vector.mk2 (x - h) y ∈ S := by
    sorry

theorem mem_verticalTranslation_iff (k x y : F) (S : Set (Vector F 2)) :
    Vector.mk2 x y ∈ verticalTranslation k S ↔ Vector.mk2 x (y - k) ∈ S := by
    sorry

end Aim
