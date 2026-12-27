import Aim.Relations.Mappings.Interface.Mapping
import Aim.Relations.Functions.Theorems.Involutive

/-! # Native functions as mappings: identity, composition and bijectivity -/

namespace Aim

universe u v w

namespace Mapping

variable {X : Type u} [SetModel X]

theorem ofLean_id [SetModel (X × X)] :
    ofLean (fun x : X => x) = id (Set.univ : Set X) := by
    sorry

theorem ofLean_comp {Y : Type v} {Z : Type w} [SetModel Y] [SetModel Z]
    [SetModel (X × Y)] [SetModel (Y × Z)] [SetModel (X × Z)] (g : Y → Z) (f : X → Y) :
    ofLean (g ∘ f) = (ofLean g).comp (ofLean f) := by
    sorry

/-- The mapping of a Lean function is bijective exactly when the function
takes different values at different elements and takes every value.

This joins the two ways of saying it. A statement about a function `f`, such
as a translation, can be written with elements and read as a statement about
the mapping, so it need not be stated twice. -/
theorem ofLean_bijective_iff {Y : Type v} [SetModel Y] [SetModel (X × Y)] (f : X → Y) :
    (ofLean f).Bijective ↔ (∀ a b, f a = f b → a = b) ∧ ∀ y, ∃ x, f x = y := by
    sorry

end Mapping

/-- An involution gives a bijection of the universal set with itself. -/
theorem Involutive.bijective {X : Type u} [SetModel X] [SetModel (X × X)]
    {f : X → X} (hf : Involutive f) : (Mapping.ofLean f).Bijective := by
    sorry

end Aim
