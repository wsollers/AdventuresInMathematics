import Aim.Relations.Relation.Interface.Properties
import Aim.Relations.Relation.Theorems.Relation
import Aim.Relations.Functions.Interface.Involutive

/-!
# Pulling a binary relation back along a function

The function acts on both coordinates. Its domain and codomain need
no set models of their own until a law mentions sets of elements.
-/

namespace Aim
namespace Relation

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × X)] [SetModel (Y × Y)]
variable {R S : Relation Y Y} {f : X → Y}

theorem mem_pullback_iff {x y : X} :
    (x, y) ∈ R.pullback f ↔ (f x, f y) ∈ R := by
    sorry

theorem pullback_id (R : Relation X X) :
    R.pullback _root_.id = R := by
    sorry

/-- Pulling back along a composite reverses the order of the two maps. -/
theorem pullback_comp {Z : Type w} [SetModel (Z × Z)] (T : Relation Z Z)
    (g : Y → Z) (f : X → Y) :
    T.pullback (g ∘ f) = (T.pullback g).pullback f := by
    sorry

/-- Pulling back twice along an involution recovers the original relation. -/
theorem pullback_involutive {g : X → X} (hg : Involutive g) :
    Involutive (fun T : Relation X X => T.pullback g) := by
    sorry

theorem pullback_mono (f : X → Y) (h : R ⊆ S) :
    R.pullback f ⊆ S.pullback f := by
    sorry

/-- Exchanging the two coordinates commutes with pullback. -/
theorem pullback_inverse (R : Relation Y Y) (f : X → Y) :
    (R.pullback f).inverse = pullback R.inverse f := by
    sorry

theorem ReflexiveOn.pullback [SetModel X] [SetModel Y] {A : Set X} {B : Set Y}
    (h : R.ReflexiveOn B) (hf : ∀ x, x ∈ A → f x ∈ B) :
    (R.pullback f).ReflexiveOn A := by
    sorry

theorem Irreflexive.pullback (h : R.Irreflexive) (f : X → Y) :
    (R.pullback f).Irreflexive := by
    sorry

theorem Symmetric.pullback (h : R.Symmetric) (f : X → Y) :
    (R.pullback f).Symmetric := by
    sorry

theorem Asymmetric.pullback (h : R.Asymmetric) (f : X → Y) :
    (R.pullback f).Asymmetric := by
    sorry

theorem Transitive.pullback (h : R.Transitive) (f : X → Y) :
    (R.pullback f).Transitive := by
    sorry

/-- Antisymmetry gives equality of the images. Injectivity recovers
equality of the original elements. -/
theorem Antisymmetric.pullback (h : R.Antisymmetric) (hf : ∀ x y, f x = f y → x = y) :
    (R.pullback f).Antisymmetric := by
    sorry

end Relation
end Aim
