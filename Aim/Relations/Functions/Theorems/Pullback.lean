import Aim.Relations.Functions.Theorems.Function
import Aim.Relations.Relation.Theorems.Pullback

/-!
# Pullbacks along certified functions

For a function from A to B the pullback lives in A ×ˢ A. The identity
on A therefore recovers a relation exactly when it lies in A ×ˢ A.
-/

namespace Aim
namespace Function

universe u v w

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    [SetModel (X × X)] [SetModel (Y × Y)] [SetModel (X × Y)]
    {A : Set X} {B : Set Y} (f : Function A B) {R S : Relation Y Y}

theorem pullback_subset_prod (R : Relation Y Y) :
    f.pullback R ⊆ A ×ˢ A := by
    sorry

/-- For inputs in A, test the relation on their two evaluated outputs. -/
theorem mem_pullback_iff (a b : {x : X // x ∈ A}) :
    (a.val, b.val) ∈ f.pullback R ↔ ((f.toFun a).val, (f.toFun b).val) ∈ R := by
    sorry

/-- The two pullbacks agree when the source and target are whole types. -/
theorem ofLean_pullback (g : X → Y) (R : Relation Y Y) :
    (ofLean g).pullback R = R.pullback g := by
    sorry

theorem id_pullback {T : Relation X X} (h : T ⊆ A ×ˢ A) :
    (id A).pullback T = T := by
    sorry

theorem comp_pullback {Z : Type w} [SetModel Z] [SetModel (Z × Z)]
    [SetModel (Y × Z)] [SetModel (X × Z)] {C : Set Z}
    (g : Function B C) (T : Relation Z Z) :
    (g.comp f).pullback T = f.pullback (g.pullback T) := by
    sorry

theorem pullback_mono (h : R ⊆ S) :
    f.pullback R ⊆ f.pullback S := by
    sorry

theorem pullback_inverse (R : Relation Y Y) :
    f.pullback R.inverse = (f.pullback R).inverse := by
    sorry

/-- Pulling back equality on B relates inputs with equal outputs. -/
theorem pullback_diagonal [SetModel (Y × X)] :
    f.pullback (Graph.diagonal B) = f.kernel := by
    sorry

theorem pullback_isEquivalenceOn (h : R.IsEquivalenceOn B) :
    (f.pullback R).IsEquivalenceOn A := by
    sorry

/-- An involution recovers every relation on its source by two pullbacks. -/
theorem Involutive.pullback_pullback {g : Function A A} (hg : g.Involutive)
    {T : Relation X X} (h : T ⊆ A ×ˢ A) :
    g.pullback (g.pullback T) = T := by
    sorry

end Function
end Aim
