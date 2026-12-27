import Aim.Relations.Mappings.Interface.Mapping
import Aim.Relations.Functions.Theorems.Pullback

/-!
# Involutions and pullbacks on specified sets

Run `lake env lean validation/lean/FunctionPullbacks.lean`.
The guards check definitions. The remaining checks test the types of
the learner exercises without assuming that their proofs are complete.
-/

namespace Aim

universe u v

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    [SetModel (X × X)] [SetModel (Y × Y)] [SetModel (X × Y)]
    {A : Set X} {B : Set Y}
    (g : Mapping A A) (f : Mapping A B) (R : Relation Y Y)

#guard_expr g.Involutive =~ Involutive g.toSubtype
#guard_expr f.pullback R =~ Relation.ofPredicate (fun x y =>
    ∃ a b : Y, (x, a) ∈ f.graph ∧ (y, b) ∈ f.graph ∧ (a, b) ∈ R)

variable (hg : g.Involutive) (a b : {x : X // x ∈ A})

#check (hg.injective : g.Injective)
#check (hg.surjective : g.Surjective)
#check (hg.bijective : g.Bijective)
#check (hg.inverse_eq_self : Mapping.inverse g hg.bijective = g)
#check (f.pullback_subset_prod R : f.pullback R ⊆ A ×ˢ A)
#check (f.mem_pullback_iff (R := R) a b :
    (a.val, b.val) ∈ f.pullback R ↔ ((f.toFun a).val, (f.toFun b).val) ∈ R)
#check (Relation.inverse_involutive (X := Y) R : R.inverse.inverse = R)

end Aim
