import Aim.Relations.Mappings.Interface.Mapping

/-! # Native identity and composition as mappings -/

namespace Aim
namespace Mapping

universe u v w

variable {X : Type u} [SetModel X]

theorem ofLean_id [SetModel (X × X)] :
    ofLean (fun x : X => x) = id (Set.univ : Set X) := by
  sorry

theorem ofLean_comp {Y : Type v} {Z : Type w} [SetModel Y] [SetModel Z]
    [SetModel (X × Y)] [SetModel (Y × Z)] [SetModel (X × Z)] (g : Y → Z) (f : X → Y) :
    ofLean (g ∘ f) = (ofLean g).comp (ofLean f) := by
  sorry

end Mapping
end Aim
