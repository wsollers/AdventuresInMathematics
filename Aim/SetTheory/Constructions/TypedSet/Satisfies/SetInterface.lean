import Aim.SetTheory.Constructions.TypedSet.TypedSet
import Aim.SetTheory.SetModel

/-! # Certificate and default selection for the typed set -/

namespace Aim

universe u

instance {X : Type u} : SetInterface X (TypedSet X) where
  ofPredicate := TypedSet.ofPredicate
  mem_ofPredicate := TypedSet.mem_ofPredicate
  ext := TypedSet.ext

/-- Scoped selections take precedence over the default. -/
instance (priority := low) TypedSet.model (X : Type u) : SetModel X :=
  ⟨TypedSet X, inferInstance, inferInstance⟩

end Aim
