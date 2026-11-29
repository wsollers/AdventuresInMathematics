import Aim.SetTheory.Constructions.TypedSet.TypedSet
import Aim.SetTheory.Interface.SetInterface

/-! # The Typed Set Satisfies the Set Interface

The three primitives of the typed construction are the three fields of the
contract: set-builder, its membership law, and extensionality. -/

namespace Aim

universe u

/-- The typed set supplies the common contract. -/
instance {X : Type u} : SetInterface X (Set X) where
  ofPredicate := setOf
  mem_ofPredicate := by
    intro p x
    exact Set.mem_setOf_iff
  ext := by
    intro S T h
    exact Set.ext h

end Aim
