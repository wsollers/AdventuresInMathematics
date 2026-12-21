/-! # The typed set

Only this construction uses the predicate representation. The public
operations and notation live in `Aim.SetTheory.Set`.
-/

namespace Aim

universe u

/-- A typed set is a predicate on its element type. -/
def TypedSet (X : Type u) : Type u := X → Prop

namespace TypedSet

/-- Regard a predicate as a typed set. -/
def ofPredicate {X : Type u} (p : X → Prop) : TypedSet X := p

instance {X : Type u} : Membership X (TypedSet X) := ⟨fun S x => S x⟩

theorem mem_ofPredicate {X : Type u} (p : X → Prop) (x : X) :
    x ∈ ofPredicate p ↔ p x := by
  rfl

theorem ext {X : Type u} {S T : TypedSet X}
    (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  funext x
  exact propext (h x)

end TypedSet
end Aim
