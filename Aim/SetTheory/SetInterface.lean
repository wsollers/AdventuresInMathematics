/-!
# Minimal Set Interface

An extensional set representation with comprehension. Set operations are derived
from comprehension rather than supplied as independent axioms. This interface
does not assume natural numbers, lists, or a universe of foundational sets.
-/

namespace Aim

universe u v

/-- The laws required of a representation `S` of subsets of `X`. -/
class SetInterface (X : Type u) (S : Type v) [Membership X S] where
  ofPredicate : (X → Prop) → S
  mem_ofPredicate : ∀ (p : X → Prop) (x : X), x ∈ ofPredicate p ↔ p x
  ext : ∀ {S₁ S₂ : S}, (∀ x, x ∈ S₁ ↔ x ∈ S₂) → S₁ = S₂

end Aim
