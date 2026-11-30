/-!
# Identity Interface

Identity is characterized by Leibniz's law: identical objects have every
property in common, and objects with every property in common are identical.

Reflexivity, symmetry, and transitivity are consequences of this interface,
not fields of a relation-like structure.

The interface has one model on each type: `Identity.iff_eq` proves that any
relation satisfying Leibniz's law is Lean's `=`. So the rest of the project
states its mathematics with `=`, and no theorem outside this folder carries
an `[Identity I]` assumption.
-/

namespace Aim

universe u

/-- `x` and `y` are different when they are not identical according to `I`. -/
def Different {X : Type u} (I : X → X → Prop) (x y : X) : Prop :=
  ¬ I x y

/--
Leibniz's law: `x` is identical to `y` exactly when each has every property
the other has.
-/
def LeibnizLaw {X : Type u} (I : X → X → Prop) : Prop :=
  ∀ x y, I x y ↔
    ((∀ P : X → Prop, P y → P x) ∧ (∀ P : X → Prop, P x → P y))

/-- A candidate identity relation satisfying Leibniz's law. -/
class Identity {X : Type u} (I : X → X → Prop) : Prop where
  leibniz : LeibnizLaw I

end Aim
