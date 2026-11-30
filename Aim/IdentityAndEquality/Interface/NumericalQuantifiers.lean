import Aim.IdentityAndEquality.Interface.Identity

/-!
# Numerical Quantifiers

Tarski's finite numerical quantifiers that can be stated before developing a
general theory of relations.
-/

namespace Aim

universe u

/-- At least one object satisfies `P`. -/
def AtLeastOne {X : Type u} (P : X → Prop) : Prop :=
  ∃ x, P x

/-- At most one object satisfies `P`, measured using identity `I`. -/
def AtMostOne {X : Type u} (I : X → X → Prop) (P : X → Prop) : Prop :=
  ∀ x y, P x → P y → I x y

/-- Exactly one object satisfies `P`. -/
def ExactlyOne {X : Type u} (I : X → X → Prop) (P : X → Prop) : Prop :=
  AtLeastOne P ∧ AtMostOne I P

/-- At least two different objects satisfy `P`. -/
def AtLeastTwo {X : Type u} (I : X → X → Prop) (P : X → Prop) : Prop :=
  ∃ x y, P x ∧ P y ∧ Different I x y

end Aim
