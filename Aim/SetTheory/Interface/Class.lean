import Aim.SetTheory.Interface.Set

/-!
# Classes

A class is the things satisfying a predicate. Comprehension always produces a
class; whether that class is a set depends on the construction:

* in the typed construction every class is a set, so `Class X` is `Set X`;
* in ZFC a class is a property of sets, and it is a set when some set has
  exactly its members;
* in NBG the classes are the objects, and a set is a class that is a member
  of some class.

`Class` is therefore an abbreviation of `Set`: every set operation and every
set theorem applies to a class as stated. The distinction between a
represented class and a proper class needs a universe whose objects are
themselves sets, that is, a type `V` with membership between its own
elements.
-/

namespace Aim

universe u

/-- A class of objects of `X`: the things satisfying a predicate on `X`. -/
abbrev Class (X : Type u) : Type u :=
  Set X

namespace Class

/-- The class of members of a foundational object. -/
def extension {V : Type u} [Membership V V] (a : V) : Class V :=
  {x | x ∈ a}

/-- A class is represented when it is the extension of some foundational object. -/
def IsRepresented {V : Type u} [Membership V V] (C : Class V) : Prop :=
  ∃ a : V, extension a = C

/-- A proper class is not represented by any foundational object. -/
def IsProper {V : Type u} [Membership V V] (C : Class V) : Prop :=
  ¬IsRepresented C

end Class

end Aim
