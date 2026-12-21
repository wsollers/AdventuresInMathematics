/-!
# The NBG set

Scaffold for the axiomatic construction of sets by the von Neumann–Bernays–Gödel
axioms. It declares the primitives only: the type of objects and membership.
The axioms and the theorems of NBG go here when that development starts
(SET-002).

In NBG the objects are classes. A set is a class that is a member of some
class, and a proper class is a class that is a member of none.

This construction sits beside the typed set and never replaces `Aim.Set`.
Other subjects import `Aim/SetTheory/`, never this file.

The certificate against the set contract is in `Satisfies/SetInterface.lean`.
The design is in `architecture/set-interfaces.md`.
-/

namespace Aim

/-- The objects of NBG. Every object is a class; the sets are the classes that
are members of some class. -/
axiom NBGSet : Type

namespace NBGSet

  /-- Membership, the primitive relation of NBG: `x` is a member of `A`. -/
  axiom Mem (x A : NBGSet) : Prop

  instance : Membership NBGSet NBGSet where
    mem := fun A x => Mem x A

  example (a A : NBGSet) (h : a ∈ A) : a ∈ A := by
    exact h

end NBGSet

end Aim
