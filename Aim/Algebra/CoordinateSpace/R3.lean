/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.VectorOperations
import Aim.Algebra.Structures.VectorSpace

/-!
# The second vector space: `R3`

`R3 F` is the set of vectors with three entries in a complete ordered field
`F`. This file makes it a vector space over `F`, in the same way as
`R2.lean` does for `R2`.

Nothing is proved here. Each law is a theorem of `VectorOperations.lean`,
stated there for vectors with any number of entries, and this file hands it
to the class that asks for it:

* four laws of addition give `IsAddComm`, `IsAddAssoc`, `IsZeroAdd` and
  `IsAddNegCancel` on `R3 F`;
* from those Lean assembles `AddCommGroup (R3 F)`;
* four laws of scalar multiplication give `VectorSpaces.R3`.

So "let `v` and `w` be vectors of `R3`" is `(v w : R3 F)`, and the theorems
proved for every abelian group and for every vector space apply to them.
The eight theorems handed over are the same eight that `R2` uses, so `R3`
adds no proof of its own to write.

The cross product, `R3.cross`, is in `CoordinateSpace.lean`. It is not part
of the vector space structure.
-/

namespace Aim

universe u

-- ## Addition on `R3`: an abelian group

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsAddComm (R3 F) := ⟨Vector.add_comm⟩

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsAddAssoc (R3 F) := ⟨Vector.add_assoc⟩

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsZeroAdd (R3 F) := ⟨Vector.zero_add⟩

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsAddNegCancel (R3 F) := ⟨Vector.add_neg⟩

/-- `R3` is an abelian group under addition of vectors. -/
instance R3.addCommGroup {F : Type u} [SetModel F] [CompleteOrderedField F] : AddCommGroup (R3 F) :=
  { }

-- ## The vector space

/-- `R3` is a vector space over its field of scalars. -/
instance VectorSpaces.R3 {F : Type u} [SetModel F] [CompleteOrderedField F] : VectorSpace F (R3 F) where
  smul_add := Vector.smul_add
  add_smul := Vector.add_smul
  mul_smul := Vector.mul_smul
  one_smul := Vector.one_smul

end Aim
