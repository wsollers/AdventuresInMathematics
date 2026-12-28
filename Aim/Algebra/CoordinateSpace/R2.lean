/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.VectorOperations
import Aim.Algebra.Structures.VectorSpace

/-!
# The first vector space: `R2`

`R2 F` is the set of vectors with two entries in a complete ordered field
`F`. This file makes it a vector space over `F`. It is the first vector
space of the project. `R3` is the second, in `R3.lean`.

Nothing is proved here. Each law is a theorem of `VectorOperations.lean`,
stated there for vectors with any number of entries, and this file hands it
to the class that asks for it:

* four laws of addition give `IsAddComm`, `IsAddAssoc`, `IsZeroAdd` and
  `IsAddNegCancel` on `R2 F`;
* from those Lean assembles `AddCommGroup (R2 F)`, with the other laws of a
  group derived in `Aim/Algebra/Arithmetic/Subtraction/Basic.lean`;
* four laws of scalar multiplication give `VectorSpaces.R2`.

So "let `v` and `w` be vectors of `R2`" is `(v w : R2 F)`, the theorems
proved for every abelian group apply to them (`add_zero v`, `neg_neg v`,
`sub_self v`), and so will the theorems proved for every vector space.
-/

namespace Aim

universe u

-- ## Addition on `R2`: an abelian group

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsAddComm (R2 F) := ⟨Vector.add_comm⟩

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsAddAssoc (R2 F) := ⟨Vector.add_assoc⟩

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsZeroAdd (R2 F) := ⟨Vector.zero_add⟩

instance {F : Type u} [SetModel F] [CompleteOrderedField F] : IsAddNegCancel (R2 F) := ⟨Vector.add_neg⟩

/-- `R2` is an abelian group under addition of vectors. -/
instance R2.addCommGroup {F : Type u} [SetModel F] [CompleteOrderedField F] : AddCommGroup (R2 F) :=
  { }

-- ## The vector space

/-- `R2` is a vector space over its field of scalars. -/
instance VectorSpaces.R2 {F : Type u} [SetModel F] [CompleteOrderedField F] : VectorSpace F (R2 F) where
  smul_add := Vector.smul_add
  add_smul := Vector.add_smul
  mul_smul := Vector.mul_smul
  one_smul := Vector.one_smul

end Aim
