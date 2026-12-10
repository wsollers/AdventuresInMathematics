/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field
import Aim.Algebra.Structures.Group

/-!
# Vector spaces

A vector space over a field `F` is an abelian group `V` together with a
scalar multiplication `a • v`. "Let `V` be a vector space over `F`" is
written `[Field F] [AddCommGroup V] [VectorSpace F V]`. The class holds only
the four axioms that mention scalars; the axioms of addition are the ones of
`AddCommGroup`. This is the decision of 7 December 2026 in
`architecture/spaces-and-euclidean-notes.md`, under "Vector space".

`SMul` and the notation `a • v` are Lean's own, as `Add` and `+` are. The
project does not declare a second class with the same name.

This file is the interface. The first vector space is `VectorSpaces.R2`, in
`Aim/Algebra/CoordinateSpace/R2.lean`.
-/

namespace Aim

universe u v

/-- Scalar multiplication and its laws over a field. -/
class VectorSpace (F : Type u) (V : Type v) [Field F] [AddCommGroup V] extends SMul F V where
  /-- A scalar distributes over a sum of vectors. -/
  smul_add : ∀ (a : F) (v w : V), a • (v + w) = a • v + a • w
  /-- A vector distributes over a sum of scalars. -/
  add_smul : ∀ (a b : F) (v : V), (a + b) • v = a • v + b • v
  /-- Multiplying by a product of scalars is multiplying twice. -/
  mul_smul : ∀ (a b : F) (v : V), (a * b) • v = a • (b • v)
  /-- The scalar `1` changes nothing. -/
  one_smul : ∀ v : V, (1 : F) • v = v

end Aim
