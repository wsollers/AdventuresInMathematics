import Aim.Algebra.Structures.Monoid
import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Functions.Theorems.Operation

/-! Checks for the general laws of a binary operation in
`Aim/Algebra/Laws/Operation.lean`: that a bundle gives the general laws of
its addition and multiplication, that any operation can be chosen as the
addition, that the operation certificate applies, and a non-example for the
identity. These check definitions, not learner theorem exercises. -/

open scoped Aim

universe u

-- ## A bundle gives the general laws

/-- In an additive monoid, `0` is the identity of addition. -/
example {X : Type u} [Aim.AddMonoid X] :
    (Aim.addition X).IsIdentity 0 := by
  exact Aim.isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩

/-- In an additive monoid, addition is associative. -/
example {X : Type u} [Aim.AddMonoid X] : (Aim.addition X).Associative := by
  exact Aim.isAddAssoc_iff.mp inferInstance

/-- In a commutative semiring, multiplication distributes over addition. -/
example {X : Type u} [Aim.CommSemiring X] :
    (Aim.multiplication X).DistributiveOver (Aim.addition X) := by
  exact ⟨Aim.isMulAdd_iff.mp inferInstance, Aim.isAddMul_iff.mp inferInstance⟩

/-- In a commutative semiring, `0` is the absorbing element of
multiplication. -/
example {X : Type u} [Aim.CommSemiring X] :
    (Aim.multiplication X).IsAbsorbing 0 := by
  exact Aim.isAbsorbing_zero_iff.mpr ⟨inferInstance, inferInstance⟩

-- ## The general law is the law at the notation

/-- A general law closes a goal written with `+` by `exact`. -/
example {X : Type u} [Zero X] [Add X] (a : X)
    (h : (Aim.addition X).IsRightIdentity 0) : a + 0 = a := by
  exact h a

/-- To rewrite with a general law, restate it in the goal's words first. -/
example {X : Type u} [Zero X] [Add X] (a b : X)
    (h : (Aim.addition X).IsRightIdentity 0) (hab : a = b) : a + 0 = b := by
  have h0 : a + 0 = a := h a
  rw [h0]
  exact hab

-- ## Any operation can be chosen as the addition

/-- An addition on `X` is a binary operation on `X` that is written `+`. -/
example {X : Type u} (op : Aim.BinaryOperation X) : Add X := by
  exact ⟨op⟩

-- ## The operation certificate

/-- The addition of any type is total. -/
example {X : Type u} [Add X] : (Aim.addition X).toRelation.Total := by
  exact (Aim.addition X).toRelation_total

/-- The addition of any type is single-valued. -/
example {X : Type u} [Add X] : (Aim.addition X).toRelation.SingleValued := by
  exact (Aim.addition X).toRelation_singleValued

-- ## Non-example for the identity

/-- "Take the second." Every element is a left identity of this operation
and it has no identity, so the left law alone does not pick out one
element. -/
def second : Aim.BinaryOperation Bool := fun _ b => b

/-- Every element is a left identity of `second`. -/
example (e : Bool) : second.IsLeftIdentity e := by
  intro a
  rfl

/-- `second` has no identity. -/
example : ¬ second.HasIdentity := by
  intro h
  obtain ⟨e, he⟩ := h
  have ht : second true e = true := he.2 true
  have hf : second false e = false := he.2 false
  have h1 : e = true := ht
  have h2 : e = false := hf
  rw [h1] at h2
  exact Bool.noConfusion h2
