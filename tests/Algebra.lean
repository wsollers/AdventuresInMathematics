import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Structures.Group
import Aim.Algebra.Structures.Ring
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Arithmetic.Division.Field
import Aim.Algebra.Arithmetic.AbsoluteValue.AbsoluteValueAggregator
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Arithmetic.ArithmeticAggregator
import Aim.Algebra.Theorems.Ordered
import Aim.Algebra.Theorems.OrderedRing
import Aim.Algebra.Theorems.OrderedFieldLT
import Aim.Algebra.Theorems.OrderedFieldLE
import Aim.Algebra.Theorems.PositiveCone
import Aim.Algebra.Structures.Field

/-! Checks for the law classes and the bundles in `Aim/Algebra`: that the
bundles can be inhabited, that a bundle supplies each of its laws, and that
a field has every law of a commutative semiring with cancellation and of
an abelian group under `+`. These
check definitions and instances, not learner theorem exercises.

`M` is Lean's own `Nat` under a new name. It is a test object, not the
project's natural numbers: it shows only that the classes are not empty. -/

open scoped Aim

universe u

-- ## The bundles can be inhabited

/-- Lean's `Nat` under a new name, so that none of its own instances apply. -/
def M : Type := Nat

instance : Zero M := ⟨Nat.zero⟩
instance : One M := ⟨Nat.succ Nat.zero⟩
instance : Add M := ⟨Nat.add⟩
instance : Mul M := ⟨Nat.mul⟩

instance : Aim.AddCancelCommMonoid M where
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  add_left_cancel := fun _ _ _ h => Nat.add_left_cancel h
  add_right_cancel := fun _ _ _ h => Nat.add_right_cancel h

instance : Aim.CommSemiring M where
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_comm := Nat.mul_comm
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero

-- The `+` inside the bundle is the `+` that `M` already had.
example (a b : M) : (Aim.AddAssocMagma.toAdd.add a b : M) = a + b := by
  rfl

-- ## A bundle supplies each of its laws

example {X : Type u} [Aim.AddMonoid X] (a : X) : a + 0 = a := by
  exact Aim.IsAddZero.add_zero a

example {X : Type u} [Aim.AddMonoid X] (a : X) : 0 + a = a := by
  exact Aim.IsZeroAdd.zero_add a

example {X : Type u} [Aim.AddCancelCommMonoid X] (a b c : X) :
    a + b = a + c → b = c := by
  exact Aim.IsAddLeftCancel.add_left_cancel a b c

example {X : Type u} [Aim.CommSemiring X] (a : X) : a * 0 = 0 := by
  exact Aim.IsMulZero.mul_zero a

example {X : Type u} [Aim.CommSemiring X] (a b c : X) :
    (a + b) * c = a * c + b * c := by
  exact Aim.IsAddMul.add_mul a b c

-- `ac_rfl` works from a bundle.
example {X : Type u} [Aim.CommSemiring X] (a b c : X) :
    a + b + c = c + (b + a) := by
  ac_rfl

-- ## A field has the laws it is not given

-- The right identity, from the left identity and commutativity.
example {F : Type u} [Aim.Field F] (a : F) : a + 0 = a := by
  exact Aim.IsAddZero.add_zero a

-- Cancellation, from negation.
example {F : Type u} [Aim.Field F] (a b c : F) : b + a = c + a → b = c := by
  exact Aim.IsAddRightCancel.add_right_cancel a b c

-- Every law of a commutative semiring. No field is filled in by hand: each
-- law is a law of the commutative ring that `Field` extends.
example {F : Type u} [Aim.Field F] : Aim.CommSemiring F :=
  { }

example {F : Type u} [Aim.Field F] : Aim.AddCancelCommMonoid F :=
  { }

-- ## The group bundles can be inhabited

/-- Lean's `Int` under a new name, so that none of its own instances apply.
A test object, not the project's integers. -/
def Z : Type := Int

instance : Zero Z := ⟨Int.ofNat 0⟩
instance : Add Z := ⟨Int.add⟩
instance : Neg Z := ⟨Int.neg⟩

instance : Aim.AddCommGroup Z where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg_cancel := Int.add_right_neg
  neg_add_cancel := Int.add_left_neg

/-- The group with one element, written with `*`. -/
def T : Type := Unit

instance : One T := ⟨()⟩
instance : Mul T := ⟨fun _ _ => ()⟩
instance : Inv T := ⟨fun _ => ()⟩

instance : Aim.CommGroup T where
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_comm := fun _ _ => rfl
  mul_inv := fun _ => rfl
  inv_mul := fun _ => rfl

-- ## A group bundle supplies the bundles under it

example {X : Type u} [Aim.AddCommGroup X] : Aim.AddGroup X :=
  inferInstance

example {X : Type u} [Aim.AddCommGroup X] : Aim.AddCommMonoid X :=
  inferInstance

example {X : Type u} [Aim.AddGroup X] : Aim.AddMonoid X :=
  inferInstance

example {X : Type u} [Aim.CommGroup X] : Aim.Group X :=
  inferInstance

example {X : Type u} [Aim.CommGroup X] : Aim.CommMonoid X :=
  inferInstance

-- An abelian group reaches its monoid through the group and through the
-- commutative monoid. The two are the same monoid.
example {X : Type u} [inst : Aim.AddCommGroup X] :
    inst.toAddGroup.toAddMonoid = inst.toAddCommMonoid.toAddMonoid := by
  rfl

-- ## A group bundle supplies each of its laws

example {X : Type u} [Aim.AddGroup X] (a : X) : a + -a = 0 := by
  exact Aim.IsAddNegCancel.add_neg_cancel a

example {X : Type u} [Aim.AddGroup X] (a : X) : -a + a = 0 := by
  exact Aim.IsNegAddCancel.neg_add_cancel a

example {X : Type u} [Aim.Group X] (a : X) : a⁻¹ * a = 1 := by
  exact Aim.IsInvMul.inv_mul a

-- The lemmas proved from the laws apply to an abelian group.
example {X : Type u} [Aim.AddCommGroup X] (a : X) : -(-a) = a := by
  exact Aim.neg_neg a

example {X : Type u} [Aim.AddCommGroup X] (a b c : X)
    (h : a + b = a + c) : b = c := by
  exact Aim.add_left_cancel a b c h

-- An abelian group has every law of a commutative monoid with
-- cancellation. No law is filled in by hand.
example {X : Type u} [Aim.AddCommGroup X] : Aim.AddCancelCommMonoid X :=
  { }

-- Declared in `Aim/Algebra/Theorems/Group.lean`, so it is found.
example {X : Type u} [Aim.AddCommGroup X] : Aim.AddCancelCommMonoid X :=
  inferInstance

-- The monoid reached through the cancellative monoid is the group's own.
example {X : Type u} [inst : Aim.AddCommGroup X] :
    (inferInstance : Aim.AddCancelCommMonoid X).toAddCommMonoid
      = inst.toAddCommMonoid := by
  rfl

-- ## A field is an abelian group under `+`

-- `Field` extends the commutative ring, which is one, so it is found.
example {F : Type u} [Aim.Field F] : Aim.AddCommGroup F :=
  inferInstance

-- The bundles under it are found too.
example {F : Type u} [Aim.Field F] : Aim.AddCommMonoid F :=
  inferInstance

example {F : Type u} [Aim.OrderedField F] : Aim.AddGroup F :=
  inferInstance

-- The `+`, the `0` and the `-a` of the group are the field's own.
example {F : Type u} [inst : Aim.Field F] :
    (inferInstance : Aim.AddCommGroup F).toAddGroup.toAddMonoid.toAddAssocMagma.toAdd
      = inst.toAdd := by
  rfl

example {F : Type u} [inst : Aim.Field F] :
    (inferInstance : Aim.AddCommGroup F).toAddGroup.toNeg = inst.toNeg := by
  rfl

/-- A statement made for an abelian group, to try on a field. -/
theorem add_neg_cancel_right_test {X : Type u} [Aim.AddCommGroup X] (a b : X) :
    a + b + -b = a := by
  rw [Aim.IsAddAssoc.add_assoc, Aim.IsAddNegCancel.add_neg_cancel, Aim.add_zero]

-- It applies to a field, by `exact` and by `rw`.
example {F : Type u} [Aim.Field F] (a b : F) : a + b + -b = a := by
  exact add_neg_cancel_right_test a b

example {F : Type u} [Aim.OrderedField F] (a b c : F) (h : a = c) :
    a + b + -b = c := by
  rw [add_neg_cancel_right_test]
  exact h

-- ## The short name of a law asks only for the law

-- A structure with the law and nothing else.
example {X : Type u} [Add X] [Aim.IsAddLeftCancel X] (a b c : X)
    (h : a + b = a + c) : b = c := by
  exact Aim.add_left_cancel a b c h

example {X : Type u} [Zero X] [Add X] [Aim.IsAddZero X] (a : X) : a + 0 = a := by
  exact Aim.add_zero a

-- ## The two-sided law of the identity

-- The two sides give the two-sided law, with nothing to prove.
example {X : Type u} [Zero X] [Add X] [Aim.IsZeroAdd X] [Aim.IsAddZero X] :
    Aim.IsAddIdentity X := by
  exact { }

example {X : Type u} [One X] [Mul X] [Aim.IsOneMul X] [Aim.IsMulOne X] :
    Aim.IsMulIdentity X := by
  exact { }

-- The two-sided law gives each side.
example {X : Type u} [Zero X] [Add X] [Aim.IsAddIdentity X] (a : X) : 0 + a = a := by
  exact Aim.IsZeroAdd.zero_add a

example {X : Type u} [Zero X] [Add X] [Aim.IsAddIdentity X] (a : X) : a + 0 = a := by
  exact Aim.add_zero a

-- The nouns have it.
example {X : Type u} [Aim.AddMonoid X] : Aim.IsAddIdentity X := by
  infer_instance

example {X : Type u} [Aim.Monoid X] : Aim.IsMulIdentity X := by
  infer_instance

-- One law of any operation, said of `+` and of `*`.
example {X : Type u} [Aim.AddMonoid X] : (Aim.addition X).IsIdentity 0 := by
  exact Aim.isAddIdentity_iff.mp inferInstance

example {X : Type u} [Aim.Monoid X] : (Aim.multiplication X).IsIdentity 1 := by
  exact Aim.isMulIdentity_iff.mp inferInstance

-- ## The two-sided laws of the inverse, the absorbing zero and distributivity

-- The two sides give the two-sided law, with nothing to prove.
example {X : Type u} [Zero X] [Add X] [Neg X] [Aim.IsNegAddCancel X] [Aim.IsAddNegCancel X] :
    Aim.IsAddInverse X := by
  exact { }

example {X : Type u} [One X] [Mul X] [Inv X] [Aim.IsInvMul X] [Aim.IsMulInv X] :
    Aim.IsMulInverse X := by
  exact { }

example {X : Type u} [Zero X] [Mul X] [Aim.IsZeroMul X] [Aim.IsMulZero X] :
    Aim.IsMulAbsorbing X := by
  exact { }

example {X : Type u} [Add X] [Mul X] [Aim.IsMulAdd X] [Aim.IsAddMul X] :
    Aim.IsDistrib X := by
  exact { }

-- The two-sided law gives each side.
example {X : Type u} [Zero X] [Add X] [Neg X] [Aim.IsAddInverse X] (a : X) : a + -a = 0 := by
  exact Aim.IsAddNegCancel.add_neg_cancel a

example {X : Type u} [Zero X] [Add X] [Neg X] [Aim.IsAddInverse X] (a : X) : -a + a = 0 := by
  exact Aim.IsNegAddCancel.neg_add_cancel a

example {X : Type u} [Add X] [Mul X] [Aim.IsDistrib X] (a b c : X) :
    (a + b) * c = a * c + b * c := by
  exact Aim.IsAddMul.add_mul a b c

-- The nouns have them.
example {X : Type u} [Aim.AddGroup X] : Aim.IsAddInverse X := by
  infer_instance

example {X : Type u} [Aim.Group X] : Aim.IsMulInverse X := by
  infer_instance

example {X : Type u} [Aim.CommSemiring X] : Aim.IsDistrib X := by
  infer_instance

example {X : Type u} [Aim.CommSemiring X] : Aim.IsMulAbsorbing X := by
  infer_instance

-- A field has every one of them, through the nouns it is an instance of.
example {F : Type u} [Aim.Field F] : Aim.IsAddInverse F := by
  infer_instance

example {F : Type u} [Aim.Field F] : Aim.IsDistrib F := by
  infer_instance

-- The general laws of any operation, said of `*` and of `*` over `+`.
example {X : Type u} [Aim.CommSemiring X] : (Aim.multiplication X).IsAbsorbing 0 := by
  exact Aim.isMulAbsorbing_iff.mp inferInstance

example {X : Type u} [Aim.CommSemiring X] :
    (Aim.multiplication X).DistributiveOver (Aim.addition X) := by
  exact Aim.isDistrib_iff.mp inferInstance

-- ## The two-sided law of cancellation

-- The two sides give the two-sided law, with nothing to prove.
example {X : Type u} [Add X] [Aim.IsAddLeftCancel X] [Aim.IsAddRightCancel X] :
    Aim.IsCancellable X := by
  exact { }

-- The two-sided law gives each side: a lemma that asks for one side is
-- usable where the two-sided law is known.
example {X : Type u} [Add X] [Aim.IsCancellable X] (a b c : X)
    (h : a + b = a + c) : b = c := by
  exact Aim.add_left_cancel a b c h

example {X : Type u} [Add X] [Aim.IsCancellable X] (a b c : X)
    (h : b + a = c + a) : b = c := by
  exact Aim.IsAddRightCancel.add_right_cancel a b c h

-- The noun has the two-sided law, and so each side.
example {X : Type u} [Aim.AddCancelCommMonoid X] : Aim.IsCancellable X := by
  infer_instance

example {X : Type u} [Aim.AddCancelCommMonoid X] : Aim.IsAddLeftCancel X := by
  infer_instance

-- A field has the law by an instance, so the short name still applies.
example {F : Type u} [Aim.Field F] (a b c : F) (h : a + b = a + c) : b = c := by
  exact Aim.add_left_cancel a b c h

example {F : Type u} [Aim.Field F] (a b c : F) (h : b + a = c + a) : b = c := by
  exact Aim.add_right_cancel a b c h

example {F : Type u} [Aim.Field F] (a : F) : a + 0 = a := by
  exact Aim.add_zero a

-- Every law has a short name that asks only for its class.
example {X : Type u} [Add X] [Aim.IsAddComm X] (a b : X) : a + b = b + a := by
  exact Aim.add_comm a b

example {X : Type u} [Add X] [Aim.IsAddAssoc X] (a b c : X) :
    a + b + c = a + (b + c) := by
  exact Aim.add_assoc a b c

example {X : Type u} [Mul X] [Aim.IsMulComm X] (a b : X) : a * b = b * a := by
  exact Aim.mul_comm a b

example {X : Type u} [Mul X] [Aim.IsMulAssoc X] (a b c : X) :
    a * b * c = a * (b * c) := by
  exact Aim.mul_assoc a b c

example {X : Type u} [One X] [Mul X] [Aim.IsOneMul X] (a : X) : 1 * a = a := by
  exact Aim.one_mul a

example {X : Type u} [Add X] [Mul X] [Aim.IsMulAdd X] (a b c : X) :
    a * (b + c) = a * b + a * c := by
  exact Aim.mul_add a b c

-- `mul_one` and `add_mul` no longer ask for commutativity.
example {X : Type u} [One X] [Mul X] [Aim.IsMulOne X] (a : X) : a * 1 = a := by
  exact Aim.mul_one a

example {X : Type u} [Add X] [Mul X] [Aim.IsAddMul X] (a b c : X) :
    (a + b) * c = a * c + b * c := by
  exact Aim.add_mul a b c

-- `neg_add_cancel` holds in a group that is not commutative.
example {X : Type u} [Aim.AddGroup X] (a : X) : -a + a = 0 := by
  exact Aim.neg_add_cancel a

example {X : Type u} [Aim.AddGroup X] (a : X) : a + -a = 0 := by
  exact Aim.add_neg_cancel a

-- A field has each law, as an axiom or by an instance.
example {F : Type u} [Aim.Field F] (a b : F) : a + b = b + a := by
  exact Aim.add_comm a b

example {F : Type u} [Aim.Field F] (a : F) : a * 1 = a := by
  exact Aim.mul_one a

example {F : Type u} [Aim.Field F] (a b c : F) : (a + b) * c = a * c + b * c := by
  exact Aim.add_mul a b c

example {F : Type u} [Aim.Field F] (a : F) : -a + a = 0 := by
  exact Aim.neg_add_cancel a

example {F : Type u} [Aim.Field F] (a : F) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  exact Aim.mul_inv_cancel₀ a ha

-- The short names rewrite a goal.
example {F : Type u} [Aim.OrderedField F] (a b c : F) :
    a + b + c = c + (b + a) := by
  rw [Aim.add_comm a b, Aim.add_comm (b + a) c]

-- ## Subtraction is the group's

-- `a - b` is `a + -b` in every group written with `+`.
example {X : Type u} [Aim.AddGroup X] (a b : X) : a - b = a + -b := by
  rfl

-- A field has no subtraction of its own. It has the group's.
example {F : Type u} [Aim.Field F] (a b : F) : a - b = a + -b := by
  rfl

example {F : Type u} [Aim.Field F] :
    (inferInstance : Sub F)
      = @Aim.instSubOfAddGroup F (inferInstance : Aim.AddCommGroup F).toAddGroup := by
  rfl

-- The lemmas about `-` apply to a group and to a field alike.
example {X : Type u} [Aim.AddCommGroup X] (a : X) : a - a = 0 := by
  exact Aim.sub_self a

example {F : Type u} [Aim.OrderedField F] (a : F) : a - a = 0 := by
  rw [Aim.sub_self]

-- ## A field is a commutative ring

example {F : Type u} [Aim.Field F] : Aim.CommRing F :=
  inferInstance

-- A commutative ring supplies the bundles under it.
example {X : Type u} [Aim.CommRing X] : Aim.CommSemiring X :=
  inferInstance

example {X : Type u} [Aim.CommRing X] : Aim.AddCommGroup X :=
  inferInstance

example {X : Type u} [Aim.CommRing X] : Aim.AddCancelCommMonoid X :=
  inferInstance

-- A ring reaches its additive monoid through the semiring and through the
-- group. The two are the same monoid.
example {X : Type u} [inst : Aim.CommRing X] :
    inst.toCommSemiring.toAddCommMonoid = inst.toAddCommGroup.toAddCommMonoid := by
  rfl

-- A ring has the group's subtraction.
example {X : Type u} [Aim.CommRing X] (a b : X) : a - b = a + -b := by
  rfl

-- The ring of a field has the field's own `+` and `*`.
example {F : Type u} [inst : Aim.Field F] :
    (inferInstance : Aim.CommRing F).toCommSemiring.toCommMonoid.toMonoid.toAssocMagma.toMul
      = inst.toMul := by
  rfl

-- ## Ordered structures, with Mathlib's three binders

-- An ordered field has each of the three: `OrderedField` extends `Field`,
-- `LinearOrder` and `IsStrictOrderedRing`, so none is an instance written.
example {F : Type u} [inst : Aim.OrderedField F] :
    (inferInstance : Aim.IsStrictOrderedRing F) = inst.toIsStrictOrderedRing := by
  rfl

-- A strictly ordered ring has positive products, through the derivation
-- `mul_pos_of_mul_lt_mul_of_pos_left`, which is an open exercise.
example {R : Type u} [Aim.CommRing R] [Aim.LinearOrder R] [Aim.IsStrictOrderedRing R] :
    Aim.IsMulPos R := by
  exact inferInstance

example {F : Type u} [Aim.OrderedField F] (a b : F) (a_pos : 0 < a) (b_pos : 0 < b) :
    0 < a * b := by
  exact Aim.IsMulPos.mul_pos a b a_pos b_pos

-- The lemmas of multiplication and order ask for the strictly ordered
-- ring, and an ordered field has them.
example {R : Type u} [Aim.CommRing R] [Aim.LinearOrder R] [Aim.IsStrictOrderedRing R]
    {a b : R} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) : 0 ≤ a * b := by
  exact Aim.mul_nonneg a_nonneg b_nonneg

example {R : Type u} [Aim.CommRing R] [Aim.LinearOrder R] [Aim.IsStrictOrderedRing R] :
    (0 : R) < 1 := by
  exact Aim.zero_lt_one

example {R : Type u} [Aim.CommRing R] [Aim.LinearOrder R] [Aim.IsStrictOrderedRing R]
    {a b c : R} (c_neg : c < 0) : a * c < b * c ↔ b < a := by
  exact Aim.mul_lt_mul_right_of_neg c_neg

example {F : Type u} [Aim.OrderedField F] {a b : F} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) :
    0 ≤ a * b := by
  exact Aim.mul_nonneg a_nonneg b_nonneg

example {F : Type u} [Aim.OrderedField F] : Aim.LinearOrder F :=
  inferInstance

example {F : Type u} [Aim.OrderedField F] : Aim.IsOrderedAddMonoid F :=
  inferInstance

example {F : Type u} [Aim.OrderedField F] : Aim.IsOrderedCancelAddMonoid F :=
  inferInstance

example {F : Type u} [Aim.OrderedField F] : Aim.IsStrictOrderedRing F :=
  inferInstance

example {F : Type u} [Aim.CompleteOrderedField F] : Aim.IsStrictOrderedRing F :=
  inferInstance

-- The stronger mixin gives the weaker ones.
example {X : Type u} [Aim.CommRing X] [Aim.LinearOrder X]
    [Aim.IsStrictOrderedRing X] : Aim.IsOrderedCancelAddMonoid X :=
  inferInstance

example {X : Type u} [Aim.CommRing X] [Aim.LinearOrder X]
    [Aim.IsStrictOrderedRing X] : Aim.IsOrderedAddMonoid X :=
  inferInstance

-- With cancellation and a linear order, the converse law is free.
example {X : Type u} [Aim.AddCancelCommMonoid X] [Aim.LinearOrder X]
    [Aim.IsOrderedAddMonoid X] : Aim.IsOrderedCancelAddMonoid X :=
  inferInstance

example {X : Type u} [Aim.AddCommGroup X] [Aim.LinearOrder X]
    [Aim.IsOrderedAddMonoid X] : Aim.IsOrderedCancelAddMonoid X :=
  inferInstance

-- A mixin supplies its laws.
example {X : Type u} [Aim.AddCommMonoid X] [Aim.Preorder X]
    [Aim.IsOrderedAddMonoid X] (a b c : X) (h : a ≤ b) : a + c ≤ b + c := by
  exact Aim.IsOrderedAddMonoid.add_le_add_left a b h c

example {X : Type u} [Aim.CommSemiring X] [Aim.PartialOrder X]
    [Aim.IsStrictOrderedRing X] : (0 : X) ≠ 1 := by
  exact Aim.IsZeroNeOne.zero_ne_one

/-- A statement made with the three binders, to try on an ordered field. -/
theorem add_le_add_three_test {X : Type u}
    [Aim.AddCommGroup X] [Aim.LinearOrder X] [Aim.IsOrderedAddMonoid X]
    {a b c : X} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := Aim.IsOrderedAddMonoid.add_le_add_left (a + c) (b + c) h (-c)
  rw [Aim.add_assoc, Aim.add_assoc, Aim.add_neg_cancel, Aim.add_zero,
    Aim.add_zero] at h1
  exact h1

-- It applies to an ordered field, and to an ordered ring.
example {F : Type u} [Aim.OrderedField F] {a b c : F} (h : a + c ≤ b + c) :
    a ≤ b := by
  exact add_le_add_three_test h

example {X : Type u} [Aim.CommRing X] [Aim.LinearOrder X]
    [Aim.IsStrictOrderedRing X] {a b c : X} (h : a + c ≤ b + c) : a ≤ b := by
  exact add_le_add_three_test h

-- A bare list of laws is not a structure. A statement that asks for the
-- structure is refused until the certificate is declared.
/--
error: failed to synthesize instance of type class
  Aim.AddCommMonoid X

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example {X : Type u} [Zero X] [Add X] [Aim.IsAddAssoc X] [Aim.IsAddComm X]
    [Aim.IsZeroAdd X] [Aim.IsAddZero X] : Aim.AddCommMonoid X := by
  exact inferInstance

-- What is proved: the derivation of the converse law rests on no open
-- exercise.
/-- info: 'Aim.le_of_add_le_add_left_of_cancel' does not depend on any axioms -/
#guard_msgs in
#print axioms Aim.le_of_add_le_add_left_of_cancel

-- ## `push_neg` knows the order of an ordered field

-- `not_le` and `not_lt` are tagged `@[push]` in `Aim/OrderTheory/Orders/TotalOrder.lean`.
example {F : Type u} [Aim.OrderedField F] (a b : F) (h : ¬ a ≤ b) : b < a := by
  push_neg at h
  guard_hyp h : b < a
  exact h

example {F : Type u} [Aim.OrderedField F] (a b : F) (h : ¬ a < b) : b ≤ a := by
  push_neg at h
  guard_hyp h : b ≤ a
  exact h

example {F : Type u} [Aim.OrderedField F] (a b c : F) (h : c + a ≤ c + b) :
    ¬ c + b < c + a := by
  push_neg
  guard_target = c + a ≤ c + b
  exact h

-- Inside a larger statement, and through `≥` and `>`.
example {F : Type u} [Aim.OrderedField F] (a b c : F)
    (h : ¬ (a ≥ b ∨ b > c)) : a < b ∧ b ≤ c := by
  push_neg at h
  guard_hyp h : a < b ∧ b ≤ c
  exact h

-- The negation of "every element has a strictly larger one".
example {F : Type u} [Aim.OrderedField F]
    (h : ¬ ∀ a : F, ∃ b : F, a < b) : ∃ a : F, ∀ b : F, b ≤ a := by
  push_neg at h
  guard_hyp h : ∃ a : F, ∀ b : F, b ≤ a
  exact h

-- The shape of "not continuous at a point": the quantifiers swap, each
-- bound stays with its variable, and the last comparison reverses.
example {F : Type u} [Aim.OrderedField F] (f : F → F)
    (h : ¬ ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ x : F, x < δ → f x < ε) :
    ∃ ε : F, 0 < ε ∧ ∀ δ : F, 0 < δ → ∃ x : F, x < δ ∧ ε ≤ f x := by
  push_neg at h
  guard_hyp h : ∃ ε : F, 0 < ε ∧ ∀ δ : F, 0 < δ → ∃ x : F, x < δ ∧ ε ≤ f x
  exact h

-- ## The ladder of structures of one operation (Bourbaki's names)

-- Each structure gives every one below it, with no instance written.
example {X : Type u} [Aim.AddCommAssocMagma X] : Aim.AddAssocMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddCommAssocMagma X] : Aim.AddCommMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddMonoid X] : Aim.AddAssocMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddMonoid X] : Aim.AddUnitalMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddCommMonoid X] : Aim.AddCommAssocMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddCommMonoid X] : Aim.AddCommMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddCommGroup X] : Aim.AddUnitalMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddCommGroup X] : Aim.AddCommAssocMagma X := by
    exact inferInstance
example {F : Type u} [Aim.Field F] : Aim.AddUnitalMagma F := by
    exact inferInstance
example {F : Type u} [Aim.Field F] : Aim.AddCommMagma F := by
    exact inferInstance
example {X : Type u} [Aim.CommAssocMagma X] : Aim.AssocMagma X := by
    exact inferInstance
example {X : Type u} [Aim.CommAssocMagma X] : Aim.CommMagma X := by
    exact inferInstance
example {X : Type u} [Aim.Monoid X] : Aim.UnitalMagma X := by
    exact inferInstance
example {X : Type u} [Aim.CommMonoid X] : Aim.CommAssocMagma X := by
    exact inferInstance
example {X : Type u} [Aim.CommMonoid X] : Aim.CommMagma X := by
    exact inferInstance

-- The paths through the ladder reach one `+`, one `0`, one `*` and one `1`.
example {X : Type u} [inst : Aim.AddCommMonoid X] :
    inst.toAddMonoid.toAddAssocMagma.toAdd
      = inst.toAddCommAssocMagma.toAddCommMagma.toAdd := by
    rfl

example {X : Type u} [inst : Aim.AddCommMonoid X] :
    inst.toAddMonoid.toAddAssocMagma.toAdd
      = inst.toAddMonoid.toAddUnitalMagma.toAdd := by
    rfl

example {X : Type u} [inst : Aim.AddCommMonoid X] :
    inst.toAddCommAssocMagma.toAddAssocMagma
      = inst.toAddMonoid.toAddAssocMagma := by
    rfl

example {X : Type u} [inst : Aim.CommMonoid X] :
    inst.toMonoid.toAssocMagma.toMul
      = inst.toCommAssocMagma.toCommMagma.toMul := by
    rfl

example {X : Type u} [inst : Aim.CommMonoid X] :
    inst.toMonoid.toAssocMagma.toMul
      = inst.toMonoid.toUnitalMagma.toMul := by
    rfl

-- Mathlib's name and Bourbaki's name are one class.
example {X : Type u} : Aim.AddSemigroup X = Aim.AddAssocMagma X := by
    rfl
example {X : Type u} : Aim.AddCommSemigroup X = Aim.AddCommAssocMagma X := by
    rfl
example {X : Type u} : Aim.AddZeroClass X = Aim.AddUnitalMagma X := by
    rfl
example {X : Type u} : Aim.Semigroup X = Aim.AssocMagma X := by
    rfl
example {X : Type u} : Aim.CommSemigroup X = Aim.CommAssocMagma X := by
    rfl
example {X : Type u} : Aim.MulOneClass X = Aim.UnitalMagma X := by
    rfl

-- A binder under either name supplies the other.
example {X : Type u} [Aim.AddSemigroup X] : Aim.AddAssocMagma X := by
    exact inferInstance
example {X : Type u} [Aim.AddUnitalMagma X] : Aim.AddZeroClass X := by
    exact inferInstance
example {X : Type u} [Aim.AddCommMonoid X] : Aim.AddCommSemigroup X := by
    exact inferInstance
example {X : Type u} [Aim.Monoid X] : Aim.MulOneClass X := by
    exact inferInstance

-- A unital magma is Bourbaki's: its tuple `(X, 0, +)` is unital. A monoid's
-- tuple is a monoid.
example {X : Type u} [Aim.AddUnitalMagma X] : (Aim.additivePointedMagma X).IsUnital := by
    have zero_is_identity : (Aim.addition X).IsIdentity 0 :=
        Aim.isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩
    exact zero_is_identity

example {X : Type u} [Aim.AddMonoid X] : (Aim.additivePointedMagma X).IsMonoid := by
    have addition_associative : (Aim.addition X).Associative :=
        Aim.isAddAssoc_iff.mp inferInstance
    have zero_is_identity : (Aim.addition X).IsIdentity 0 :=
        Aim.isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩
    exact ⟨addition_associative, zero_is_identity⟩

-- A lemma stated for a weak structure applies to every stronger one.
-- A unital magma: `zero_unique`, with no associativity assumed.
example {M : Type u} [Aim.AddUnitalMagma M] (z : M) (h : ∀ x, z + x = x) : z = 0 := by
    exact Aim.zero_unique z h

example {G : Type u} [Aim.AddCommGroup G] (z : G) (h : ∀ x, x + z = x) : z = 0 := by
    exact Aim.zero_unique_right z h

example {F : Type u} [Aim.Field F] (z : F) (h : ∀ x, z + x = x) : z = 0 := by
    exact Aim.zero_unique z h

example {M : Type u} [Aim.AddUnitalMagma M] {e : M}
    (e_identity : (Aim.addition M).IsIdentity e) : e = 0 := by
    exact Aim.eq_zero_of_isIdentity e_identity

-- A commutative magma: `add_eq_iff_swap`, with no associativity assumed.
example {M : Type u} [Aim.AddCommMagma M] (a b c : M) : a + b = c ↔ b + a = c := by
    exact Aim.add_eq_iff_swap a b c

example {F : Type u} [Aim.Field F] (a b c : F) : a + b = c ↔ b + a = c := by
    exact Aim.add_eq_iff_swap a b c

-- A commutative associative magma: the lemmas that rearrange a sum.
example {M : Type u} [Aim.AddCommAssocMagma M] (a b c : M) :
    a + b + c = c + (b + a) := by
    exact Aim.add_add_rev a b c

example {F : Type u} [Aim.Field F] (a b c : F) : a + b + c = c + (b + a) := by
    exact Aim.add_add_rev a b c

-- A commutative group: the lemma with negation.
example {G : Type u} [Aim.AddCommGroup G] (a b : G) : a + (b + -a) = b := by
    exact Aim.add_neg_cancel_comm_assoc a b

example {F : Type u} [Aim.Field F] (a b : F) : a + (b + -a) = b := by
    exact Aim.add_neg_cancel_comm_assoc a b

-- Cancellation is a property beside the ladder.
example {M : Type u} [Aim.AddMonoid M] [Aim.IsAddLeftCancel M] (a b c : M)
    (sums_equal : a + b = a + c) : b = c := by
    exact Aim.add_left_cancel a b c sums_equal

-- A type with the laws listed has a lemma once it has the certificate.
example {P : Type u} [Add P] [Aim.IsAddAssoc P] [Aim.IsAddComm P] (a b c : P) :
    a + b + c = c + (b + a) := by
    letI : Aim.AddCommAssocMagma P := { }
    exact Aim.add_add_rev a b c

example {P : Type u} [Add P] [Zero P] [Aim.IsZeroAdd P] [Aim.IsAddZero P] (z : P)
    (h : ∀ x, z + x = x) : z = 0 := by
    letI : Aim.AddUnitalMagma P := { }
    exact Aim.zero_unique z h

-- ## The same for `*`: the derived lemmas of `Arithmetic/Multiplication`

-- A unital magma: the identity of multiplication is unique.
example {M : Type u} [Aim.UnitalMagma M] {e : M}
    (e_identity : (Aim.multiplication M).IsIdentity e) : e = 1 := by
    exact Aim.eq_one_of_isIdentity e_identity

example {F : Type u} [Aim.Field F] {e : F}
    (e_identity : (Aim.multiplication F).IsIdentity e) : e = 1 := by
    exact Aim.eq_one_of_isIdentity e_identity

-- A unital magma's tuple `(X, 1, *)` is unital.
example {X : Type u} [Aim.UnitalMagma X] : (Aim.multiplicativePointedMagma X).IsUnital := by
    have one_is_identity : (Aim.multiplication X).IsIdentity 1 :=
        Aim.isIdentity_one_iff.mpr ⟨inferInstance, inferInstance⟩
    exact one_is_identity

-- A magma with zero: the absorbing element is unique.
example {M : Type u} [Aim.MagmaWithZero M] {z : M}
    (z_absorbing : (Aim.multiplication M).IsAbsorbing z) : z = 0 := by
    exact Aim.eq_zero_of_isAbsorbing z_absorbing

example {F : Type u} [Aim.Field F] {z : F}
    (z_absorbing : (Aim.multiplication F).IsAbsorbing z) : z = 0 := by
    exact Aim.eq_zero_of_isAbsorbing z_absorbing

example {F : Type u} [Aim.Field F] : ¬ (Aim.multiplication F).IsAbsorbing 1 := by
    exact Aim.not_isAbsorbing_one

-- A commutative semiring, a commutative ring and a field are magmas with
-- zero, with no instance written, and Mathlib's name is the same class.
example {X : Type u} [Aim.CommSemiring X] : Aim.MagmaWithZero X := by
    exact inferInstance

example {X : Type u} [Aim.CommRing X] : Aim.MagmaWithZero X := by
    exact inferInstance

example {F : Type u} [Aim.Field F] : Aim.MagmaWithZero F := by
    exact inferInstance

example {X : Type u} : Aim.MulZeroClass X = Aim.MagmaWithZero X := by
    rfl

-- The paths through a commutative semiring reach one `*` and one `0`.
example {X : Type u} [inst : Aim.CommSemiring X] :
    inst.toMagmaWithZero.toMul = inst.toCommMonoid.toMonoid.toAssocMagma.toMul := by
    rfl

example {X : Type u} [inst : Aim.CommSemiring X] :
    inst.toMagmaWithZero.toZero
      = inst.toAddCommMonoid.toAddMonoid.toAddUnitalMagma.toZero := by
    rfl

-- A type that lists the two sides has the lemma once it has the certificate.
example {P : Type u} [Zero P] [Mul P] [Aim.IsZeroMul P] [Aim.IsMulZero P] {z : P}
    (z_absorbing : (Aim.multiplication P).IsAbsorbing z) : z = 0 := by
    letI : Aim.MagmaWithZero P := { }
    exact Aim.eq_zero_of_isAbsorbing z_absorbing

-- ## The lemmas of negation, subtraction, inverse and division, each at its structure

-- A group written `+`, with no commutativity assumed.
example {G : Type u} [Aim.AddGroup G] (x : G) : x - x = 0 := by
    exact Aim.sub_self x

example {G : Type u} [Aim.AddGroup G] (x y : G) : -(x + y) = -y + -x := by
    exact Aim.neg_add_rev x y

example {G : Type u} [Aim.AddGroup G] (x y : G) : x - y = 0 ↔ x = y := by
    exact Aim.sub_eq_zero x y

example {G : Type u} [Aim.AddGroup G] (x y : G) : x - y + y = x := by
    exact Aim.sub_add_cancel x y

-- A commutative group written `+`: the lemmas that swap two summands, and
-- every lemma of a group.
example {G : Type u} [Aim.AddCommGroup G] (x y z : G) : x - y - z = x - (y + z) := by
    exact Aim.sub_sub x y z

example {G : Type u} [Aim.AddCommGroup G] (x : G) : -(-x) = x := by
    exact Aim.neg_neg x

example {G : Type u} [Aim.AddCommGroup G] (x : G) : x - x = 0 := by
    exact Aim.sub_self x

-- A field has them all, and its `-` is the group's.
example {F : Type u} [Aim.Field F] (x y : F) : x - y + y = x := by
    exact Aim.sub_add_cancel x y

example {F : Type u} [Aim.Field F] (x y z : F) : x - y - z = x - (y + z) := by
    exact Aim.sub_sub x y z

example {F : Type u} [Aim.Field F] (x y : F) : x - y = x + -y := by
    rfl

-- A unital magma written `*`.
example {M : Type u} [Aim.UnitalMagma M] (e : M) (h : ∀ x, x * e = x) : e = 1 := by
    exact Aim.one_unique e h

example {M : Type u} [Aim.UnitalMagma M] (e : M) (h : ∀ x, e * x = x) : e = 1 := by
    exact Aim.one_unique_left e h

-- A commutative group with zero.
example {G : Type u} [Aim.CommGroupWithZero G] (x y z : G) (x_ne_zero : x ≠ 0)
    (products_equal : x * y = x * z) : y = z := by
    exact Aim.mul_left_cancel₀ x y z x_ne_zero products_equal

example {G : Type u} [Aim.CommGroupWithZero G] (x : G) (x_ne_zero : x ≠ 0) :
    x⁻¹ * x = 1 := by
    exact Aim.inv_mul_cancel₀ x x_ne_zero

-- It is a commutative monoid and a magma with zero, with no instance
-- written, and its two paths reach one `*`.
example {G : Type u} [Aim.CommGroupWithZero G] : Aim.CommMonoid G := by
    exact inferInstance

example {G : Type u} [Aim.CommGroupWithZero G] : Aim.MagmaWithZero G := by
    exact inferInstance

example {G : Type u} [inst : Aim.CommGroupWithZero G] :
    inst.toCommMonoid.toMonoid.toAssocMagma.toMul = inst.toMagmaWithZero.toMul := by
    rfl

-- It has a division of its own, `a * b⁻¹`, so a lemma of `a / b` asks for
-- the structure and nothing beside it.
example {G : Type u} [Aim.CommGroupWithZero G] (x y : G) : x / y = x * y⁻¹ := by
    rfl

example {G : Type u} [Aim.CommGroupWithZero G]
    (x y : G) (y_ne_zero : y ≠ 0) : x * y / y = x := by
    exact Aim.mul_div_cancel_right₀ x y y_ne_zero

example {G : Type u} [Aim.CommGroupWithZero G] (x y : G) : x / y = x * y⁻¹ := by
    exact Aim.div_eq_mul_inv x y

-- It has `0 ≠ 1`.
example {G : Type u} [Aim.CommGroupWithZero G] : (0 : G) ≠ 1 := by
    exact Aim.IsZeroNeOne.zero_ne_one

-- The proofs that moved to Mathlib's names on 27 December 2026.
example {G : Type u} [Aim.CommGroupWithZero G] {x y z : G} (y_ne_zero : y ≠ 0) :
    x / y = z ↔ x = z * y := by
    exact Aim.div_eq_iff y_ne_zero

example {G : Type u} [Aim.CommGroupWithZero G] (x y z : G) : x / y * z = x * z / y := by
    exact Aim.div_mul_eq_mul_div x y z

/-- info: 'Aim.div_eq_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Aim.div_eq_iff

example {F : Type u} [Aim.OrderedField F] {x y z : F} (z_pos : 0 < z) :
    x / z ≤ y ↔ x ≤ y * z := by
    exact Aim.div_le_iff₀ z_pos

example {F : Type u} [Aim.OrderedField F] {x y z : F} (z_neg : z < 0) :
    x / z < y / z ↔ y < x := by
    exact Aim.div_lt_div_right_of_neg z_neg

example {M : Type u} [Add M] [Aim.IsAddRightCancel M] (x y z : M) :
    y + x = z + x ↔ y = z := by
    exact Aim.add_left_inj x

example {M : Type u} [Aim.AddCommAssocMagma M] (x y z : M) :
    x + (y + z) = y + (x + z) := by
    exact Aim.add_left_comm x y z

example {G : Type u} [Aim.AddGroup G] (x y : G) : x + (-x + y) = y := by
    exact Aim.add_neg_cancel_left x y

-- ## A field is a commutative ring and a commutative group with zero

-- `Field` extends the two, so no instance is written, and the two paths to
-- `*`, to `1` and to `0` agree.
example {F : Type u} [inst : Aim.Field F] :
    inst.toCommRing.toCommSemiring.toCommMonoid = inst.toCommGroupWithZero.toCommMonoid := by
    rfl

example {F : Type u} [inst : Aim.Field F] :
    inst.toCommRing.toCommSemiring.toMagmaWithZero
      = inst.toCommGroupWithZero.toMagmaWithZero := by
    rfl

-- A type with the six operations and the ten laws of a textbook is a
-- field. No law is written: the five laws the ladder asks for beyond the
-- ten are found by the derivation instances.
example {P : Type u} [Zero P] [One P] [Add P] [Mul P] [Neg P] [Inv P]
    [Aim.IsZeroNeOne P]
    [Aim.IsAddAssoc P] [Aim.IsAddComm P] [Aim.IsZeroAdd P] [Aim.IsAddNegCancel P]
    [Aim.IsMulAssoc P] [Aim.IsMulComm P] [Aim.IsOneMul P] [Aim.IsMulInvCancel P]
    [Aim.IsMulAdd P] : Aim.Field P := by
    exact { }

-- A field with a linear order and the two order laws of a textbook is an
-- ordered field. No law is written: `0 ≤ 1` and
-- `0 < a → b < c → a * b < a * c` are found by the derivations of
-- `Theorems/OrderedRing.lean`.
example {P : Type u} [Aim.Field P] [Aim.LinearOrder P]
    [Aim.IsAddLEAddLeft P] [Aim.IsMulPos P] : Aim.OrderedField P := by
    exact { }

example {R : Type u} [Aim.CommRing R] [Aim.LinearOrder R]
    [Aim.IsAddLEAddLeft R] [Aim.IsZeroNeOne R] [Aim.IsMulPos R] :
    Aim.IsStrictOrderedRing R := by
    exact inferInstance

-- The two derivations rest on no open exercise.
/-- info: 'Aim.zero_le_one_of_mul_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aim.zero_le_one_of_mul_pos

/-- info: 'Aim.mul_lt_mul_of_pos_left_of_mul_pos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Aim.mul_lt_mul_of_pos_left_of_mul_pos

-- Without negation the same list is not a commutative semiring: nothing
-- proves that `0` absorbs.
/--
error: failed to synthesize instance of type class
  Aim.IsMulZero P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example {P : Type u} [Zero P] [One P] [Add P] [Mul P]
    [Aim.IsAddAssoc P] [Aim.IsAddComm P] [Aim.IsZeroAdd P]
    [Aim.IsMulAssoc P] [Aim.IsMulComm P] [Aim.IsOneMul P]
    [Aim.IsMulAdd P] (a : P) : a * 0 = 0 := by
    exact Aim.mul_zero a

-- That `0` absorbs is proved from distributivity and the negative.
/-- info: 'Aim.mul_zero_of_mul_add' does not depend on any axioms -/
#guard_msgs in
#print axioms Aim.mul_zero_of_mul_add

-- The lemmas that were stated for a field, each at its structure.
example {R : Type u} [Aim.CommRing R] (a b : R) : -a * b = -(a * b) := by
    exact Aim.neg_mul a b

example {R : Type u} [Aim.CommRing R] (a b c : R) : a * (b - c) = a * b - a * c := by
    exact Aim.mul_sub a b c

example {R : Type u} [Aim.CommRing R] (a : R) : a * 0 = 0 := by
    exact Aim.mul_zero a

example {M : Type u} [Aim.CommAssocMagma M] (a b c : M) : a * (b * c) = b * (a * c) := by
    exact Aim.mul_left_comm a b c

example {G : Type u} [Aim.CommGroupWithZero G] {a : G} (a_ne_zero : a ≠ 0) : a⁻¹ ≠ 0 := by
    exact Aim.inv_ne_zero a_ne_zero

example {G : Type u} [Aim.AddGroup G] (a b : G) : a - b = a + -b := by
    exact Aim.sub_eq_add_neg a b

example {F : Type u} [Aim.Field F] (a b : F) : -a * b = -(a * b) := by
    exact Aim.neg_mul a b

example {F : Type u} [Aim.Field F] {a : F} (a_ne_zero : a ≠ 0) : a⁻¹ ≠ 0 := by
    exact Aim.inv_ne_zero a_ne_zero

-- A field is one. Its `*`, `0`, `1` and inverse are the field's own, and
-- its `/` is `a * b⁻¹`.
example {F : Type u} [Aim.Field F] : Aim.CommGroupWithZero F := by
    exact inferInstance

example {F : Type u} [inst : Aim.Field F] :
    (inferInstance : Aim.CommGroupWithZero F).toInv = inst.toInv := by
    rfl

example {F : Type u} [inst : Aim.Field F] :
    (inferInstance : Aim.CommGroupWithZero F).toMagmaWithZero.toZero = inst.toZero := by
    rfl

example {F : Type u} [Aim.Field F] (x y z : F) (x_ne_zero : x ≠ 0)
    (products_equal : x * y = x * z) : y = z := by
    exact Aim.mul_left_cancel₀ x y z x_ne_zero products_equal

example {F : Type u} [Aim.Field F] (x y : F) (y_ne_zero : y ≠ 0) : x * y / y = x := by
    exact Aim.mul_div_cancel_right₀ x y y_ne_zero

example {F : Type u} [Aim.Field F] (x : F) (x_ne_zero : x ≠ 0) : x⁻¹ * x = 1 := by
    exact Aim.inv_mul_cancel₀ x x_ne_zero

-- A type that lists the laws of an abelian group has a lemma once it has
-- the certificate.
example {P : Type u} [Add P] [Zero P] [Neg P] [Aim.IsAddAssoc P] [Aim.IsAddComm P]
    [Aim.IsZeroAdd P] [Aim.IsAddNegCancel P] (x y : P) : -(x + y) = -y + -x := by
    letI : Aim.AddCommGroup P := { }
    exact Aim.neg_add_rev x y

-- ## Absolute value in an ordered group

-- `abs` is defined for a group with a linear order, with no law joining
-- the order to `+`.
example {X : Type u} [Aim.AddGroup X] [Aim.LinearOrder X] (x : X) :
    Aim.abs x = max x (-x) := by
    rfl

-- Its lemmas ask for the ordered abelian group.
example {X : Type u} [Aim.AddCommGroup X] [Aim.LinearOrder X] [Aim.IsOrderedAddMonoid X]
    (x y : X) : Aim.abs (x + y) ≤ Aim.abs x + Aim.abs y := by
    exact Aim.abs_add_le x y

example {X : Type u} [Aim.AddCommGroup X] [Aim.LinearOrder X] [Aim.IsOrderedAddMonoid X]
    (x : X) : Aim.abs (Aim.abs x) = Aim.abs x := by
    exact Aim.abs_abs x

-- An ordered field is one, so it has them, and its `abs` is the same one.
example {F : Type u} [Aim.OrderedField F] (x y : F) :
    Aim.abs (x + y) ≤ Aim.abs x + Aim.abs y := by
    exact Aim.abs_add_le x y

example {F : Type u} [Aim.OrderedField F] (x : F) : Aim.abs x = max x (-x) := by
    rfl

/-- info: 'Aim.abs_add_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Aim.abs_add_le

-- A field's division is the division of the group with zero it is.
example {F : Type u} [Aim.Field F] (x y : F) : x / y = x * y⁻¹ := by
    rfl

-- An ordered field has a linear order with no instance written.
example {F : Type u} [inst : Aim.OrderedField F] :
    (inferInstance : Aim.LinearOrder F) = inst.toLinearOrder := by
    rfl

-- ## Three presentations of an ordered field

-- By `<`: the order `≤` is defined, and the result is an ordered field.
noncomputable example {F : Type u} [Aim.OrderedFieldLT F] : Aim.OrderedField F := by
    exact inferInstance

example {F : Type u} [Aim.OrderedFieldLT F] (a b : F) : a ≤ b ↔ a < b ∨ a = b := by
    exact Iff.rfl

-- The `<` of the ordered field is the `<` the presentation was given.
example {F : Type u} [inst : Aim.OrderedFieldLT F] : (inferInstance : LT F) = inst.toLT := by
    rfl

-- A lemma of the project applies to a field presented by `<`.
example {F : Type u} [Aim.OrderedFieldLT F] {a b : F} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) :
    0 ≤ a * b := by
    exact Aim.mul_nonneg a_nonneg b_nonneg

-- By `≤`: the strict order `<` is defined, and the result is an ordered field.
noncomputable example {F : Type u} [Aim.OrderedFieldLE F] : Aim.OrderedField F := by
    exact inferInstance

example {F : Type u} [Aim.OrderedFieldLE F] (a b : F) : a < b ↔ a ≤ b ∧ a ≠ b := by
    exact Iff.rfl

-- The `≤` of the ordered field is the `≤` the presentation was given.
example {F : Type u} [inst : Aim.OrderedFieldLE F] : (inferInstance : LE F) = inst.toLE := by
    rfl

-- Its law for `*` is the one with `≤`.
example {F : Type u} [Aim.OrderedFieldLE F] {a b : F} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) :
    0 ≤ a * b := by
    exact Aim.IsMulNonneg.mul_nonneg a b a_nonneg b_nonneg

-- By `P`: both relations are defined from the cone.
noncomputable example {F : Type u} [Aim.SetModel F] [Aim.OrderedFieldCone F] :
    Aim.OrderedField F := by
    exact inferInstance

example {F : Type u} [Aim.SetModel F] [Aim.OrderedFieldCone F] (a b : F) :
    a < b ↔ b - a ∈ Aim.OrderedFieldCone.cone (F := F) := by
    exact Aim.coneLT_iff

example {F : Type u} [Aim.SetModel F] [Aim.OrderedFieldCone F] (a : F) :
    0 < a ↔ a ∈ Aim.OrderedFieldCone.cone (F := F) := by
    exact Aim.coneLT_zero_iff

-- What is proved. The certificate by `P` is assembled from proved lemmas.
-- The certificates by `<` and by `≤` rest on the open exercises of their
-- files.
/--
info: 'Aim.OrderedFieldCone.toOrderedField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Aim.OrderedFieldCone.toOrderedField

/--
info: 'Aim.OrderedFieldLT.toOrderedField' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Aim.OrderedFieldLT.toOrderedField

/--
info: 'Aim.OrderedFieldLE.toOrderedField' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Aim.OrderedFieldLE.toOrderedField

