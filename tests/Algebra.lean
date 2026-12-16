import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Structures.Group
import Aim.Algebra.Structures.Ring
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Theorems.Field
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Theorems.Ordered
import Aim.Algebra.Theorems.OrderedField.Satisfies.SatisfiesAggregator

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
example (a b : M) : (Aim.AddSemigroup.toAdd.add a b : M) = a + b := by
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
-- law is either an axiom of `Field` or an instance proved from the axioms.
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

-- Declared in `Aim/Algebra/Structures/Field.lean`, so it is found.
example {F : Type u} [Aim.Field F] : Aim.AddCommGroup F :=
  inferInstance

-- The bundles under it are found too.
example {F : Type u} [Aim.Field F] : Aim.AddCommMonoid F :=
  inferInstance

example {F : Type u} [Aim.OrderedField F] : Aim.AddGroup F :=
  inferInstance

-- The `+`, the `0` and the `-a` of the group are the field's own.
example {F : Type u} [inst : Aim.Field F] :
    (inferInstance : Aim.AddCommGroup F).toAddGroup.toAddMonoid.toAddSemigroup.toAdd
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
    (inferInstance : Aim.CommRing F).toCommSemiring.toCommMonoid.toMonoid.toSemigroup.toMul
      = inst.toMul := by
  rfl

-- ## Ordered structures, with Mathlib's three binders

-- An ordered field has each of the three.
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

-- What is proved: the additive certificate of an ordered field and the
-- derivation of the converse law rest on no open exercise.
/-- info: 'Aim.OrderedField.instIsOrderedAddMonoid' does not depend on any axioms -/
#guard_msgs in
#print axioms Aim.OrderedField.instIsOrderedAddMonoid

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
