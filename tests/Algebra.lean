import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Structures.Group
import Aim.Algebra.Theorems.Field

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
  add_neg := Int.add_right_neg
  neg_add := Int.add_left_neg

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
  exact Aim.IsAddNeg.add_neg a

example {X : Type u} [Aim.AddGroup X] (a : X) : -a + a = 0 := by
  exact Aim.IsNegAdd.neg_add a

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

-- ## A field is an abelian group under `+`

-- Declared in `Aim/Algebra/Theorems/Field.lean`, so it is found.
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
  rw [Aim.IsAddAssoc.add_assoc, Aim.IsAddNeg.add_neg, Aim.add_zero]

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

-- A field has the law by an instance, so the short name still applies.
example {F : Type u} [Aim.Field F] (a b c : F) (h : a + b = a + c) : b = c := by
  exact Aim.add_left_cancel a b c h

example {F : Type u} [Aim.Field F] (a b c : F) (h : b + a = c + a) : b = c := by
  exact Aim.add_right_cancel a b c h

example {F : Type u} [Aim.Field F] (a : F) : a + 0 = a := by
  exact Aim.add_zero a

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
