import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Theorems.Field

/-! Checks for the law classes and the bundles in `Aim/Algebra`: that the
bundles can be inhabited, that a bundle supplies each of its laws, and that
a field has every law of a commutative semiring with cancellation. These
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
