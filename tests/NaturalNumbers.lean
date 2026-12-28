import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Satisfies.AddCancelCommMonoid
import Aim.NumberSystems.NaturalNumbers.Satisfies.NaturalNumberAddition
import Aim.NumberSystems.NaturalNumbers.Satisfies.CommMonoid
import Aim.NumberSystems.NaturalNumbers.Satisfies.NaturalNumberMultiplication
import Aim.NumberSystems.NaturalNumbers.Satisfies.TotalOrder
import Aim.NumberSystems.NaturalNumbers.Satisfies.LinearOrder
import Aim.NumberSystems.NaturalNumbers.Satisfies.IsOrderedAddMonoid
import Aim.OrderTheory.MinMax
import Aim.Algebra.Arithmetic.Addition.Cancellation
import Aim.Algebra.Arithmetic.Addition.Signs
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.Satisfies.NaturalNumbers

/-! Checks for the natural-number contract: that `0`, `1` and the larger
numerals can be written for any system of natural numbers, what they
denote, that they compute on the default model, and that the algebraic
structures and the order structures the contract satisfies are connected. These check definitions
and instances, not learner theorem exercises: the certificates checked
here cite theorems that may still be open. -/

open scoped Aim
open Aim (succ)

universe u

-- ## Numerals can be written on any system

example {N : Type u} [Aim.NaturalNumbers N] (m n : N) : Prop :=
    m + 4 = n

example {N : Type u} [Aim.NaturalNumbers N] (m n : N) : Prop :=
    m + 1 = n

-- ## What the numerals denote

-- `0` is the base.
example {N : Type u} [Aim.NaturalNumbers N] : (0 : N) = Aim.PeanoSystem.base := by
    rfl

-- `1` is the successor of `0`.
example {N : Type u} [Aim.NaturalNumbers N] : (1 : N) = succ 0 := by
    rfl

-- A larger numeral is that many ones added.
example {N : Type u} [Aim.NaturalNumbers N] : (4 : N) = 1 + 1 + 1 + 1 := by
    rfl

-- ## On the default model the numerals compute

example (m n : Aim.LeanNat) : Prop :=
    m + 4 = n

example : (2 : Aim.LeanNat) + 2 = 4 := by
    rfl

example (m : Aim.LeanNat) : m + 2 = succ (succ m) := by
    rfl

-- ## The contract satisfies the additive bundles

-- The top bundle, and the bundles under it with nothing more stated.
example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddCancelCommMonoid N :=
    inferInstance

example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddCommMonoid N :=
    inferInstance

example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddMonoid N :=
    inferInstance

example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddSemigroup N :=
    inferInstance

-- The `+` and the `0` inside the bundle are the contract's own.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    (Aim.AddAssocMagma.toAdd.add a b : N) = a + b := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] :
    (Aim.AddMonoid.toZero.zero : N) = 0 := by
    rfl

-- A statement proved once for a bundle applies to the natural numbers.
example {X : Type u} [Aim.AddCommMonoid X] (a b : X) : a + b + 0 = b + a := by
    rw [Aim.IsAddZero.add_zero, Aim.IsAddComm.add_comm]

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : a + b + 0 = b + a := by
    rw [Aim.IsAddZero.add_zero, Aim.IsAddComm.add_comm]

-- `ac_rfl` works on the natural numbers.
example {N : Type u} [Aim.NaturalNumbers N] (a b c : N) :
    a + (b + c) = c + (a + b) := by
    ac_rfl

-- The default model has the bundle through the contract.
example : Aim.AddCancelCommMonoid Aim.LeanNat :=
    inferInstance

-- ## The multiplicative monoid

example {N : Type u} [Aim.NaturalNumbers N] : Aim.CommMonoid N :=
    inferInstance

-- The `*` and the `1` inside the bundle are the contract's own.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    (Aim.AssocMagma.toMul.mul a b : N) = a * b := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] : (Aim.Monoid.toOne.one : N) = 1 := by
    rfl

-- The natural numbers have every structure of the ladder below their own, so
-- a lemma stated for any of them applies.
example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddCommAssocMagma N := by
    exact inferInstance
example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddUnitalMagma N := by
    exact inferInstance
example {N : Type u} [Aim.NaturalNumbers N] : Aim.AddCommMagma N := by
    exact inferInstance
example {N : Type u} [Aim.NaturalNumbers N] : Aim.CommAssocMagma N := by
    exact inferInstance
example {N : Type u} [Aim.NaturalNumbers N] : Aim.UnitalMagma N := by
    exact inferInstance

example {N : Type u} [Aim.NaturalNumbers N] (a b c : N) : a + b + c = c + (b + a) := by
    exact Aim.add_add_rev a b c

example {N : Type u} [Aim.NaturalNumbers N] (z : N) (h : ∀ x, z + x = x) : z = 0 := by
    exact Aim.zero_unique z h

example {N : Type u} [Aim.NaturalNumbers N] (x y z : N) : y + x = z + x ↔ y = z := by
    exact Aim.add_left_inj x

example {N : Type u} [Aim.NaturalNumbers N] {e : N}
    (e_identity : (Aim.multiplication N).IsIdentity e) : e = 1 := by
    exact Aim.eq_one_of_isIdentity e_identity

example {N : Type u} [Aim.NaturalNumbers N] (e : N) (h : ∀ x, x * e = x) : e = 1 := by
    exact Aim.one_unique e h

example {N : Type u} [Aim.NaturalNumbers N] : Aim.MagmaWithZero N := by
    exact inferInstance

example {N : Type u} [Aim.NaturalNumbers N] {z : N}
    (z_absorbing : (Aim.multiplication N).IsAbsorbing z) : z = 0 := by
    exact Aim.eq_zero_of_isAbsorbing z_absorbing

-- Each tuple is the generic tuple taken at `N`, and its law is the generic
-- operation.
example {N : Type u} [Aim.NaturalNumbers N] :
    Aim.naturalAdditiveMonoid N = Aim.additivePointedMagma N := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] :
    (Aim.naturalAdditiveMonoid N).op = Aim.addition N := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] :
    (Aim.naturalAdditiveMonoid N).toTuple = ⟨N, 0, (· + ·)⟩ := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] :
    Aim.naturalMultiplicativeMonoid N = Aim.multiplicativePointedMagma N := by
    rfl

-- A law of the generic operation is a certificate on the tuple.
example {N : Type u} [Aim.NaturalNumbers N] :
    (Aim.naturalAdditiveMonoid N).IsCommutative = (Aim.addition N).Commutative := by
    rfl

-- The two tuples have one carrier, and each has its own element and law.
example {N : Type u} [Aim.NaturalNumbers N] :
    (Aim.naturalMultiplicativeMonoid N).toTuple = ⟨N, 1, (· * ·)⟩ := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] :
    (Aim.naturalMultiplicativeMonoid N).carrier = (Aim.naturalAdditiveMonoid N).carrier := by
    rfl

-- The general laws reach the default model.
example : (Aim.multiplication Aim.LeanNat).IsIdentity 1 := by
    exact Aim.NaturalNumbers.multiplication_isIdentity_one

example : (Aim.multiplication Aim.LeanNat).IsAbsorbing 0 := by
    exact Aim.NaturalNumbers.multiplication_isAbsorbing_zero

-- ## The short names of the laws of addition reach the natural numbers

-- Each short name asks only for its law, and the natural numbers have the
-- law as an instance. None of these needs negation.
example {N : Type u} [Aim.NaturalNumbers N] (a : N) : 0 + a = a := by
    exact Aim.zero_add a

example {N : Type u} [Aim.NaturalNumbers N] (a : N) : a + 0 = a := by
    exact Aim.add_zero a

example {N : Type u} [Aim.NaturalNumbers N] (a b c : N)
    (h : a + b = a + c) : b = c := by
    exact Aim.add_left_cancel a b c h

example {N : Type u} [Aim.NaturalNumbers N] (a b c : N)
    (h : b + a = c + a) : b = c := by
    exact Aim.add_right_cancel a b c h

example {N : Type u} [Aim.NaturalNumbers N] (a : N) : a + 0 + 0 = a := by
    rw [Aim.add_zero, Aim.add_zero]

-- ## The order can be written and decided on any system

example {N : Type u} [Aim.NaturalNumbers N] (m n : N) : Prop :=
    m ≤ n ∧ m < n + 4

-- The contract carries the decision of `a ≤ b`, so `if` and `max` work.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : N :=
    if a ≤ b then a else b

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : N :=
    max a b + min a b

-- What `≤` means, from the contract.
example {N : Type u} [Aim.NaturalNumbers N] (m n : N) (h : m + 4 = n) : m ≤ n := by
    rw [Aim.NaturalNumbers.le_iff_exists_add]
    exact ⟨4, h.symm⟩

-- ## On the default model the order computes

example : (2 : Aim.LeanNat) ≤ 4 := by
    decide

example : ¬(4 : Aim.LeanNat) ≤ 2 := by
    decide

example : max (2 : Aim.LeanNat) 4 = 4 := by
    rfl

-- ## The contract satisfies the order bundles

-- The top bundle, and the bundles under it with nothing more stated.
example {N : Type u} [Aim.NaturalNumbers N] : Aim.TotalOrder N :=
    inferInstance

example {N : Type u} [Aim.NaturalNumbers N] : Aim.PartialOrder N :=
    inferInstance

example {N : Type u} [Aim.NaturalNumbers N] : Aim.Preorder N :=
    inferInstance

-- The `≤` and the `<` inside the bundle are the contract's own.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    (Aim.Preorder.toLE.le a b : Prop) = (a ≤ b) := by
    rfl

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    (Aim.Preorder.toLT.lt a b : Prop) = (a < b) := by
    rfl

-- Adding on the right keeps `≤`, as a law.
example {N : Type u} [Aim.NaturalNumbers N] : Aim.IsAddLEAddLeft N :=
    inferInstance

-- The default model has the bundle through the contract.
example : Aim.TotalOrder Aim.LeanNat :=
    inferInstance

-- ## The natural numbers are an ordered monoid, with Mathlib's three binders

example {N : Type u} [Aim.NaturalNumbers N] : Aim.LinearOrder N :=
    inferInstance

example {N : Type u} [Aim.NaturalNumbers N] : Aim.IsOrderedAddMonoid N :=
    inferInstance

-- The converse law is free: the natural numbers have cancellation.
example {N : Type u} [Aim.NaturalNumbers N] : Aim.IsOrderedCancelAddMonoid N :=
    inferInstance

-- The default model has each through the contract.
example : Aim.LinearOrder Aim.LeanNat :=
    inferInstance

example : Aim.IsOrderedCancelAddMonoid Aim.LeanNat :=
    inferInstance

/-- A statement made with the three binders and no negation, to try on the
natural numbers. -/
theorem le_of_add_le_add_left_test {X : Type u}
    [Aim.AddCancelCommMonoid X] [Aim.LinearOrder X] [Aim.IsOrderedAddMonoid X]
    {a b c : X} (h : a + b ≤ a + c) : b ≤ c := by
    exact Aim.IsOrderedCancelAddMonoid.le_of_add_le_add_left a b c h

example {N : Type u} [Aim.NaturalNumbers N] {a b c : N} (h : a + b ≤ a + c) :
    b ≤ c := by
    exact le_of_add_le_add_left_test h

example (a b c : Aim.LeanNat) (h : a + b ≤ a + c) : b ≤ c := by
    exact le_of_add_le_add_left_test h

-- The lemmas of `Aim/Algebra/Arithmetic/Addition/` are stated
-- with the same three binders, so the natural numbers have them.
example {N : Type u} [Aim.NaturalNumbers N] {a b : N} (h : a < b) (c : N) :
    a + c < b + c := by
    exact Aim.add_lt_add_left h c

example {N : Type u} [Aim.NaturalNumbers N] {a b : N} (h : a < b) (c : N) :
    c + a < c + b := by
    exact Aim.add_lt_add_right h c

example {N : Type u} [Aim.NaturalNumbers N] {a b c : N} (h : a + c ≤ b + c) :
    a ≤ b := by
    exact Aim.le_of_add_le_add_right h

example {N : Type u} [Aim.NaturalNumbers N] {a b c : N} (h : a + c < b + c) :
    a < b := by
    exact Aim.lt_of_add_lt_add_right h

example {N : Type u} [Aim.NaturalNumbers N] {a b c : N} (h : c + a < c + b) :
    a < b := by
    exact Aim.lt_of_add_lt_add_left h

example {N : Type u} [Aim.NaturalNumbers N] {a b : N}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
    exact Aim.add_nonneg ha hb

example (a b c : Aim.LeanNat) : a + b ≤ a + c ↔ b ≤ c := by
    exact Aim.add_le_add_iff_left a

-- The short names of the laws of `+` reach the natural numbers. Outside
-- `namespace NaturalNumbers` the name `add_comm` is the law.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : a + b = b + a := by
    exact Aim.add_comm a b

example {N : Type u} [Aim.NaturalNumbers N] (a b c : N) :
    a + b + c = a + (b + c) := by
    rw [Aim.add_assoc]

-- ## The short names of the laws of the order reach the natural numbers

example {N : Type u} [Aim.NaturalNumbers N] (a : N) : a ≤ a := by
    exact Aim.le_refl a

example {N : Type u} [Aim.NaturalNumbers N] (a b c : N)
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
    exact Aim.le_trans hab hbc

example {N : Type u} [Aim.NaturalNumbers N] (a b : N)
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
    exact Aim.le_antisymm hab hba

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : a ≤ b ∨ b ≤ a := by
    exact Aim.le_total a b

-- A statement proved once for a total order applies to the natural numbers.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : a ≤ max a b := by
    exact Aim.le_max_left a b

-- ## The general laws of the addition reach a construction

-- The default model has each general law through the contract.
example : (Aim.addition Aim.LeanNat).Commutative := by
    exact Aim.NaturalNumbers.addition_commutative

example : (Aim.addition Aim.LeanNat).IsIdentity 0 := by
    exact Aim.NaturalNumbers.addition_isIdentity_zero

-- A general law closes a goal written with `+`.
example {N : Type u} [Aim.NaturalNumbers N] (a b : N) : a + b = b + a := by
    exact Aim.NaturalNumbers.addition_commutative a b
