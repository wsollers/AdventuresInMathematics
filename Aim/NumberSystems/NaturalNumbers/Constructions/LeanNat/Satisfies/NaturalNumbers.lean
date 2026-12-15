import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.LeanNat

/-!
# Lean's natural numbers satisfy the contract

This is the certificate that `LeanNat`, which is Lean's `Nat` inside,
satisfies `NaturalNumbers`. It is the one place that may use what `Nat` is.

The fields are exercises for the learner.

* The three Peano axioms are facts about the inductive type `Nat`:
  its two constructors are different, `Nat.succ` is injective, and
  induction is the recursor of the type.
* `+`, `*` and `^` are handed to `Nat.add`, `Nat.mul` and `Nat.pow`. Each
  of the six equations holds by computation: `Nat.add`, `Nat.mul` and
  `Nat.pow` are defined by recursion on their second argument, by these
  same equations.
* `≤` and `<` are handed to `Nat.le` and `Nat.lt`, and the decision of
  `a ≤ b` to `Nat.decLe`, so the order of this construction computes.
  The two statements about the order are facts about `Nat`. Lean's core
  library has them in nearly this form: `Nat.le.dest` and
  `Nat.le_add_right` for `≤`, and `Nat.lt_iff_le_and_not_ge` for `<`.

Every other law of arithmetic and of the order is proved from the contract
and not here.
-/

namespace Aim

/-- Lean's `Nat` construction satisfies the project natural-number contract. -/
instance : NaturalNumbers LeanNat where
  base := Nat.zero
  succ := Nat.succ

  base_not_succ := by
    intro n
    exact (Nat.succ_ne_zero n).symm

  succ_injective := by
    intro m n hSuccEqual
    induction m generalizing n with
    | zero =>
      cases n with
      | zero =>
        rfl
      | succ j =>
        injection hSuccEqual with h
    | succ k ih =>
      cases n with
      | zero =>
        injection hSuccEqual with h
      | succ j =>
        injection hSuccEqual with h

  induction := by
    intro P hBase step
    intro num
    have hstep := (step num)
    --exact
    induction num with
    | zero =>
      exact hBase
    | succ j ih =>
      have hstepj := step j
      have hPj := ih hstepj
      exact hstepj hPj

  add := Nat.add
  mul := Nat.mul

  add_base := by
    intro a
    induction a with
    | zero =>
      rfl
    | succ j ih =>
      congr 1

  add_succ := by
    intro a b
    rfl

  mul_base := by
    intro a
    rfl

  mul_succ := by
    intro a b
    rfl

  pow := Nat.pow

  pow_base := by
    intro a
    rfl

  pow_succ := by
    intro a b
    rfl

  le := Nat.le
  lt := Nat.lt
  decLE := fun a b => Nat.decLe a b

  le_iff_exists_add := by
    intro a b
    constructor
    . -- (⇒) Lean's ≤ gives the difference d
      intro hle
      obtain ⟨d, hd⟩ := Nat.le.dest hle
      exact ⟨d, hd.symm⟩
    . -- (⇐) a ≤ a + d
      intro hex
      obtain ⟨d, hd⟩ := hex
      rw [hd]
      exact Nat.le_add_right a d

  lt_iff_le_not_le := by
    intro a b
    constructor
    . -- (⇒) a < b gives a ≤ b and not b ≤ a
      intro hlt
      exact ⟨Nat.le_of_lt hlt, Nat.not_le_of_gt hlt⟩
    . -- (⇐) not b ≤ a gives a < b
      intro hboth
      exact Nat.lt_of_not_le hboth.2

end Aim
