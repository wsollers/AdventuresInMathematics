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
* `+` and `*` are handed to `Nat.add` and `Nat.mul`. Each of the four
  equations holds by computation: `Nat.add` and `Nat.mul` are defined by
  recursion on their second argument, by these same equations.

Every other law of arithmetic is proved from the contract and not here.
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
    have hans := (step num)
    --exact
    induction num with
    | zero =>
      exact hBase
    | succ j ih =>
      have qq := step j
      have ll := ih qq
      exact qq ll

  add := Nat.add
  mul := Nat.mul

  add_base := by
    intro ha
    induction ha with
    | zero =>
      rfl
    | succ j ih =>
      congr 1

  add_succ := by
    intro a b
    rfl

  mul_base := by
    intro ha
    rfl

  mul_succ := by
    intro a b
    rfl

end Aim
