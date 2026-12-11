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
    . --
      intro haleb
      obtain ⟨d, hd⟩ := Nat.le.dest haleb
      exact ⟨d, hd.symm⟩
    . --
      intro haleb
      obtain ⟨d, hd⟩ := haleb
      rw [hd]
      exact Nat.le_add_right a d

  lt_iff_le_not_le := by
    intro a b
    constructor
    . --
      intro haltb
      exact ⟨Nat.le_of_lt haltb, Nat.not_le_of_gt haltb⟩
    . --
      intro hand
      exact Nat.lt_of_not_le hand.2

end Aim
