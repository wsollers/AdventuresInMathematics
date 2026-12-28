import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.LeanNat

/-!
# Addition on Lean's natural numbers

The Peano data and addition of the `LeanNat` construction. The full
natural-number certificate reuses this operation and its two equations.
-/

namespace Aim

/-- The addition of the `LeanNat` model satisfies the zero-based recursion
equations. -/
instance LeanNat.instNaturalNumberAddition : NaturalNumberAddition LeanNat where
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

end Aim
