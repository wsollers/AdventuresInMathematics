/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation

/-!
# Numerals

What a numeral literal such as `2` or `15` means in a type that has a `1`
and an addition: that many ones added together.

Lean reads the digits of a literal as an element of its own `Nat` and asks
the class `OfNat` for the corresponding element of the target type. Core
Lean already answers for `0` and `1` from `Zero` and `One`. This file
answers for every literal from `2` upward.

The `Nat` in this file is notation, not mathematics: it is how Lean hands
over the digits that were typed. It is unrelated to the project's
`NaturalNumbers` interface and to the cast from that interface into a field.
-/

namespace Aim

universe u

/-- `numeral n` is the sum of `n + 1` ones: `numeral 0 = 1`,
`numeral 1 = 1 + 1`, and so on. -/
def numeral {X : Type u} [One X] [Add X] : Nat → X
  | 0 => 1
  | n + 1 => numeral n + 1

/-- A literal `n + 2` denotes the sum of `n + 2` ones.

The instance starts at `2` because `0` and `1` already have meanings. Its
priority is low so that a type with its own numerals keeps them. -/
instance (priority := low) {X : Type u} [One X] [Add X] (n : Nat) :
    OfNat X (n + 2) :=
  ⟨numeral (n + 1)⟩

/-- `numeral 0` is `1`. -/
theorem numeral_zero {X : Type u}
    [One X] [Add X] : (numeral 0 : X) = 1 := by
  rfl

/-- `numeral (n + 1)` adds one more `1`. -/
theorem numeral_succ {X : Type u}
    [One X] [Add X] (n : Nat) : (numeral (n + 1) : X) = numeral n + 1 := by
  rfl

/-- The literal `2` is `1 + 1`. -/
theorem two_eq_one_add_one {X : Type u}
    [One X] [Add X] : (2 : X) = 1 + 1 := by
  rfl

-- ## Adding numerals
--
-- `m` and `n` are Lean's own `Nat`, the counts of ones that the digits of a
-- literal stand for. They cannot be the project's natural numbers: `OfNat`
-- supplies a Lean `Nat`. The same fact about the project's natural numbers
-- is `natCast_add`, listed in `Archimedean.lean`.

/-- Adding two sums of ones gives the sum of all the ones: the sum of `m + 1`
ones plus the sum of `n + 1` ones is the sum of `m + n + 2` ones.

  ∀ m n : Nat,  numeral m + numeral n = numeral (m + n + 1)

This needs addition on `X` to be associative. It is the one lemma behind
every numeric fact of the form `25 = 10 + 15`. -/
theorem numeral_add {X : Type u}
    [One X] [Add X] [IsAddAssoc X] (m n : Nat) :
    (numeral m + numeral n : X) = numeral (m + n + 1) := by
  -- Induction on `n`, the second count. `n` is Lean's own `Nat`, so this is
  -- Lean's own induction: a case for `0` and a case for `k + 1`.
  induction n with
  | zero =>
    -- Goal: numeral m + numeral 0 = numeral (m + 0 + 1).
    -- Lean computes `m + 0 + 1` to `m + 1` by the definition of `+` on its
    -- `Nat`. `show` restates the goal in that computed form.
    show (numeral m + numeral 0 : X) = numeral (m + 1)
    -- numeral 0 is 1, and numeral (m + 1) is numeral m + 1.
    rw [numeral_zero, numeral_succ]
  | succ k ih =>
    -- ih   : numeral m + numeral k = numeral (m + k + 1)
    -- Goal : numeral m + numeral (k + 1) = numeral (m + (k + 1) + 1).
    -- Lean computes `m + (k + 1) + 1` to `(m + k + 1) + 1`.
    show (numeral m + numeral (k + 1) : X) = numeral ((m + k + 1) + 1)
    -- Left side: numeral m + (numeral k + 1).
    rw [numeral_succ k]
    -- Right side: numeral (m + k + 1) + 1.
    rw [numeral_succ (m + k + 1)]
    -- Left side: (numeral m + numeral k) + 1.
    rw [← IsAddAssoc.add_assoc]
    -- Left side: numeral (m + k + 1) + 1, which is the right side.
    rw [ih]

-- ## A Lean `Nat` used as an element of another type
--
-- An index `i : Fin n` and a dimension `n` are elements of Lean's own `Nat`.
-- To use one in a computation with elements of a type `X`, as in `i * a`
-- or `a ≤ n`, Lean has to be told how to read it in `X`. It is read as that
-- many ones added together, starting from `0`. Lean inserts the map by
-- itself and shows it as `↑n`; it can also be written `(n : X)`.
--
-- This is the same reading as a literal: the literal `3` is `1 + 1 + 1`
-- and `↑3` is `0 + 1 + 1 + 1` (`numeral_eq_leanNatCast`).
--
-- The map `natCast` of `Archimedean.lean` is a different one. It starts
-- from the project's natural numbers, not from Lean's.

/-- `leanNatCast n` is `0` with `1` added `n` times: `leanNatCast 0 = 0`,
`leanNatCast 1 = 0 + 1`, and so on. It reads an element of Lean's `Nat` in
a type that has a `0`, a `1` and an addition. -/
def leanNatCast {X : Type u} [Zero X] [One X] [Add X] : Nat → X
  | 0 => 0
  | n + 1 => leanNatCast n + 1

/-- An element of Lean's `Nat` is read in `X` by `leanNatCast`, so that
`a + n` can be written for `a : X` and `n : Nat`.

The priority is low so that a type with its own reading of Lean's `Nat`,
such as Lean's `Int`, keeps it. -/
instance (priority := low) {X : Type u} [Zero X] [One X] [Add X] :
    NatCast X :=
  ⟨leanNatCast⟩

/-- `↑n` is `leanNatCast n`. -/
theorem leanNatCast_def {X : Type u}
    [Zero X] [One X] [Add X] (n : Nat) : ((n : Nat) : X) = leanNatCast n := by
  rfl

/-- `↑0` is `0`. -/
theorem leanNatCast_zero {X : Type u}
    [Zero X] [One X] [Add X] : ((0 : Nat) : X) = 0 := by
  rfl

/-- `↑(n + 1)` is `↑n + 1`. -/
theorem leanNatCast_add_one {X : Type u}
    [Zero X] [One X] [Add X] (n : Nat) : ((n + 1 : Nat) : X) = (n : X) + 1 := by
  rfl

/-- `↑1` is `1`. This needs `0 + 1 = 1` in `X`. -/
theorem leanNatCast_one {X : Type u}
    [Zero X] [One X] [Add X] [IsZeroAdd X] : ((1 : Nat) : X) = 1 := by
  show (0 : X) + 1 = 1
  rw [IsZeroAdd.zero_add]

/-- A literal and the corresponding element of Lean's `Nat` are read the
same way: the sum of `n + 1` ones is `↑(n + 1)`.

  ∀ n : Nat,  numeral n = ↑(n + 1)

This needs `0 + 1 = 1` in `X`. -/
theorem numeral_eq_leanNatCast {X : Type u}
    [Zero X] [One X] [Add X] [IsZeroAdd X] (n : Nat) :
    (numeral n : X) = ((n + 1 : Nat) : X) := by
  induction n with
  | zero =>
    show (numeral 0 : X) = ((1 : Nat) : X)
    rw [numeral_zero, leanNatCast_one]
  | succ k ih =>
    rw [numeral_succ, leanNatCast_add_one, ih]

end Aim
