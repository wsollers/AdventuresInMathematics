import AimMathlibValidation.NaturalNumbers

/-!
# Every system of natural numbers is Mathlib's `ℕ`, relabelled

`NaturalNumbers.lean` compares `ℕ` with one system, `Aim.LeanNat`. This
file compares `ℕ` with every system: any type `N` that satisfies the
project's contract `Aim.NaturalNumbers`.

The maps between `ℕ` and `N`, and the theorems that they respect `0`, `1`,
the successor, `+`, `*`, `≤` and `<`, are in the project itself:
`Aim/Algebra/Numerals.lean` reads an element `n` of `ℕ` in `N` (written
`↑n`, or `(n : N)`), `toLeanNat` goes back, and
`Aim/NumberSystems/NaturalNumbers/Theorems/LeanNatCast.lean` has the
theorems. This file uses them for three checks.

1. **On `Aim.LeanNat` the map is the conversion** `fromMathlib` of
   `NaturalNumbers.lean`.
2. **One statement.** `exists_isomorphism` collects the maps and their
   properties.
3. **Theorems of `ℕ`, on any system.** The namespace `FromMathlib` carries
   theorems of Lean's core library to an arbitrary `N`.

With `NaturalNumbers.lean` this gives both directions. A theorem proved
from the contract holds on `ℕ` (the namespace `FromContract` there), and a
theorem about `ℕ` holds on every system (the namespace `FromMathlib`
here).

How a theorem about `ℕ` is carried in part 3: state it for `toLeanNat a`,
`toLeanNat b` and so on, apply `↑` to both sides, move `↑` inside the
operations, and remove each `↑(toLeanNat a)`.

Part 3 stays in this package and is not part of the project. In the
project a theorem about `+`, `*` or `≤` is proved from the contract, not
borrowed from Lean's library.

This file does not prove the project's own theorem that any two Peano
systems are isomorphic (NAT-001, stage 3). That theorem is about two
arbitrary systems and is proved from the project's recursion theorem. Here
one of the two systems is `ℕ`, and the recursion is Lean's.

Everything here is proved.

Throughout, `N` is a system of natural numbers, `a`, `b` and `c` are
elements of `N`, and `m`, `n` and `k` are elements of `ℕ`.
-/

namespace AimMathlibValidation.NaturalNumbers

universe u

open Aim.NaturalNumbers
  (toLeanNat leanNatCast_toLeanNat toLeanNat_leanNatCast leanNatCast_succ
   leanNatCast_add leanNatCast_mul leanNatCast_le_iff leanNatCast_lt_iff
   leanNatCast_unique)

-- ## 1. On `Aim.LeanNat` the map is the conversion

/-- On `Aim.LeanNat`, reading an element of `ℕ` is the conversion
`fromMathlib` of `NaturalNumbers.lean`.

The map is written `Nat.cast n` here and not `(n : Aim.LeanNat)`: an
element of `ℕ` is already accepted as an element of `Aim.LeanNat`, so Lean
would insert nothing. -/
theorem leanNatCast_leanNat (n : ℕ) :
    (Nat.cast n : Aim.LeanNat) = fromMathlib n := by
  have h := leanNatCast_unique fromMathlib fromMathlib_zero fromMathlib_succ n
  exact h.symm

-- ## 2. One statement

/-- Every system of natural numbers is `ℕ`, relabelled: there are maps in
both directions, each undoing the other, and the one from `ℕ` respects
`0`, the successor, `+`, `*`, `≤` and `<`. -/
theorem exists_isomorphism (N : Type u) [Aim.NaturalNumbers N] :
    ∃ f : ℕ → N, ∃ g : N → ℕ,
      (∀ a : N, f (g a) = a) ∧
      (∀ n : ℕ, g (f n) = n) ∧
      f 0 = 0 ∧
      (∀ n : ℕ, f (n + 1) = Aim.succ (f n)) ∧
      (∀ m n : ℕ, f (m + n) = f m + f n) ∧
      (∀ m n : ℕ, f (m * n) = f m * f n) ∧
      (∀ m n : ℕ, f m ≤ f n ↔ m ≤ n) ∧
      (∀ m n : ℕ, f m < f n ↔ m < n) := by
  exact ⟨fun n => (n : N), toLeanNat, leanNatCast_toLeanNat,
    toLeanNat_leanNatCast, Aim.leanNatCast_zero, leanNatCast_succ,
    leanNatCast_add, leanNatCast_mul, leanNatCast_le_iff, leanNatCast_lt_iff⟩

-- ## 3. Theorems of `ℕ`, on any system

/-- An element of `N` and an element of `ℕ` can be added: Lean reads the
second in `N`. -/
example {N : Type u} [Aim.NaturalNumbers N] (a : N) (n : ℕ) : N :=
  a + n

namespace FromMathlib

/-- `Nat.add_comm` on any system. The project proves this itself, as
`Aim.NaturalNumbers.add_comm`; the two are compared below. -/
theorem add_comm {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    a + b = b + a := by
  have h := congrArg (fun n : ℕ => (n : N))
    (Nat.add_comm (toLeanNat a) (toLeanNat b))
  simp only [leanNatCast_add, leanNatCast_toLeanNat] at h
  exact h

/-- `Nat.mul_comm` on any system. Not yet proved from the contract. -/
theorem mul_comm {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    a * b = b * a := by
  have h := congrArg (fun n : ℕ => (n : N))
    (Nat.mul_comm (toLeanNat a) (toLeanNat b))
  simp only [leanNatCast_mul, leanNatCast_toLeanNat] at h
  exact h

/-- `Nat.mul_assoc` on any system. Not yet proved from the contract. -/
theorem mul_assoc {N : Type u} [Aim.NaturalNumbers N] (a b c : N) :
    a * b * c = a * (b * c) := by
  have h := congrArg (fun n : ℕ => (n : N))
    (Nat.mul_assoc (toLeanNat a) (toLeanNat b) (toLeanNat c))
  simp only [leanNatCast_mul, leanNatCast_toLeanNat] at h
  exact h

/-- `Nat.left_distrib` on any system. Not yet proved from the contract. -/
theorem left_distrib {N : Type u} [Aim.NaturalNumbers N] (a b c : N) :
    a * (b + c) = a * b + a * c := by
  have h := congrArg (fun n : ℕ => (n : N))
    (Nat.left_distrib (toLeanNat a) (toLeanNat b) (toLeanNat c))
  simp only [leanNatCast_add, leanNatCast_mul, leanNatCast_toLeanNat] at h
  exact h

/-- `Nat.lt_add_one` on any system: every number is less than its
successor. Not yet proved from the contract. -/
theorem lt_succ_self {N : Type u} [Aim.NaturalNumbers N] (a : N) :
    a < Aim.succ a := by
  have h := (leanNatCast_lt_iff (N := N) (toLeanNat a) (toLeanNat a + 1)).mpr
    (Nat.lt_add_one (toLeanNat a))
  simp only [leanNatCast_succ, leanNatCast_toLeanNat] at h
  exact h

end FromMathlib

-- The theorem carried from `ℕ` and the theorem the project proves from
-- the contract have the same statement.

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    FromMathlib.add_comm a b = Aim.NaturalNumbers.add_comm a b := by
  rfl

-- ## Literals, with Mathlib present
--
-- In the project the literal `2` in `N` is `1 + 1`: it is `Aim.numeral 1`
-- (`Aim/Algebra/Numerals.lean`). In a file that imports Mathlib, as this
-- one does, Lean reads the literal `2` in `N` Mathlib's way, as `↑2`:
-- Mathlib gives that reading to every type in which an element of `ℕ` can
-- be read, and it takes precedence over the project's. The two readings
-- are equal, but not by unfolding definitions, so a comparison `by rfl`
-- between a statement written here and one written in the project fails
-- when a literal from `2` upward is involved. Rewrite with
-- `Aim.numeral_eq_leanNatCast` first, as below.
--
-- The literals `0` and `1` are read the same way in both.

/-- The literal `2` as this file reads it is the project's `2`. -/
example {N : Type u} [Aim.NaturalNumbers N] :
    (2 : N) = (Aim.numeral 1 : N) := by
  show ((1 + 1 : ℕ) : N) = Aim.numeral 1
  rw [Aim.numeral_eq_leanNatCast]

/-- So it is `1 + 1`. -/
example {N : Type u} [Aim.NaturalNumbers N] :
    (2 : N) = 1 + 1 := by
  show ((1 + 1 : ℕ) : N) = 1 + 1
  rw [leanNatCast_add, Aim.leanNatCast_one]

end AimMathlibValidation.NaturalNumbers
