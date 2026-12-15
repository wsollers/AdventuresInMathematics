import Aim.Algebra.Numerals
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition
import Aim.NumberSystems.NaturalNumbers.Theorems.Ordering

/-!
# Lean's `Nat` and a system of natural numbers

Lean's own `Nat` appears wherever Lean counts: an index `i : Fin n`, a
dimension `n`, the digits of a literal. A system of natural numbers `N` is
the project's object. This file lets the two be used together.

`Aim/Algebra/Numerals.lean` reads an element `n` of Lean's `Nat` in any
type with a `0`, a `1` and an addition, as `0` with `1` added `n` times.
Lean inserts that map by itself and shows it as `↑n`. So for `a : N` and
`n : Nat` the statement `a + n ≤ b` is accepted and means `a + ↑n ≤ b`.

A proof about such a statement has to move `↑` past the operations. The
theorems here say that it can:

| Here | Statement |
|---|---|
| `add_one` | `a + 1 = succ a` |
| `leanNatCast_succ` | `↑(n + 1) = succ ↑n` |
| `leanNatCast_add` | `↑(m + n) = ↑m + ↑n` |
| `leanNatCast_mul` | `↑(m * n) = ↑m * ↑n` |
| `leanNatCast_le_iff` | `↑m ≤ ↑n` exactly when `m ≤ n` |
| `leanNatCast_lt_iff` | `↑m < ↑n` exactly when `m < n` |
| `leanNatCast_injective` | if `↑m = ↑n` then `m = n` |
| `leanNatCast_surjective` | every element of `N` is `↑n` for some `n` |
| `leanNatCast_unique` | a map that respects `0` and `succ` is `↑` |

`↑0 = 0` and `↑1 = 1` are `leanNatCast_zero` and `leanNatCast_one` of
`Numerals.lean`; they hold in more types than `N`.

The other direction is `toLeanNat`: the element of Lean's `Nat` that `↑`
sends to a given element of `N`. It is chosen from `leanNatCast_surjective`
and so does not compute. An element of `N` is therefore not accepted where
Lean asks for a `Nat`, as in `Fin a`; write `Fin (toLeanNat a)`. The
theorems about it are the same list read backwards.

Together: `↑` and `toLeanNat` undo each other and respect `0`, `1`, the
successor, `+`, `*`, `≤` and `<`. Every system of natural numbers is Lean's
`Nat` with the elements renamed.

One exception: `Aim.LeanNat`. It is Lean's `Nat` under another name, so an
element of Lean's `Nat` is already accepted as an element of it and Lean
inserts no map. For `a : LeanNat` and `n : Nat`, `a + n` is then rejected,
because Lean looks for an addition of two different types. Write
`a + Nat.cast n`, or give `n` the type `LeanNat`. On an abstract `N` the
mixed form works as described.

Two things this file is not.

* It is not a way to prove the theorems of arithmetic. The theorems about
  `+`, `*` and `≤` on `N` are proved from the contract, in `Addition.lean`
  and `Ordering.lean`, and not by carrying a theorem about Lean's `Nat`
  across. Theorems carried across are in the validation package, as a
  check.
* It is not the theorem that any two Peano systems are isomorphic. That
  theorem is about two arbitrary systems and rests on the project's
  recursion theorem. Here one of the two is Lean's `Nat`, and the recursion
  is Lean's own.

These proofs are written out; they are not exercises. Some of them use
theorems about Lean's `Nat` from Lean's core library, for the side of each
statement that is about Lean's `Nat`.

Throughout, `N` is a system of natural numbers, `a` and `b` are elements of
`N`, and `m`, `n` and `k` are elements of Lean's `Nat`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## Adding one

/-- `a + 1 = succ a`: adding one gives the successor. -/
theorem add_one {N : Type u} [NaturalNumbers N] (a : N) :
    a + 1 = succ a := by
  rw [one_eq_succ_zero, add_succ, IsAddZero.add_zero]

-- ## From Lean's `Nat` to `N`

/-- `↑(n + 1) = succ ↑n`: adding one in Lean's `Nat` is the successor in
`N`. -/
theorem leanNatCast_succ {N : Type u} [NaturalNumbers N] (n : Nat) :
    ((n + 1 : Nat) : N) = succ (n : N) := by
  rw [leanNatCast_add_one, add_one]

/-- `↑(m + n) = ↑m + ↑n`. -/
theorem leanNatCast_add {N : Type u} [NaturalNumbers N] (m n : Nat) :
    ((m + n : Nat) : N) = (m : N) + (n : N) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, leanNatCast_zero, IsAddZero.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, leanNatCast_succ, leanNatCast_succ, add_succ, ih]

/-- `↑(m * n) = ↑m * ↑n`. -/
theorem leanNatCast_mul {N : Type u} [NaturalNumbers N] (m n : Nat) :
    ((m * n : Nat) : N) = (m : N) * (n : N) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, leanNatCast_zero, IsMulZero.mul_zero]
  | succ k ih =>
    rw [Nat.mul_add_one, leanNatCast_add, leanNatCast_succ, mul_succ, ih]

/-- Every element of `N` is `↑n` for some `n` in Lean's `Nat`. -/
theorem leanNatCast_surjective {N : Type u} [NaturalNumbers N] (a : N) :
    ∃ n : Nat, (n : N) = a := by
  refine zero_induction (fun a => ∃ n : Nat, (n : N) = a) ?_ ?_ a
  · -- zero
    exact ⟨0, leanNatCast_zero⟩
  · -- step
    intro b ih
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [leanNatCast_succ, hn]

/-- If `↑m = ↑n` then `m = n`. -/
theorem leanNatCast_injective {N : Type u} [NaturalNumbers N] (m n : Nat) :
    (m : N) = (n : N) → m = n := by
  induction m generalizing n with
  | zero =>
    intro h
    cases n with
    | zero =>
      rfl
    | succ k =>
      rw [leanNatCast_zero, leanNatCast_succ] at h
      exact absurd h (zero_not_succ (k : N))
  | succ j ih =>
    intro h
    cases n with
    | zero =>
      rw [leanNatCast_zero, leanNatCast_succ] at h
      exact absurd h.symm (zero_not_succ (j : N))
    | succ k =>
      rw [leanNatCast_succ, leanNatCast_succ] at h
      have hjk := ih k (PeanoSystem.succ_injective h)
      rw [hjk]

/-- A map from Lean's `Nat` to `N` that respects `0` and the successor is
`↑`. -/
theorem leanNatCast_unique {N : Type u} [NaturalNumbers N] (f : Nat → N)
    (hzero : f 0 = 0) (hsucc : ∀ n : Nat, f (n + 1) = succ (f n)) (n : Nat) :
    f n = (n : N) := by
  induction n with
  | zero =>
    rw [hzero, leanNatCast_zero]
  | succ k ih =>
    rw [hsucc, leanNatCast_succ, ih]

/-- `↑m ≤ ↑n` exactly when `m ≤ n`. -/
theorem leanNatCast_le_iff {N : Type u} [NaturalNumbers N] (m n : Nat) :
    (m : N) ≤ (n : N) ↔ m ≤ n := by
  rw [NaturalNumbers.le_iff_exists_add (m : N) (n : N)]
  constructor
  · -- from `N` to Lean's `Nat`
    intro h
    obtain ⟨d, hd⟩ := h
    obtain ⟨k, hk⟩ := leanNatCast_surjective d
    rw [← hk, ← leanNatCast_add] at hd
    have hn := leanNatCast_injective n (m + k) hd
    rw [hn]
    exact Nat.le_add_right m k
  · -- from Lean's `Nat` to `N`
    intro h
    obtain ⟨k, hk⟩ := Nat.le.dest h
    refine ⟨(k : N), ?_⟩
    rw [← leanNatCast_add, hk]

/-- `↑m < ↑n` exactly when `m < n`. -/
theorem leanNatCast_lt_iff {N : Type u} [NaturalNumbers N] (m n : Nat) :
    (m : N) < (n : N) ↔ m < n := by
  rw [NaturalNumbers.lt_iff_le_not_le (m : N) (n : N),
    leanNatCast_le_iff, leanNatCast_le_iff]
  exact Nat.lt_iff_le_and_not_ge.symm

-- ## From `N` to Lean's `Nat`

/-- The element of Lean's `Nat` that `↑` sends to `a`. It does not
compute. -/
noncomputable def toLeanNat {N : Type u} [NaturalNumbers N] (a : N) : Nat :=
  Classical.choose (leanNatCast_surjective a)

/-- `↑(toLeanNat a) = a`. -/
theorem leanNatCast_toLeanNat {N : Type u} [NaturalNumbers N] (a : N) :
    ((toLeanNat a : Nat) : N) = a := by
  exact Classical.choose_spec (leanNatCast_surjective a)

/-- `toLeanNat ↑n = n`. -/
theorem toLeanNat_leanNatCast {N : Type u} [NaturalNumbers N] (n : Nat) :
    toLeanNat (n : N) = n := by
  apply leanNatCast_injective (N := N)
  rw [leanNatCast_toLeanNat]

/-- If `toLeanNat a = toLeanNat b` then `a = b`. -/
theorem toLeanNat_injective {N : Type u} [NaturalNumbers N] (a b : N) :
    toLeanNat a = toLeanNat b → a = b := by
  intro h
  have hcast := congrArg (fun n : Nat => (n : N)) h
  simp only [leanNatCast_toLeanNat] at hcast
  exact hcast

/-- `toLeanNat 0 = 0`. -/
theorem toLeanNat_zero {N : Type u} [NaturalNumbers N] :
    toLeanNat (0 : N) = 0 := by
  apply leanNatCast_injective (N := N)
  rw [leanNatCast_toLeanNat, leanNatCast_zero]

/-- `toLeanNat 1 = 1`. -/
theorem toLeanNat_one {N : Type u} [NaturalNumbers N] :
    toLeanNat (1 : N) = 1 := by
  apply leanNatCast_injective (N := N)
  rw [leanNatCast_toLeanNat, leanNatCast_one]

/-- `toLeanNat (succ a) = toLeanNat a + 1`. -/
theorem toLeanNat_succ {N : Type u} [NaturalNumbers N] (a : N) :
    toLeanNat (succ a) = toLeanNat a + 1 := by
  apply leanNatCast_injective (N := N)
  rw [leanNatCast_toLeanNat, leanNatCast_succ, leanNatCast_toLeanNat]

/-- `toLeanNat (a + b) = toLeanNat a + toLeanNat b`. -/
theorem toLeanNat_add {N : Type u} [NaturalNumbers N] (a b : N) :
    toLeanNat (a + b) = toLeanNat a + toLeanNat b := by
  apply leanNatCast_injective (N := N)
  rw [leanNatCast_toLeanNat, leanNatCast_add, leanNatCast_toLeanNat,
    leanNatCast_toLeanNat]

/-- `toLeanNat (a * b) = toLeanNat a * toLeanNat b`. -/
theorem toLeanNat_mul {N : Type u} [NaturalNumbers N] (a b : N) :
    toLeanNat (a * b) = toLeanNat a * toLeanNat b := by
  apply leanNatCast_injective (N := N)
  rw [leanNatCast_toLeanNat, leanNatCast_mul, leanNatCast_toLeanNat,
    leanNatCast_toLeanNat]

/-- `toLeanNat a ≤ toLeanNat b` exactly when `a ≤ b`. -/
theorem toLeanNat_le_iff {N : Type u} [NaturalNumbers N] (a b : N) :
    toLeanNat a ≤ toLeanNat b ↔ a ≤ b := by
  rw [← leanNatCast_le_iff (N := N), leanNatCast_toLeanNat,
    leanNatCast_toLeanNat]

/-- `toLeanNat a < toLeanNat b` exactly when `a < b`. -/
theorem toLeanNat_lt_iff {N : Type u} [NaturalNumbers N] (a b : N) :
    toLeanNat a < toLeanNat b ↔ a < b := by
  rw [← leanNatCast_lt_iff (N := N), leanNatCast_toLeanNat,
    leanNatCast_toLeanNat]

end NaturalNumbers
end Aim
