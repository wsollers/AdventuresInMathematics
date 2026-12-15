/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Numerals

/-!
# Divisibility, even and odd

`a ∣ b`, read "`a` divides `b`", means that `b = a * c` for some `c`. The
definition asks only for a multiplication, so it is stated once here and
holds for the natural numbers, for the integers and for a field. Olmsted
states it for the natural numbers: "A natural number `m` divides a natural
number `k` (in symbols: `m ∣ k`) if and only if there exists a natural
number `n` such that `k = mn`."

The symbol `∣` is typed `\|` or `\mid`. It is not the bar `|` of the
keyboard.

| Here | Meaning | Mathlib |
|---|---|---|
| `a ∣ b` | `b = a * c` for some `c` | `a ∣ b`, the same statement |
| `dvd_def` | `a ∣ b ↔ ∃ c, b = a * c` | `dvd_def` |
| `IsDivisor a b`, `IsFactor a b` | `a ∣ b` | no such name |
| `IsMultiple b a` | `a ∣ b` | no such name |
| `Even a` | `a = r + r` for some `r` | `Even`, the same statement |
| `Odd a` | `a = 2 * k + 1` for some `k` | `Odd`, the same statement |

**Three words for one statement.** Olmsted: "If `m ∣ k`, `m` is called a
divisor or factor of `k`, and `k` is called a multiple of `m`." So
`IsDivisor`, `IsFactor` and `IsMultiple` are each an `abbrev` for `∣`:
wherever one is written, `∣` is what Lean sees, and every theorem about `∣`
applies with nothing to unfold. Note the order of `IsMultiple b a`: the
multiple is written first.

**Even.** Mathlib's definition is `a = r + r`, which asks only for an
addition. Olmsted writes `b = 2n`. That the two say the same is
`even_iff_exists_two_mul` in `Theorems/Divisibility.lean`.

**Lean's own `Nat`.** Lean already has a `∣` for its own `Nat`, with this
same definition. The instance here has low priority, so on Lean's `Nat` the
symbol keeps Lean's meaning, as `^` does (`Aim/Borrowed/Power.lean`).

The laws of `∣` are in `Theorems/Divisibility.lean`. What is special to the
natural numbers (primes, the least divisor, division with a remainder) is
under `Aim/NumberSystems/NaturalNumbers/Theorems/`.

Cite `dvd_def`; do not unfold the instance.

Source: Olmsted, *The Real Number System*, §401, Definition I (p. 48), and
§403, Note 2 (p. 51), for even and odd.

Throughout, `X` is a type with a multiplication and `a`, `b` and `c` are
elements of `X`.
-/

namespace Aim

universe u

-- ## Divides

/-- `a ∣ b`: `a` divides `b`, that is, `b = a * c` for some `c`. -/
instance (priority := low) {X : Type u} [Mul X] : Dvd X :=
  ⟨fun a b => ∃ c : X, b = a * c⟩

/-- `a ∣ b` exactly when `b = a * c` for some `c`. This is the definition
of `∣`; cite it instead of unfolding the instance. -/
theorem dvd_def {X : Type u} [Mul X] {a b : X} :
    a ∣ b ↔ ∃ c : X, b = a * c := by
  exact Iff.rfl

-- ## Divisor, factor, multiple

/-- `a` is a divisor of `b`: `a ∣ b`. -/
abbrev IsDivisor {X : Type u} [Mul X] (a b : X) : Prop :=
  a ∣ b

/-- `a` is a factor of `b`: `a ∣ b`. The same statement as `IsDivisor a b`. -/
abbrev IsFactor {X : Type u} [Mul X] (a b : X) : Prop :=
  a ∣ b

/-- `b` is a multiple of `a`: `a ∣ b`. The multiple is written first. -/
abbrev IsMultiple {X : Type u} [Mul X] (b a : X) : Prop :=
  a ∣ b

-- ## Even and odd

/-- `a` is even: `a = r + r` for some `r`. -/
def Even {X : Type u} [Add X] (a : X) : Prop :=
  ∃ r : X, a = r + r

/-- `a` is odd: `a = 2 * k + 1` for some `k`. -/
def Odd {X : Type u} [One X] [Add X] [Mul X] (a : X) : Prop :=
  ∃ k : X, a = 2 * k + 1

end Aim
