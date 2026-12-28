/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field
import Aim.Algebra.Arithmetic.Division.Field
import Aim.Algebra.Numerals
import Aim.Borrowed.Power
import Aim.Borrowed.SquareRoot
import Aim.NumberSystems.NaturalNumbers.Theorems.Exponentiation

/-!
# Calculus

Scaffold for calculus definitions, theorem statements, and computational techniques:
limits and continuity, differentiation, integration, and series.

Proofs may be deferred while collecting statements. The underlying definitions and
results are shared with analysis, rather than duplicated. Formal development uses
the project-owned abstract interfaces, independently of a construction of the reals.

What the imports give:

| Import | Gives |
|---|---|
| `Aim/Algebra/Structures/Field.lean` | `Field`, `OrderedField`, `CompleteOrderedField`, `a - b`, `a / b`, `abs` |
| `Aim/Algebra/Arithmetic/Division/Field.lean` | the lemmas of a field, with those of `Arithmetic/Division/Basic.lean` and `Arithmetic/Multiplication/Basic.lean` (`mul_div_cancel_left₀`, `mul_div_cancel₀`, `add_mul`) |
| `Aim/Algebra/Numerals.lean` | the literals `2`, `3`, ... in a field |
| `Aim/Borrowed/Power.lean` | `x ^ 2` for `x` in a field, the exponent in Lean's `Nat`; `pow_zero`, `pow_succ`, `pow_two` |
| `Aim/Borrowed/SquareRoot.lean` | `sqrtNonneg` and `sqrtNonneg_spec` |
| `NaturalNumbers/Theorems/Exponentiation.lean` | a system of natural numbers `N` with `+`, `*` and `^`, and their theorems under `NaturalNumbers.` |

Not imported: the theorems of an ordered field
(`Aim/Algebra/Theorems/OrderedField/`) and of the absolute value
(`Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean`).

Two theorems named `pow_two` are in reach. `pow_two` is the borrowed one,
for `x ^ 2` in a field. `NaturalNumbers.pow_two` is for `a ^ (2 : N)`.
-/

namespace Aim

universe u

/-- The quadratic expression `a x² + b x + c`. -/
def quadratic {F : Type u} [Field F] (a b c x : F) : F :=
  a * x ^ 2 + b * x + c

theorem quadratic_eq_mul_monic {F : Type u} [Field F] (a b c x : F) (ha : a ≠ 0) :
    quadratic a b c x = a * (x * x + b / a * x + c / a) := by

  sorry



-- A check that the imports are in reach: a square in a field, written with
-- `^`. It is also the one declaration that keeps this file from being read
-- as an aggregator by `scripts/check_conventions.py`. Delete it when the
-- first note is written.
example {F : Type u} [Field F] (x : F) : x ^ 2 = x * x := by
  exact pow_two x

end Aim
