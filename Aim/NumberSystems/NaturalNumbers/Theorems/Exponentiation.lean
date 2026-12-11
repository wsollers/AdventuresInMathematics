import Aim.NumberSystems.NaturalNumbers.Theorems.Multiplication

/-!
# Exponentiation on the natural numbers

Not from Landau: *Foundations of Analysis*, Chapter I, has no
exponentiation.

The contract gives two equations for `^`, and in both the exponent is the
one that is taken apart:

* `a ^ 0 = 1` (`NaturalNumbers.pow_zero`);
* `a ^ succ b = a ^ b * a` (`NaturalNumbers.pow_succ`).

Everything in this file is to be proved from those two equations, the
theorems of `Theorems/Addition.lean` and `Theorems/Multiplication.lean`,
and induction. Nothing here uses how a system of natural numbers is
constructed, so each theorem holds for every construction.

Each theorem assumes `[NaturalNumberExponentiation N]`, the exponentiation
layer of the contract (`Interface/NaturalNumbers.lean`), and not the whole
contract. So nothing here uses the order. `NaturalNumbers N` extends that
class, so each theorem is true of every system of natural numbers.

The statements, in the order they are to be proved:

| Here | Statement | Induction on |
|---|---|---|
| `pow_one` | `a ^ 1 = a` | none |
| `one_pow` | `1 ^ a = 1` | `a` |
| `zero_pow_succ` | `0 ^ succ a = 0` | none |
| `pow_add` | `a ^ (b + c) = a ^ b * a ^ c` | `c` |
| `mul_pow` | `(a * b) ^ c = a ^ c * b ^ c` | `c` |
| `pow_mul` | `a ^ (b * c) = (a ^ b) ^ c` | `c` |
| `pow_two` | `a ^ 2 = a * a` | none |

`pow_mul` cites `pow_add`. The step of `mul_pow` is the one that needs
multiplication to be both associative and commutative.

There is no certificate at the end of this file. Exponentiation is not
associative and not commutative, and `1` is an identity for it on the
right only, so it is no part of a monoid or a semiring. Its laws relate it
to `+` and `*`. The certificate for `^` is the construction's: it supplies
`^` and proves the two equations
(`Constructions/LeanNat/Satisfies/NaturalNumbers.lean`).

`0 ^ 0 = 1`, by `pow_zero`. So `0 ^ a = 0` needs `a` to be a successor,
and is stated that way.

The exponent here is an element of `N`. With `Aim/Borrowed/Power.lean`
imported, a literal exponent is read as an element of Lean's `Nat` and
`a ^ 2` is the borrowed power; `pow_two` therefore writes `a ^ (2 : N)`.

The seven statements are written. Their proofs are open.

Throughout, `N` is a system of natural numbers and `a`, `b` and `c` are
elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## One and zero

/-- `a ^ 1 = a`: one is a right identity for exponentiation. -/
theorem pow_one {N : Type u} [NaturalNumberExponentiation N] (a : N) :
    a ^ (1 : N) = a := by
  sorry

/-- `1 ^ a = 1`: every power of one is one. -/
theorem one_pow {N : Type u} [NaturalNumberExponentiation N] (a : N) :
    (1 : N) ^ a = 1 := by
  sorry

/-- `0 ^ succ a = 0`: a power of zero with a successor as exponent is
zero. -/
theorem zero_pow_succ {N : Type u} [NaturalNumberExponentiation N] (a : N) :
    (0 : N) ^ succ a = 0 := by
  sorry

-- ## The laws of exponents

/-- A sum in the exponent is a product of powers. -/
theorem pow_add {N : Type u} [NaturalNumberExponentiation N] (a b c : N) :
    a ^ (b + c) = a ^ b * a ^ c := by
  sorry

/-- A power of a product is the product of the powers. -/
theorem mul_pow {N : Type u} [NaturalNumberExponentiation N] (a b c : N) :
    (a * b) ^ c = a ^ c * b ^ c := by
  sorry

/-- A product in the exponent is a power of a power. -/
theorem pow_mul {N : Type u} [NaturalNumberExponentiation N] (a b c : N) :
    a ^ (b * c) = (a ^ b) ^ c := by
  sorry

-- ## The square

/-- `a ^ 2 = a * a`. -/
theorem pow_two {N : Type u} [NaturalNumberExponentiation N] (a : N) :
    a ^ (2 : N) = a * a := by
  sorry

end NaturalNumbers
end Aim
