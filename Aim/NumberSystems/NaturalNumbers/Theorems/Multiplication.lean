import Aim.NumberSystems.NaturalNumbers.Theorems.Addition

/-!
# Multiplication on the natural numbers

Landau, *Foundations of Analysis*, Chapter I, §4, pp. 14–17, read for a
system whose first number is `0`.

The contract gives two equations for `*`, and in both the second factor
is the one that is taken apart:

* `a * 0 = 0` (`IsMulZero.mul_zero`);
* `a * succ b = a * b + a` (`NaturalNumbers.mul_succ`).

Everything in this file is proved from those two equations, the theorems
of `Theorems/Addition.lean` and induction. Nothing here uses how a system
of natural numbers is constructed, so each theorem holds for every
construction.

Each theorem assumes `[NaturalNumberMultiplication N]`, the multiplication
layer of the contract (`Interface/NaturalNumbers.lean`), and not the whole
contract. So nothing here uses the order. `NaturalNumbers N` extends that
class, so each theorem is true of every system of natural numbers.

The statements, in the order they are to be written and proved:

| Here | Statement | Landau |
|---|---|---|
| `zero_mul` | `0 * a = 0` | |
| `succ_mul` | `succ a * b = a * b + b` | |
| `mul_one` | `a * 1 = a` | |
| `one_mul` | `1 * a = a` | |
| `mul_comm` | `a * b = b * a` | Theorem 29 |
| `mul_add` | `a * (b + c) = a * b + a * c` | Theorem 30 |
| `add_mul` | `(a + b) * c = a * c + b * c` | |
| `mul_assoc` | `a * b * c = a * (b * c)` | Theorem 31 |

Each of these except `succ_mul` is one of the laws of
`Aim/Algebra/Laws/Operation.lean`, and the instance that says so follows
the theorem. With the right absorbing law, which the contract gives, and
the laws of addition, they make the natural numbers a commutative
semiring. That certificate is not written yet.

Not in this file: Theorem 28 (there is exactly one operation satisfying
the two equations) and Theorems 32 to 36 (multiplication and `<`).

Statements and proofs are exercises for the learner.

Throughout, `N` is a system of natural numbers and `a`, `b` and `c` are
elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

end NaturalNumbers
end Aim
