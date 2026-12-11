/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Borrowed.SquareRoot
import Aim.Borrowed.Power

/-!
# Borrowed functions

Functions the project uses before it can construct them. Each file holds
one function and says, at its top, what is borrowed, what is built on it and
what repays it.

There is no `axiom` in this folder. A function is borrowed in one of three
ways: an existence statement whose proof is open, with the function chosen
from it (the square root); a type of Lean's used where the project's own is
to come, with nothing left open (the power, whose exponent is in Lean's
`Nat`); or, when it comes to that, a class that states the properties of
the function.

| File | Function | Borrowed as | Repaid by |
|---|---|---|---|
| `SquareRoot.lean` | `sqrtNonneg` | the open statement `exists_nonneg_square_root` | a proof from completeness |
| `Power.lean` | `x ^ n`, `leanNatPow` | Lean's `Nat` as the type of the exponent; nothing is open | exponentiation on the project's natural numbers, and a theorem that the two powers agree |

Exponentiation on the project's natural numbers is in
`Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean`, its proofs
open. Still to come, not started: the power of a field element with an
exponent in the project's natural numbers; the trigonometric functions,
with the calculus refresher.

The folder was made on 10 December 2026.
-/
