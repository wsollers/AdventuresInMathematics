/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Borrowed.SquareRoot

/-!
# Borrowed functions

Functions the project uses before it can construct them. Each file holds
one function and says, at its top, what is borrowed, what is built on it and
what repays it.

There is no `axiom` in this folder. A function is borrowed in one of two
ways: an existence statement whose proof is open, with the function chosen
from it (the square root); or, when it comes to that, a class that states
the properties of the function.

| File | Function | Borrowed as | Repaid by |
|---|---|---|---|
| `SquareRoot.lean` | `sqrtNonneg` | the open statement `exists_nonneg_square_root` | a proof from completeness |

Still to come, not started: exponentiation, with the build-out of the
number systems; the trigonometric functions, with the calculus refresher.

The folder was made on 10 December 2026.
-/
