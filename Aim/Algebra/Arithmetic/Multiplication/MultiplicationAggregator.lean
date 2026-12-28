import Aim.Algebra.Arithmetic.Multiplication.Multiplication
import Aim.Algebra.Arithmetic.Multiplication.Properties
import Aim.Algebra.Arithmetic.Multiplication.PointedMagma
import Aim.Algebra.Arithmetic.Multiplication.Basic
import Aim.Algebra.Arithmetic.Multiplication.Ring
import Aim.Algebra.Arithmetic.Multiplication.ZeroDivisors
import Aim.Algebra.Arithmetic.Multiplication.Order
import Aim.Algebra.Arithmetic.Multiplication.Rules
import Aim.Algebra.Arithmetic.Multiplication.Signs
import Aim.Algebra.Arithmetic.Multiplication.NumeralRules

/-!
# Multiplication

| File | Holds |
|---|---|
| `Multiplication.lean` | `multiplication X`, the operation written `*` on any type that has it |
| `Properties.lean` | each class of `*` is a law of that operation |
| `PointedMagma.lean` | the tuple `(X, 1, multiplication X)` |
| `Basic.lean` | the laws under their short names, the derivations, the uniqueness of `1`, and rearrangement |
| `Ring.lean` | multiplication with `-x` and `a - b`, in a commutative ring |
| `ZeroDivisors.lean` | a product is zero only when a factor is |
| `Order.lean` | multiplication and order |
| `Signs.lean` | the sign of a product |
| `Rules.lean`, `NumeralRules.lean` | registrations for the arithmetic tactics |
-/
