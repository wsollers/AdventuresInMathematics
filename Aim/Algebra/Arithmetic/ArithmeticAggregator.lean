import Aim.Algebra.Arithmetic.Addition.AdditionAggregator
import Aim.Algebra.Arithmetic.Multiplication.MultiplicationAggregator

/-!
# Arithmetic

One folder for each operation. Each folder defines its operation for any
type that has the symbol, relates the classes of that symbol to the laws of
one operation, and then has the lemmas derived from those laws.

| Layer | Where | What it says |
|---|---|---|
| Laws of one operation | `Aim/Algebra/Operations/`, `Aim/Algebra/Elements/` | a law of any `op`, with no `+` and no `*` |
| The operation | `Addition/Addition.lean`, `Multiplication/Multiplication.lean` | `addition X` is the `op` written `+` |
| Its laws | `Addition/Properties.lean`, `Multiplication/Properties.lean` | a class of `+` is a law of `addition X` |
| The magma | `Addition/PointedMagma.lean`, `Multiplication/PointedMagma.lean` | the tuple `(X, 0, addition X)`, with its laws as certificates |
| A number system | `Aim/NumberSystems/NaturalNumbers/Satisfies/` | `addition N` has these laws, and `(N, 0, +)` is the tuple at `N` |

`Addition/` has the derived lemmas of `+`. Those of negation, subtraction,
multiplication and division are still under `Aim/Algebra/Theorems/`.
-/
