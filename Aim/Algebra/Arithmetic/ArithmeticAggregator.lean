import Aim.Algebra.Arithmetic.Addition.AdditionAggregator
import Aim.Algebra.Arithmetic.Subtraction.SubtractionAggregator
import Aim.Algebra.Arithmetic.Multiplication.MultiplicationAggregator
import Aim.Algebra.Arithmetic.Division.DivisionAggregator
import Aim.Algebra.Arithmetic.AbsoluteValue.AbsoluteValueAggregator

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

| Folder | Derived lemmas of |
|---|---|
| `Addition/` | `a + b` |
| `Subtraction/` | `-x` and `a - b` |
| `Multiplication/` | `a * b` |
| `Division/` | `x⁻¹` and `a / b` |
| `AbsoluteValue/` | `abs a` |

In each folder `Basic.lean` has the lemmas of the operation alone, each
stated for the weakest structure that proves it, and the other files have
the lemmas of the operation and order. `Subtraction/`, `Division/` and
`AbsoluteValue/` define no generic operation: `-x` and `x⁻¹` are not laws
of composition, and `a - b` and `a / b` are defined from them.

The lemmas of multiplication and order in `Multiplication/`, and those of
division and order in `Division/`, ask for an ordered field. The first
could ask for a strictly ordered ring once that structure is shown to have
positive products.
-/
