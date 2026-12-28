import Aim.Algebra.Arithmetic.Addition.Addition
import Aim.Algebra.Arithmetic.Addition.Properties
import Aim.Algebra.Arithmetic.Addition.PointedMagma
import Aim.Algebra.Arithmetic.Addition.Basic
import Aim.Algebra.Arithmetic.Addition.Cancellation
import Aim.Algebra.Arithmetic.Addition.Order
import Aim.Algebra.Arithmetic.Addition.Signs
import Aim.Algebra.Arithmetic.Addition.Rules

/-!
# Abstract addition

`Addition.lean` defines `addition X`, the binary operation that `X` writes
`+`. `Properties.lean` relates the classes of `+` to the laws of that
operation. `PointedMagma.lean` has the tuple `(X, 0, addition X)`. The remaining files give identity and rearrangement, equality
cancellation, translation of inequalities, and signs of sums. The arithmetic
tactics use the registrations in `Rules.lean`.
-/
