import Aim.Algebra.Arithmetic.Multiplication.Multiplication
import Aim.Algebra.Arithmetic.Multiplication.Properties
import Aim.Algebra.Arithmetic.Multiplication.PointedMagma

/-!
# Abstract multiplication

`Multiplication.lean` defines `multiplication X`, the binary operation that
`X` writes `*`. `Properties.lean` relates the classes of `*` to the laws of
that operation. `PointedMagma.lean` has the tuple
`(X, 1, multiplication X)`. The derived lemmas of multiplication have not moved here:
they are in `Aim/Algebra/Theorems/Operation.lean`,
`Aim/Algebra/Theorems/Field.lean` and
`Aim/Algebra/Theorems/OrderedField/Multiplication/`.
-/
