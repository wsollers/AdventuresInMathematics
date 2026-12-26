/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation
import Aim.Algebra.Operations.Interface.LawOfComposition
import Aim.Algebra.Operations.Interface.OppositeLaw
import Aim.Algebra.Operations.Interface.Translation
import Aim.Algebra.Operations.Interface.InducedLaw
import Aim.Algebra.Operations.Interface.QuotientLaw
import Aim.Algebra.Operations.Interface.LawOfAction
import Aim.Algebra.Operations.Theorems.LawOfComposition
import Aim.Algebra.Operations.Theorems.OppositeLaw
import Aim.Algebra.Operations.Theorems.Translation
import Aim.Algebra.Operations.Theorems.InducedLaw
import Aim.Algebra.Operations.Theorems.QuotientLaw
import Aim.Algebra.Operations.Theorems.LawOfAction

/-!
# Operations

Operations before their structures, in Bourbaki's words and order. The
references are to *Algebra I*, chapter I.

| File | Bourbaki's notion | Reference |
|---|---|---|
| `BinaryOperation` | the function of two arguments; `addition`, `multiplication` | |
| `LawOfComposition` | law of composition, as a mapping of `E × E` into `E`; the law on subsets | §1, no. 1, Definition 1, pp. 1–2 |
| `OppositeLaw` | opposite law | §1, no. 1, Definition 2, p. 2 |
| `InducedLaw` | stable subset, induced law | §1, no. 4, Definition 6, p. 6 |
| `QuotientLaw` | compatible relation, quotient law | §1, no. 6, Definition 11, p. 11 |
| `Translation` | left and right translation | §2, no. 2, Definition 4, p. 14 |
| `LawOfAction` | action, law of left and right action | §3, no. 1, Definition 1, p. 24 |

`Interface/` has the definitions and `Theorems/` the statements about them.
The laws an operation may satisfy are in `Aim/Algebra/Laws/Operation.lean`.
Elements with a special property (identity, invertible and so on) are in
`Aim/Algebra/Elements`. Homomorphisms and products of laws are not written.
-/
