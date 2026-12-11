import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Theorems.Axioms
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition
import Aim.NumberSystems.NaturalNumbers.Theorems.Ordering
import Aim.NumberSystems.NaturalNumbers.Theorems.Multiplication
import Aim.NumberSystems.NaturalNumbers.Theorems.Exponentiation
import Aim.NumberSystems.NaturalNumbers.Theorems.LeanNatCast
import Aim.NumberSystems.NaturalNumbers.Satisfies.AddCancelCommMonoid
import Aim.NumberSystems.NaturalNumbers.Satisfies.NaturalNumberAddition
import Aim.NumberSystems.NaturalNumbers.Satisfies.TotalOrder
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.Satisfies.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Constructions.Zermelo.Satisfies.NaturalNumbers

/-!
# Natural Numbers

Exports the natural-number contract, the theorems proved from it, the
certificates that the contract satisfies an algebraic structure or an
order structure, and the certificates of the available constructions.
The certificate that the natural numbers are a commutative semiring is in
`Theorems/Multiplication.lean`, after the theorems it cites.

The theorems follow Landau, *Foundations of Analysis*, Chapter I, one file
for each of his sections. `Theorems/Axioms.lean` is §1,
`Theorems/Addition.lean` is §2, `Theorems/Ordering.lean` is §3 and
`Theorems/Multiplication.lean` is §4.
`Theorems/Exponentiation.lean` is not from Landau, whose Chapter I has no
exponentiation. It has no certificate of its own: `^` is no part of a
monoid or a semiring, and the certificate for it is the construction's.
`Theorems/LeanNatCast.lean` is not from Landau: it lets an element of
Lean's own `Nat`, such as an index or a dimension, be used with a system of
natural numbers.
`Satisfies/` holds what the contract satisfies.
`Satisfies/NaturalNumberAddition.lean` is the one file that states the
general laws of a binary operation for the addition. The plan and the order
of work are in `architecture/natural-numbers.md`.
-/
