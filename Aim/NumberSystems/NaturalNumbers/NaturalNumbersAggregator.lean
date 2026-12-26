import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Theorems.Axioms
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition
import Aim.NumberSystems.NaturalNumbers.Theorems.Ordering
import Aim.NumberSystems.NaturalNumbers.Theorems.Multiplication
import Aim.NumberSystems.NaturalNumbers.Theorems.Exponentiation
import Aim.NumberSystems.NaturalNumbers.Theorems.LeanNatCast
import Aim.NumberSystems.NaturalNumbers.Theorems.WellOrdering
import Aim.NumberSystems.NaturalNumbers.Theorems.Divisibility
import Aim.NumberSystems.NaturalNumbers.Theorems.LowestTerms
import Aim.NumberSystems.NaturalNumbers.Theorems.Division
import Aim.NumberSystems.NaturalNumbers.Theorems.GCD
import Aim.NumberSystems.NaturalNumbers.Satisfies.AddCancelCommMonoid
import Aim.NumberSystems.NaturalNumbers.Satisfies.NaturalNumberAddition
import Aim.NumberSystems.NaturalNumbers.Satisfies.CommMonoid
import Aim.NumberSystems.NaturalNumbers.Satisfies.NaturalNumberMultiplication
import Aim.NumberSystems.NaturalNumbers.Satisfies.TotalOrder
import Aim.NumberSystems.NaturalNumbers.Satisfies.LinearOrder
import Aim.NumberSystems.NaturalNumbers.Satisfies.IsOrderedAddMonoid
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
Five files follow Olmsted, *The Real Number System*, one for each of his
sections on composite and prime numbers (added 15 December 2026).
`Theorems/Divisibility.lean` is §401: composite and prime numbers, the
least divisor, the infinitude of the primes and the product of primes.
`Theorems/LowestTerms.lean` is §402: relatively prime numbers.
`Theorems/Division.lean` is §403: the Archimedean property, the
Fundamental Theorem of Euclid (quotient and remainder), even and odd.
`Theorems/GCD.lean` is §408: the greatest common divisor and the least
common multiple. `Theorems/WellOrdering.lean` is the well-ordering
principle, which those proofs cite (Landau's Theorem 27). The relation
`∣` itself and its laws are in `Aim/Algebra/Divisibility.lean` and
`Aim/Algebra/Theorems/Divisibility.lean`, because they need only `*` and
`+`. `Theorems/Divisibility.lean` imports
`Aim/Analysis/Sequences/PartialSums.lean` for the product of the first
terms of a sequence.
`Satisfies/` holds what the contract satisfies.
`Satisfies/NaturalNumberAddition.lean` states the general laws of a binary
operation for the addition, and `Satisfies/NaturalNumberMultiplication.lean`
for the multiplication. `Satisfies/AddCancelCommMonoid.lean` and
`Satisfies/CommMonoid.lean` have the tuples `(N, 0, +)` and `(N, 1, *)`. The plan and the order
of work are in `architecture/natural-numbers.md`.
-/
