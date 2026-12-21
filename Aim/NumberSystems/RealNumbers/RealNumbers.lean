import Aim.Algebra.Structures.Field

/-!
# The real-number contract

The real numbers are a complete ordered field. The class `RealNumbers` is
the contract: what a construction must supply and prove to be the real
numbers.

This file is a forward declaration. It names the contract and nothing more.
There is no construction here, no decimal expansion, and no cast from the
natural numbers or the rational numbers. A statement about the real numbers
is written for a type `R` with `[RealNumbers R]`, and every theorem about a
complete ordered field, an ordered field or a field applies to `R`.

A construction (Dedekind cuts, Cauchy sequences, nested intervals) belongs
later, under `Constructions/`, with a certificate that it satisfies this
contract. Once a type `D` is proved to be a complete ordered field, the
certificate is `instance : RealNumbers D := { }`.

A complete ordered field is not automatically read as `RealNumbers`: the
certificate has to be written.
-/

namespace Aim

universe u

/-- The real numbers: a complete ordered field. Completeness speaks of the
sets of the selected model on `R`. -/
class RealNumbers (R : Type u) [SetModel R] extends CompleteOrderedField R

end Aim
