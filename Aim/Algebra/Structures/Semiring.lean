/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Monoid

/-!
# Commutative semirings

The noun for two operations that the natural numbers certify against. A
commutative semiring is

* a commutative monoid under `+`, with identity `0`;
* a commutative monoid under `*`, with identity `1`;
* multiplication distributing over addition, from the left and from the
  right (`IsDistrib`);
* zero absorbing for multiplication, on the left and on the right: a magma
  with zero under `*` (`MagmaWithZero`, which has `IsMulAbsorbing`).

There is no negation. In a ring `a * 0 = 0` is a theorem, proved from
distributivity and cancellation. A semiring has no cancellation to prove it
from, so it is one of the laws.

The semiring that is not commutative is not written: no number system in the
project certifies against it yet.
-/

namespace Aim

universe u

/-- A commutative semiring. -/
class CommSemiring (X : Type u)
    extends AddCommMonoid X, CommMonoid X,
      IsDistrib X, MagmaWithZero X

end Aim
