/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.SetTheory.Predicates
import Aim.OrderTheory.Bounds.Bounds
import Aim.NumberSystems.NaturalNumbers.Theorems.Ordering

/-!
# The well-ordering principle

Every non-empty set of natural numbers has a least element.

| Here | Statement | Source |
|---|---|---|
| `exists_isLeast_of_nonempty` | if `S` is non-empty then `IsLeast S a` for some `a` | Landau, Theorem 27; Olmsted, §304, VII |

`IsLeast S a` says that `a` belongs to `S` and `a ≤ x` for every `x` in `S`
(`Aim/OrderTheory/Bounds/Bounds.lean`). `S.Nonempty` says that `S` has an
element (`Aim/SetTheory/Predicates.lean`).

This is the tool behind "take the least such number". Olmsted uses it to
find the least divisor greater than `1` (§401, Theorem II) and the least
`m` with `m * a > b` in the Fundamental Theorem of Euclid (§403,
Theorem II). It is stated here because those proofs cite it.

A proof: suppose `S` has no least element, and show by induction on `n`
that no number `≤ n` belongs to `S`. Then `S` is empty.

Mathlib has no theorem with this statement. It gets the least element of a
set of its own `Nat` from a function, `Nat.find`, or from the general
`WellFounded.has_min`. The name here follows the naming rule.

Source: Landau, *Foundations of Analysis*, Chapter I, §3, Theorem 27;
Olmsted, *The Real Number System*, §304, VII.

The statement is written. Its proof is open.

Throughout, `N` is a system of natural numbers and `S` is a set of elements
of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

/-- **The well-ordering principle.** Every non-empty set of natural numbers
has a least element. -/
theorem exists_isLeast_of_nonempty {N : Type u} [SetModel N] [NaturalNumbers N]
    (S : Set N) (h : S.Nonempty) : ∃ a : N, IsLeast S a := by
  sorry

end NaturalNumbers
end Aim
