import Aim.SetTheory.Theorems.Membership
import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers

/-!
# Landau's axioms

Landau, *Foundations of Analysis*, Chapter I, §1, pp. 1–2, states five
axioms for the natural numbers. This file records where each one is in the
contract `NaturalNumbers`, and states the fifth in the form Landau uses.
Landau's numbers start at `1`; here the first number is `0`.

| Landau | His statement | Here |
|---|---|---|
| Axiom 1 | `1` is a natural number | the base, written `0` |
| Axiom 2 | each `x` has exactly one successor `x'` | `succ` is a function from `N` to `N` |
| Axiom 3 | `x' ≠ 1` | `NaturalNumbers.zero_not_succ` |
| Axiom 4 | if `x' = y'` then `x = y` | `PeanoSystem.succ_injective` |
| Axiom 5 | a set that contains `1` and the successor of each of its elements contains every natural number | `NaturalNumbers.zero_induction` for a property; `mem_of_zero_mem_of_succ_mem` below for a set |

The contract states induction for a property `P`. Landau states it for a
set, and every induction in his chapter has that form: form the set of all
`x` for which the claim holds, show that it contains the first number and
is closed under the successor, and conclude by Axiom 5.

Statements are exercises for the learner.

Throughout, `N` is a system of natural numbers, `S` is a set of elements of
`N`, and `n` is an element of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

/-- **Axiom 5, in Landau's form.** A set that contains `0` and contains the
successor of each of its elements contains every natural number. -/
theorem mem_of_zero_mem_of_succ_mem {N : Type u} [NaturalNumbers N] (S : Set N)
    (hzero : (0 : N) ∈ S) (hsucc : ∀ n : N, n ∈ S → succ n ∈ S) :
    ∀ n : N, n ∈ S := by
  sorry

end NaturalNumbers
end Aim
