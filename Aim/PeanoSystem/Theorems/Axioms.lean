import Aim.SetTheory.Theorems.Membership
import Aim.PeanoSystem.Interface.PeanoSystem

/-!
# Landau's axioms on a Peano system

Landau, *Foundations of Analysis*, Chapter I, §1, pp. 1–2, states five
axioms for the natural numbers. None of them depends on what the first
number is called, so each is read here on any Peano system, with the first
number written `base`. A zero-based system writes `base` as `0`, and a
one-based system writes it as `1`.

| Landau | His statement | Here |
|---|---|---|
| Axiom 1 | `1` is a natural number | `PeanoSystem.base` |
| Axiom 2 | each `x` has exactly one successor `x'` | `succ` is a function from `N` to `N` |
| Axiom 3 | `x' ≠ 1` | `PeanoSystem.base_not_succ` |
| Axiom 4 | if `x' = y'` then `x = y` | `PeanoSystem.succ_injective` |
| Axiom 5 | a set that contains `1` and the successor of each of its elements contains every natural number | `PeanoSystem.induction` for a property; `mem_of_base_mem_of_succ_mem` below for a set |

The interface states induction for a property `P`. Landau states it for a
set, and every induction in his chapter has that form: form the set of all
`x` for which the claim holds, show that it contains the first number and
is closed under the successor, and conclude by Axiom 5.

Statements are exercises for the learner.

Throughout, `N` is a Peano system, `S` is a set of elements of `N`, and `n`
is an element of `N`.
-/

namespace Aim
namespace PeanoSystem

universe u

/-- **Axiom 5, in Landau's form.** A set that contains the base and
contains the successor of each of its elements contains every element. -/
theorem mem_of_base_mem_of_succ_mem {N : Type u} [SetModel N] [PeanoSystem N] (S : Set N)
    (hbase : (base : N) ∈ S) (hsucc : ∀ n : N, n ∈ S → succ n ∈ S) :
    ∀ n : N, n ∈ S := by
  intro n
  apply PeanoSystem.induction (fun n => n ∈ S)
  · exact hbase
  · exact hsucc

end PeanoSystem
end Aim
