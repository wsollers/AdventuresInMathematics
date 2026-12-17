import Aim.PeanoSystem.Interface.PeanoSystem

/-!
# The successor on a Peano system

The first theorems about a Peano system: what the successor does and does
not do, and that every element other than the base has exactly one
predecessor. They are Landau's Theorems 1 to 3 and Feferman's Theorem 3.3.
None of them depends on what the first number is called, so each is stated
on any Peano system, with the first number written `base`.

| Here | Statement | Landau | Feferman | LRA Volume II |
|---|---|---|---|---|
| `succ_ne_base` | `succ n ≠ base` | Axiom 3 | 3.1 (i) | `ax:peano-base-not-successor` |
| `succ_ne_succ` | if `m ≠ n` then `succ m ≠ succ n` | Theorem 1 | | `thm:successor-inequality-reflection` |
| `succ_ne_self` | `succ n ≠ n` | Theorem 2 | Exercise 3.1.1 | `thm:no-object-is-its-own-successor` |
| `eq_base_or_exists_succ` | `n` is the base or a successor | | 3.3 | `thm:every-element-is-one-or-a-successor` |
| `exists_succ_eq_of_ne_base` | if `n ≠ base` then `n` is a successor | | | `cor:non-one-elements-have-a-predecessor` |
| `existsUnique_succ_eq_of_ne_base` | if `n ≠ base` then exactly one `m` has `succ m = n` | Theorem 3 | 3.3 | `cor:predecessor-exists-unique-away-from-one` |
| `ne_base_iff_existsUnique_succ_eq` | `n ≠ base` exactly when exactly one `m` has `succ m = n` | | | `cor:unique-predecessor-characterization-away-from-one` |
| `eq_base_iff_forall_succ_ne` | `n` is the base exactly when it is not a successor | | | `cor:one-is-unique-non-successor` |

An element `m` with `succ m = n` is a predecessor of `n`. No name is
defined for that: each statement writes the equation out. "Exactly one `m`"
is written as an `m` with the property such that every `k` with the
property is `m`.

`succ_ne_base` is the field `base_not_succ` with its two sides exchanged;
it is the form the proofs below use.

Statements are exercises for the learner. `succ_ne_self` and
`eq_base_or_exists_succ` are the first proofs by induction on a Peano
system.

Throughout, `N` is a Peano system, and `k`, `m` and `n` are elements of
`N`.

Sources: Landau, *Foundations of Analysis*, Chapter I, §2, pp. 3–4;
Feferman, *The Number Systems*, Chapter 3, Theorem 3.3, p. 66, and
Exercise 3.1.1, p. 72.
-/

namespace Aim
namespace PeanoSystem

universe u

/-- A successor is not the base. -/
theorem succ_ne_base {N : Type u} [PeanoSystem N] (n : N) :
    succ n ≠ (base : N) := by
  exact Ne.symm (PeanoSystem.base_not_succ n)

/-- **Landau, Theorem 1.** Different elements have different successors. -/
theorem succ_ne_succ {N : Type u} [PeanoSystem N] {m n : N} (h : m ≠ n) :
    succ m ≠ succ n := by
  intro hsuccs
  have hans := PeanoSystem.succ_injective hsuccs
  contradiction

/-- **Landau, Theorem 2.** No element is its own successor. -/
theorem succ_ne_self {N : Type u} [PeanoSystem N] (n : N) :
    succ n ≠ n := by
  apply PeanoSystem.induction (fun k : N => succ k ≠ k)
  · -- base case: succ base ≠ base
    show succ (PeanoSystem.base : N) ≠ PeanoSystem.base
    have hans := PeanoSystem.base_not_succ n
  · -- step: from succ k ≠ k to succ (succ k) ≠ succ k
    intro k ih
    show succ (succ k) ≠ succ k
    sorry

/-- **Feferman, Theorem 3.3.** Every element is the base or a successor. -/
theorem eq_base_or_exists_succ {N : Type u} [PeanoSystem N] (n : N) :
    n = base ∨ ∃ m : N, succ m = n := by
  sorry

/-- An element other than the base is a successor. -/
theorem exists_succ_eq_of_ne_base {N : Type u} [PeanoSystem N] {n : N}
    (h : n ≠ base) :
    ∃ m : N, succ m = n := by
  sorry

/-- **Landau, Theorem 3.** An element other than the base is the successor
of exactly one element. -/
theorem existsUnique_succ_eq_of_ne_base {N : Type u} [PeanoSystem N] {n : N}
    (h : n ≠ base) :
    ∃ m : N, succ m = n ∧ ∀ k : N, succ k = n → k = m := by
  sorry

/-- An element is not the base exactly when it is the successor of exactly
one element. -/
theorem ne_base_iff_existsUnique_succ_eq {N : Type u} [PeanoSystem N] (n : N) :
    n ≠ base ↔ ∃ m : N, succ m = n ∧ ∀ k : N, succ k = n → k = m := by
  sorry

/-- The base is the one element that is not a successor. -/
theorem eq_base_iff_forall_succ_ne {N : Type u} [PeanoSystem N] (n : N) :
    n = base ↔ ∀ m : N, succ m ≠ n := by
  sorry

end PeanoSystem
end Aim
