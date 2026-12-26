/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Sequences.Sequences
import Aim.PeanoSystem.Theorems.Recursion

/-!
# The sum and the product of the first `n` terms

For a sequence `a`, `a.partialSum n` is the sum of its first `n` terms and
`a.partialProd n` is their product:

  a.partialSum n  = a 0 + a 1 + ⋯ + a (n - 1)
  a.partialProd n = a 0 * a 1 * ⋯ * a (n - 1)

Olmsted writes `S_n = a_1 + a_2 + ⋯ + a_n` for the sum of the first `n`
terms (§314). His first index is `1`; here it is `0`, so the first `n`
terms are those with index less than `n`.

Each is defined by two equations, and these are what a proof cites:

| Here | Statement | Mathlib |
|---|---|---|
| `partialSum_zero` | `a.partialSum 0 = 0` | `Finset.sum_range_zero` |
| `partialSum_succ` | `a.partialSum (succ n) = a.partialSum n + a n` | `Finset.sum_range_succ` |
| `partialProd_zero` | `a.partialProd 0 = 1` | `Finset.prod_range_zero` |
| `partialProd_succ` | `a.partialProd (succ n) = a.partialProd n * a n` | `Finset.prod_range_succ` |

So the sum of no terms is `0` and the product of no terms is `1`. Mathlib
has no `partialSum`: it writes `∑ i ∈ Finset.range n, a i`, the sum over
the finite set of the numbers less than `n`. This project has no sums over
a finite set yet, so the names here are its own.

The four equations are proved, because they are the definition. Do not
unfold `partialSum` or `partialProd`; they are built with `recurse` on
pairs (the index reached, the sum so far), and nothing outside this file
should see that.

**What this is not.** An infinite series, `a 0 + a 1 + ⋯` with no last
term, needs a limit and is not here (Olmsted, §1205). Every sum in this
file has finitely many terms.

**Not the same as `finSum`.** `Aim/Algebra/Sums/Finite.lean` has `finSum`,
the sum of a function on Lean's `Fin n`, used for the entries of a vector.
Its number of terms is an element of Lean's `Nat`. Here the number of terms
is an element of the system `N`.

Source: Olmsted, *The Real Number System*, §314 (pp. 39–40).

Throughout, `N` is a system of natural numbers, `n` is an element of `N`,
`X` is a type with the operations named in each statement, and `a` is a
sequence in a set `B` of elements of `X`.
-/

namespace Aim

universe u w

namespace Sequence

-- ## The construction
--
-- `accumulate e op a n` is the pair of `n` and
-- `op (⋯ (op (op e (a 0)) (a 1)) ⋯) (a (n - 1))`. The first entry of the
-- pair is the index reached; it is carried along because the step of
-- `recurse` sees only the value so far, and the step needs the index to
-- take the next term.

/-- The pair of `n` and the terms `a 0`, …, `a (n - 1)` combined with `op`,
starting from `e`. -/
private noncomputable def accumulate {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X} (e : X) (op : X → X → X) (a : Sequence N B) : N → N × X :=
  recurse ((0 : N), e) (fun p => (succ p.1, op p.2 (a p.1)))

private theorem accumulate_zero {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    (e : X) (op : X → X → X) (a : Sequence N B) :
    accumulate e op a (0 : N) = ((0 : N), e) := by
  exact recurse_base _ _

private theorem accumulate_succ {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    (e : X) (op : X → X → X) (a : Sequence N B) (n : N) :
    accumulate e op a (succ n) =
      (succ (accumulate e op a n).1,
        op (accumulate e op a n).2 (a (accumulate e op a n).1)) := by
  exact recurse_succ _ _ n

/-- The first entry of the pair is the index. -/
private theorem accumulate_fst {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    (e : X) (op : X → X → X) (a : Sequence N B) (n : N) :
    (accumulate e op a n).1 = n := by
  refine NaturalNumbers.zero_induction
    (fun n => (accumulate e op a n).1 = n) ?_ ?_ n
  · show (accumulate e op a (0 : N)).1 = 0
    rw [accumulate_zero]
  · intro k hk
    show (accumulate e op a (succ k)).1 = succ k
    rw [accumulate_succ, hk]

-- ## The sum of the first `n` terms

/-- `a.partialSum n` is the sum of the first `n` terms of `a`:
`a 0 + a 1 + ⋯ + a (n - 1)`. -/
noncomputable def partialSum {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    [Zero X] [Add X] (a : Sequence N B) (n : N) : X :=
  (accumulate 0 (fun x y => x + y) a n).2

/-- The sum of no terms is `0`. -/
theorem partialSum_zero {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    [Zero X] [Add X] (a : Sequence N B) :
    a.partialSum 0 = 0 := by
  show (accumulate 0 (fun x y => x + y) a (0 : N)).2 = 0
  rw [accumulate_zero]

/-- The sum of the first `succ n` terms is the sum of the first `n` terms
plus the term with index `n`. -/
theorem partialSum_succ {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    [Zero X] [Add X] (a : Sequence N B) (n : N) :
    a.partialSum (succ n) = a.partialSum n + a n := by
  show (accumulate 0 (fun x y => x + y) a (succ n)).2
    = (accumulate 0 (fun x y => x + y) a n).2 + a n
  rw [accumulate_succ, accumulate_fst]

-- ## The product of the first `n` terms

/-- `a.partialProd n` is the product of the first `n` terms of `a`:
`a 0 * a 1 * ⋯ * a (n - 1)`. -/
noncomputable def partialProd {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    [One X] [Mul X] (a : Sequence N B) (n : N) : X :=
  (accumulate 1 (fun x y => x * y) a n).2

/-- The product of no terms is `1`. -/
theorem partialProd_zero {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    [One X] [Mul X] (a : Sequence N B) :
    a.partialProd 0 = 1 := by
  show (accumulate 1 (fun x y => x * y) a (0 : N)).2 = 1
  rw [accumulate_zero]

/-- The product of the first `succ n` terms is the product of the first
`n` terms times the term with index `n`. -/
theorem partialProd_succ {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    [One X] [Mul X] (a : Sequence N B) (n : N) :
    a.partialProd (succ n) = a.partialProd n * a n := by
  show (accumulate 1 (fun x y => x * y) a (succ n)).2
    = (accumulate 1 (fun x y => x * y) a n).2 * a n
  rw [accumulate_succ, accumulate_fst]

end Sequence

end Aim
