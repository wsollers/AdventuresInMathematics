/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Sequences.Sequences

/-!
# Finite sequences

Olmsted, §313, Definition I: "A finite sequence is a function whose domain
of definition is the finite set of natural numbers `{1, 2, ⋯, m}`, for some
natural number `m` … An infinite sequence is a function whose domain of
definition is the set of all natural numbers … The values `a_n` of a
sequence are also called the terms of the sequence."

The infinite sequence is `Sequence N B` of `Sequences.lean`: a function
from all of `N` to `B`. This file adds the finite one, a function from part
of `N` to `B`.

| Here | Meaning |
|---|---|
| `FiniteSequence N m B` | a function to `B` from the set of indices `k` of `N` with `k < m` |
| `Sequence.firstTerms a m` | the first `m` terms of the sequence `a`, as a finite sequence: `a` restricted to those indices |

**The first index is `0`.** Olmsted's numbers start at `1`, and his finite
sequence with `m` terms has the indices `1, 2, ⋯, m`. Here the numbers start
at `0`, so the finite sequence with `m` terms has the indices
`0, 1, ⋯, m - 1`: those `k` with `k < m`. A finite sequence with `0` terms
has no index and no term.

**The index of a finite sequence.** An index is an element `k` of `N`
together with a proof that `k` is in the source `{k : N | k < m}`. For
`h : k < m` that proof is `Set.mem_setOf_iff.mpr h`. So the term with index
`k` of the finite sequence `b` is
`(b.toSubtype ⟨k, Set.mem_setOf_iff.mpr h⟩).val`.

`FiniteSequence N m B` is an `abbrev` for a `Function`, as `Sequence N B`
is. No theorem is stated here. The sum of the first `n` terms of a
sequence is in `PartialSums.lean`, and it is stated for a sequence and a
number of terms, not for a finite sequence: Olmsted's two sum theorems
(§314) are stated that way, for "the first `n` terms".

Source: Olmsted, *The Real Number System*, §313, Definition I (p. 38).

Throughout, `N` is a system of natural numbers, `m` is an element of `N`
and `B` is a set of elements of a type `X`.
-/

namespace Aim

universe u w

/-- A finite sequence in `B` with `m` terms: a function to `B` from the set
of indices `k` of `N` with `k < m`. -/
abbrev FiniteSequence (N : Type w) [NaturalNumbers N] [SetModel N] (m : N)
    {X : Type u} [SetModel X] [SetModel (N × X)] (B : Set X) :=
    Function {k : N | k < m} B

namespace Sequence

/-- The first `m` terms of the sequence `a`, as a finite sequence: the
terms `a 0`, `a 1`, …, with index less than `m`. It is `a` restricted to
those indices. -/
def firstTerms {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    (a : Sequence N B) (m : N) : FiniteSequence N m B :=
    a.restrict {k : N | k < m} (fun _ _ => Set.mem_univ)

end Sequence

end Aim
