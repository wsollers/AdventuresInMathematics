/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.Sequences.Sequences

/-!
# Finite sequences

Olmsted, §313, Definition I: "A finite sequence is a function whose domain
of definition is the finite set of natural numbers `{1, 2, ⋯, m}`, for some
natural number `m` … An infinite sequence is a function whose domain of
definition is the set of all natural numbers … The values `a_n` of a
sequence are also called the terms of the sequence."

The infinite sequence is `Sequence N X` of `Sequences.lean`: a function
from `N` to `X`. This file adds the finite one.

| Here | Meaning |
|---|---|
| `FiniteSequence N m X` | a function to `X` from the indices `k` of `N` with `k < m` |
| `Sequence.firstTerms a m` | the first `m` terms of the sequence `a`, as a finite sequence |

**The first index is `0`.** Olmsted's numbers start at `1`, and his finite
sequence with `m` terms has the indices `1, 2, ⋯, m`. Here the numbers start
at `0`, so the finite sequence with `m` terms has the indices
`0, 1, ⋯, m - 1`: those `k` with `k < m`. A finite sequence with `0` terms
has no index and no term.

**The index of a finite sequence.** An index is an element `k` of `N`
together with a proof that `k < m`. Lean writes the type of such pairs
`{k : N // k < m}`. For an index `i`, the number is `i.val` and the proof
is `i.property`. The pair made from `k` and a proof `h : k < m` is
`⟨k, h⟩`. So the term with index `k` of the finite sequence `b` is
`b ⟨k, h⟩`.

`FiniteSequence N m X` is an `abbrev` for the function type, as `Sequence`
is. No theorem is stated here. The sum of the first `n` terms of a
sequence is in `PartialSums.lean`, and it is stated for a sequence and a
number of terms, not for a finite sequence: Olmsted's two sum theorems
(§314) are stated that way, for "the first `n` terms".

Source: Olmsted, *The Real Number System*, §313, Definition I (p. 38).

Throughout, `N` is a system of natural numbers, `m` is an element of `N`
and `X` is a type.
-/

namespace Aim

universe u w

/-- A finite sequence in `X` with `m` terms: a function to `X` from the
indices `k` of `N` with `k < m`. -/
abbrev FiniteSequence (N : Type w) [NaturalNumbers N] (m : N) (X : Type u) :
    Type (max w u) :=
  {k : N // k < m} → X

namespace Sequence

/-- The first `m` terms of the sequence `a`, as a finite sequence: the
terms `a 0`, `a 1`, …, with index less than `m`. -/
def firstTerms {N : Type w} [NaturalNumbers N] {X : Type u}
    (a : Sequence N X) (m : N) : FiniteSequence N m X :=
  fun i => a i.val

end Sequence

end Aim
