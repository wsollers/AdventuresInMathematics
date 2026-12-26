/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Relations.Functions.Interface.Function
import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers

/-!
# Sequences

A sequence in the set `B` is a function from the natural numbers to `B`:
`0 ↦ apple`, `1 ↦ banana`, and so on. `Sequence N B` is the project's
`Function`, with the source fixed to the set of all natural numbers. This
is the one definition of a sequence; analysis and metric spaces use it.

`N` is any system of natural numbers, `[NaturalNumbers N]`, and not Lean's
`Nat` (decided on 10 December 2026). The first index is `0`. For terms
anywhere in a type `X`, the set is all of `X`:
`Sequence N (Set.univ : Set X)`.

`Sequence N B` is an `abbrev`, so every operation on a `Function` is an
operation on a sequence, and nothing is defined a second time:

| Written | Meaning | From |
|---|---|---|
| `a n` | the term of `a` with index `n` | `Function.toLean` |
| `a.toSubtype ⟨n, Set.mem_univ⟩` | the same term, with the proof that it is in `B` | `Function.toSubtype` |
| `a.graph` | the pairs `(n, a n)` | `Function.graph` |
| `a.range` | the set of terms | `Function.range` |
| `a.image S` | the terms whose index is in `S` | `Function.image` |
| `a.fiber x` | the indices `n` with `a n = x` | `Function.fiber` |
| `a.Injective` | no term is repeated | `Function.Injective` |
| `a.restrict S h` | the terms with index in `S`, as a function on `S` | `Function.restrict` |
| `g.comp a` | the sequence with terms `g (a n)` | `Function.comp` |
| `a.comp s` | the sequence with terms `a (s n)` | `Function.comp` |
| `Sequence.ofLean r` | the sequence with terms `r n`, in a whole type | `Function.ofLean` |
| `Sequence.ofMapsTo r h` | the same, in `B`, where `h` proves that each `r n` is in `B` | `Function.ofMapsTo` |

**Why this folder is here.** A sequence needs functions and the natural
numbers, so it comes after both:

  Relations/Functions ──┐
                        ├── Sequences ── order, analysis, metric spaces
  NaturalNumbers ───────┘

It is not under `Aim/Relations/Functions/`: `Aim/PeanoSystem` imports the
functions, so functions would then depend on numbers and numbers on
functions.

**Sequences and recursion.** This definition uses no recursion. The
recursion theorem (`Aim/PeanoSystem/Theorems/Recursion.lean`) is about
functions, and its proof may not import this file. The two meet in
`RecursiveSequences.lean`, which imports both:

  1. functions and the Peano axioms;
  2. the recursion theorem, proved from 1;
  3. a sequence, defined from 1;
  4. a sequence given by its first term and a step, from 2 and 3.

**Tail behaviour.** A Cauchy sequence is a sequence with a further
condition. `Sequence.IsCauchy`, for an ordered field, is in
`Aim/Analysis/Sequences/`. `MetricSpace.IsCauchy`, for a metric space, is
in `Aim/MetricSpaces/Sequence/`.

Source: Abbott, *Understanding Analysis*, Definition 2.2.1 (p. 42): "A
sequence is a function whose domain is N."
-/

namespace Aim

universe u w

/-- A sequence in the set `B`, indexed by the system of natural numbers `N`:
a function from the set of all elements of `N` to `B`. The term with index
`n` of the sequence `a` is `a n`. -/
abbrev Sequence (N : Type w) [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] (B : Set X) :=
    Function (Set.univ : Set N) B

namespace Sequence

-- Constructors only. Field notation unfolds the abbreviation to find the
-- operations of `Function`.
export Function (ofLean ofMapsTo ofSubtype)

end Sequence

end Aim
