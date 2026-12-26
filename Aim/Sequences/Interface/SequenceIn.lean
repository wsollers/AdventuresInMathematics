/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Relations.Functions.Interface.Function
import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers

/-!
# A sequence in a set

A sequence in the set `B` is a function from the natural numbers to `B`. It
is the project's `Function`, with the source fixed to the set of all natural
numbers. So it has a graph, a source, a target and a range, and what is
proved about a `Function` holds for it.

| Here | Meaning |
|---|---|
| `SequenceIn N B` | a function from the set of all elements of `N` to `B` |
| `a.term n` | the term of `a` with index `n`, an element of `X` |
| `SequenceIn.ofTerms a h` | the sequence with terms `a n`, where `h` proves each `a n ∈ B` |

`N` is any system of natural numbers, `[NaturalNumbers N]`. The first index
is `0`.

**The two notions of a sequence.** `Sequence N X`, in
`Aim/Analysis/Sequences/Sequences.lean`, is the Lean function type `N → X`.
Its terms are in a whole type. `SequenceIn N B` is a certified function, and
its terms are in a set `B`. For `B = Set.univ`, `Function.ofLean` and
`Function.toLean` go from one to the other.

**Why this file is here.** It needs both functions and the natural numbers,
so it comes after both:

  Relations/Functions ──┐
                        ├── Sequences ── order, analysis, metric spaces
  NaturalNumbers ───────┘

* It is not under `Aim/Relations/Functions/`. `Aim/PeanoSystem` imports the
  functions, so functions would then depend on numbers and numbers on
  functions.
* Nothing used to define the natural numbers, and nothing used to prove the
  recursion theorem (`Aim/PeanoSystem/Theorems/Recursion.lean`), may import
  this file. A sequence is usually defined by recursion, so a proof of
  recursion that used sequences would be circular.

Source: Abbott, *Understanding Analysis*, Definition 2.2.1 (p. 42): "A
sequence is a function whose domain is N."
-/

namespace Aim

universe u w

/-- A sequence in the set `B`, indexed by the system of natural numbers `N`:
a function from the set of all elements of `N` to `B`. -/
abbrev SequenceIn (N : Type w) [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] (B : Set X) :=
    Function (Set.univ : Set N) B

namespace SequenceIn

/-- The term of the sequence `a` with index `n`. -/
def term {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    (a : SequenceIn N B) (n : N) : X :=
    (a.toFun ⟨n, Set.mem_univ⟩).val

/-- The sequence in `B` whose term with index `n` is `a n`, where `h` proves
that every `a n` is in `B`. -/
def ofTerms {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}
    (a : N → X) (h : ∀ n : N, a n ∈ B) : SequenceIn N B :=
    Function.ofMapsTo a (fun n _ => h n)

end SequenceIn

end Aim
