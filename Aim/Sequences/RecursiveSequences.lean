/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Sequences.Sequences
import Aim.PeanoSystem.Theorems.Recursion

/-!
# Sequences defined by recursion

`Sequence.ofRecursion c f` is the sequence with first term `c`, in which
each term after the first is `f` of the one before it:

  c, f c, f (f c), …

It joins two things that do not depend on each other: the definition of a
sequence (`Sequences.lean`), and the recursion theorem, which gives the
function (`recurse`, in `Aim/PeanoSystem/Theorems/Recursion.lean`).

The recursion theorem is still open. So this sequence, and everything stated
about it, rests on that proof. `PartialSums.lean` rests on it too.

The two statements are written and their proofs are open. The tools are
`recurse_base` and `recurse_succ`.
-/

namespace Aim

universe u w

namespace Sequence

/-- The sequence with first term `c` and step `f`. -/
noncomputable def ofRecursion {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] (c : X) (f : X → X) :
    Sequence N (Set.univ : Set X) :=
    Function.ofLean (recurse c f)

/-- The first term is `c`. -/
theorem ofRecursion_zero {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] (c : X) (f : X → X) :
    (ofRecursion c f : Sequence N (Set.univ : Set X)) 0 = c := by
    sorry

/-- Each term after the first is `f` of the one before it. -/
theorem ofRecursion_succ {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] (c : X) (f : X → X) (n : N) :
    (ofRecursion c f : Sequence N (Set.univ : Set X)) (succ n) =
        f ((ofRecursion c f : Sequence N (Set.univ : Set X)) n) := by
    sorry

end Sequence

end Aim
