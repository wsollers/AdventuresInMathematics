import Aim.Sequences.SequencesAggregator
import Aim.Analysis.Sequences.Sequences
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.Satisfies.NaturalNumbers

/-!
# A sequence in a set is a function

Run `lake env lean validation/lean/Sequences.lean`.
-/

open Aim
open scoped Aim

universe u w

variable {N : Type w} [NaturalNumbers N] [SetModel N]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}

-- A sequence is a `Function`, with nothing to convert.
example (a : SequenceIn N B) : Function (Set.univ : Set N) B := a
example (a : SequenceIn N B) : Set X := a.range

-- The terms of `ofTerms a h` are the values of `a`, and each term is in `B`.
example (a : N → X) (h : ∀ n : N, a n ∈ B) (n : N) :
    (SequenceIn.ofTerms a h).term n = a n := rfl
example (a : SequenceIn N B) (n : N) : a.term n ∈ B :=
    (a.toFun ⟨n, Set.mem_univ⟩).property

-- With the whole type as target, it agrees with `Sequence N X`.
example (a : Sequence N X) : SequenceIn N (Set.univ : Set X) := Function.ofLean a
example (a : SequenceIn N (Set.univ : Set X)) : Sequence N X := a.toLean
example (a : Sequence N X) : (Function.ofLean a).toLean = a := rfl

-- The terms can be computed.
private def Positives : Set LeanNat := {n : LeanNat | (0 : Nat) < n}
private def successors : SequenceIn LeanNat Positives :=
    SequenceIn.ofTerms (fun n => Nat.succ n)
        (fun n => Set.mem_setOf_iff.mpr (Nat.succ_pos n))
#guard (show Nat from successors.term (3 : Nat)) == 4
