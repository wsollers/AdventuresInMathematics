import Aim.Sequences.SequencesAggregator
import Aim.Analysis.Sequences.CauchySequences
import Aim.MetricSpaces.Sequence.CauchySequence
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.Satisfies.NaturalNumbers

/-!
# A sequence is a function

Run `lake env lean validation/lean/Sequences.lean`.
-/

open Aim
open scoped Aim

universe u v w

section Functions

variable {N : Type w} [NaturalNumbers N] [SetModel N] [SetModel (N × N)]
    {X : Type u} [SetModel X] [SetModel (N × X)] {B : Set X}

-- A sequence is a `Function`, with nothing to convert.
example (a : Sequence N B) : Function (Set.univ : Set N) B := a
example (a : Sequence N B) : Set X := a.range
example (a : Sequence N B) (S : Set N) : Set X := a.image S
example (a : Sequence N B) (x : X) : Set N := a.fiber x
example (a : Sequence N B) : Prop := a.Injective

-- A term is `a n`, and it is in `B`.
example (r : N → X) (n : N) : Sequence.ofLean r n = r n := rfl
example (r : N → X) (h : MapsTo r (Set.univ : Set N) B) (n : N) :
    Sequence.ofMapsTo r h n = r n := rfl
example (a : Sequence N B) (n : N) : a n ∈ B :=
    (a.toSubtype ⟨n, Set.mem_univ⟩).property

-- Composition on either side: a function of the terms, and a choice of indices.
example {Y : Type v} [SetModel Y] [SetModel (X × Y)] [SetModel (N × Y)] {C : Set Y}
    (g : Function B C) (a : Sequence N B) : Sequence N C := g.comp a
example (a : Sequence N B) (s : Sequence N (Set.univ : Set N)) (n : N) :
    (a.comp s : Sequence N B) n = a (s n) := rfl

end Functions

section Cauchy

variable {N : Type w} [NaturalNumbers N] [SetModel N]
    {R : Type v} [OrderedField R] [SetModel R] [SetModel (N × R)]

-- Each Cauchy condition is about the same type of sequence.
example {B : Set R} (a : Sequence N B) : Prop := a.IsCauchy
example {X : Type u} [SetModel X] [SetModel (Set X)] [SetModel (N × X)]
    [MetricSpace X R] {B : Set X} (a : Sequence N B) : Prop :=
    MetricSpace.IsCauchy (R := R) a

end Cauchy

-- The terms can be computed.
private def fruit : Sequence LeanNat (Set.univ : Set String) :=
    Sequence.ofLean fun n => match (show Nat from n) with
        | 0 => "apple"
        | 1 => "banana"
        | _ => "cherry"
#guard fruit (1 : Nat) == "banana"
