/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation
import Aim.Relations.Mappings.Interface.Mapping

/-!
# Laws of composition

Bourbaki, *Algebra I*, I, §1, no. 1, Definition 1, p. 1: a law of
composition on a set `E` is a mapping of `E × E` into `E`.

Here the law is stored as a function of two arguments, so that `op a b` is
the composition of `a` and `b`. Bourbaki's mapping is computed from it:

| `E` | The law | Bourbaki's mapping |
|---|---|---|
| a whole type `X` | `LawOfComposition X` | `op.toMapping`, from `X × X` into `X` |
| a specified set `A` | `LawOfComposition {x // x ∈ A}` | `op.toMappingOn`, from `A ×ˢ A` into `A` |

`LawOfComposition.ofMapping` and `LawOfComposition.ofMappingOn` go back. For
a law given only by its graph, form the mapping first with `Mapping.ofGraph`.

`LawOfComposition` abbreviates `BinaryOperation`. The operations on laws are
declared under `BinaryOperation`, and dot notation finds them from both names.

Bourbaki also speaks of a law not everywhere defined, a mapping of a subset
of `E × E` into `E`. It is not defined here.
-/

namespace Aim

universe u

/-- A law of composition on `X`. Bourbaki's mapping is `op.toMapping`. -/
abbrev LawOfComposition (X : Type u) : Type u := BinaryOperation X

namespace BinaryOperation

-- ## The law as a mapping on pairs

/-- The law as Bourbaki's mapping of `X × X` into `X`: it sends `(a, b)` to
`op a b`. -/
def toMapping {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel ((X × X) × X)]
    (op : BinaryOperation X) : Mapping (Set.univ : Set (X × X)) (Set.univ : Set X) :=
    Mapping.ofLean (Function.uncurry op)

/-- A law on the elements of a set `A` as Bourbaki's mapping of `A ×ˢ A`
into `A`. -/
def toMappingOn {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel ((X × X) × X)]
    {A : Set X} (op : BinaryOperation {x : X // x ∈ A}) : Mapping (A ×ˢ A) A :=
    Mapping.ofSubtype fun p =>
        op ⟨p.val.1, (Set.mem_prod_iff.mp p.property).1⟩
            ⟨p.val.2, (Set.mem_prod_iff.mp p.property).2⟩

/-- The law as a relation from pairs to elements: the pair `(a, b)` is
related to `op a b`. It is the graph of the law read as a function of one
pair. -/
def toRelation {X : Type u} [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    Relation (X × X) X :=
    graph (fun p : X × X => op p.1 p.2)

-- ## The law between subsets

/-- The law between subsets: `op.onSubsets A B` is the set of all `op a b`
with `a ∈ A` and `b ∈ B`. Bourbaki writes `A ⊤ B` (p. 2) and notes that this
is itself a law of composition, on the set of subsets. -/
def onSubsets {X : Type u} [SetModel X] (op : BinaryOperation X) : LawOfComposition (Set X) :=
    fun A B => {x | ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ op a b = x}

end BinaryOperation

namespace LawOfComposition

/-- Read a mapping of `X × X` into `X` as a law of composition. -/
def ofMapping {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel ((X × X) × X)]
    (f : Mapping (Set.univ : Set (X × X)) (Set.univ : Set X)) : LawOfComposition X :=
    fun a b => f.toLean (a, b)

/-- Read a mapping of `A ×ˢ A` into `A` as a law of composition on the
elements of `A`. -/
def ofMappingOn {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel ((X × X) × X)]
    {A : Set X} (f : Mapping (A ×ˢ A) A) : LawOfComposition {x : X // x ∈ A} :=
    fun a b => f.toSubtype ⟨(a.val, b.val), Set.mem_prod_iff.mpr ⟨a.property, b.property⟩⟩

end LawOfComposition

end Aim
