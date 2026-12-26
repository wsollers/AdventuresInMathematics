import Aim.Relations.Relation.Interface.Relation
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# The full algebra of binary relations on X

The carrier is `Relation X X`, the set-model representation of all subsets
of X × X. The Boolean complement is relative to that entire product.
The tuples display the mathematical data. Their laws are separate exercises.

Givant, *Introduction to Relation Algebras*, §§1.2–1.3 and Definition 2.1.
Our composition follows the right argument first, so Givant's R | S is
`S.comp R`. No operation is installed globally on sets.
-/

namespace Aim
namespace Relation

universe u

variable (X : Type u) [SetModel (X × X)]

/-- Choose the empty relation as a distinguished element. -/
def pointedSetData :=
    (Relation X X, (∅ : Relation X X))

/-- The internal operation takes two relations on X to their composite. -/
def magmaData :=
    (Relation X X, (Graph.comp : BinaryOperation (Relation X X)))

/-- The identity for composition is the full diagonal. -/
def monoidData [SetModel X] :=
    (Relation X X, id (Set.univ : Set X), (Graph.comp : BinaryOperation (Relation X X)))

/-- Empty and universal relations, union, intersection and complement. -/
def booleanAlgebraData :=
    (Relation X X, (∅ : Relation X X), (Set.univ : Relation X X),
        (Set.union : BinaryOperation (Relation X X)),
        (Set.inter : BinaryOperation (Relation X X)),
        (Set.compl : Relation X X → Relation X X))

/-- The Boolean operations together with the diagonal, composition and inverse. -/
def relationAlgebraData [SetModel X] :=
    (Relation X X, (∅ : Relation X X), (Set.univ : Relation X X), id (Set.univ : Set X),
        (Set.union : BinaryOperation (Relation X X)),
        (Set.inter : BinaryOperation (Relation X X)),
        (Set.compl : Relation X X → Relation X X),
        (Graph.comp : BinaryOperation (Relation X X)),
        (Graph.inverse : Relation X X → Relation X X))

end Relation
end Aim
