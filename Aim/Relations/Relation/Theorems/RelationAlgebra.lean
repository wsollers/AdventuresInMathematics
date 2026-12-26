import Aim.Algebra.Laws.Operation
import Aim.Relations.Relation.Interface.RelationAlgebra
import Aim.Relations.Graph.Theorems.Composition
import Aim.SetTheory.Theorems.Algebra

/-!
# Laws of the full algebra of relations

Givant, *Introduction to Relation Algebras*, §1.3 and §2.1, Definition 2.1.
The labels R1–R10 refer to that definition. The operations are concrete
operations on sets of pairs. In the formulas below `S.comp R` follows R first.
-/

namespace Aim
namespace Relation

universe u

variable {X : Type u} [SetModel (X × X)]

/-- R1–R3. Union is commutative and associative, and union and complement
satisfy Huntington's law. Intersection is already a set operation. -/
theorem booleanAlgebraLaws :
    BinaryOperation.Commutative (Set.union : BinaryOperation (Relation X X)) ∧
    BinaryOperation.Associative (Set.union : BinaryOperation (Relation X X)) ∧
    (∀ R S : Relation X X, (Rᶜ ∪ S)ᶜ ∪ (Rᶜ ∪ Sᶜ)ᶜ = R) := by
    sorry

/-- R4–R5. Composition is associative with a two-sided identity. -/
theorem composition_monoid [SetModel X] :
    BinaryOperation.Associative (Graph.comp : BinaryOperation (Relation X X)) ∧
    BinaryOperation.IsIdentity Graph.comp (id (Set.univ : Set X)) := by
    sorry

/-- R6–R7. Taking the inverse twice changes nothing, and it reverses multiplication.
In particular, it is an involutive anti-automorphism of the composition monoid. -/
theorem inverse_involutive_antiAutomorphism :
    (∀ R : Relation X X, R.inverse.inverse = R) ∧
    (∀ R S : Relation X X, (S.comp R).inverse = R.inverse.comp S.inverse) := by
    sorry

/-- R8 and its dual. Composition distributes over union on both sides. -/
theorem comp_distributiveOver_union :
    BinaryOperation.DistributiveOver (Graph.comp : BinaryOperation (Relation X X))
        Set.union := by
    sorry

-- R9 is Graph.inverse_union.

/-- R10 in inclusion form. From y, go back along R to x. If z is unreachable
from x along R followed by S, then (y, z) cannot belong to S. -/
theorem tarski_law (R S : Relation X X) :
    Graph.comp (S.comp R)ᶜ R.inverse ⊆ Sᶜ := by
    sorry

end Relation
end Aim
