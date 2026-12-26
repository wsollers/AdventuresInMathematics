import Aim.Algebra.Laws.Operation
import Aim.Algebra.Operations.Interface.LawOfComposition

/-!
# The data (X, e, ⋆)

A set with a distinguished element and a law of composition is a pointed
magma. That is all the tuple says. Whether it is a unital magma or a monoid
is a statement about its law, given beside the tuple as a certificate:

| Certificate | It says | Bourbaki, *Algebra I*, I |
|---|---|---|
| `M.IsUnital` | `e` is an identity of `⋆` | §2, no. 1, Definition 2, p. 12 |
| `M.IsMonoid` | `⋆` is associative and `M` is unital | §2, no. 1, Definition 2, p. 12 |
| `M.IsCommutative` | `⋆` is commutative | §1, no. 5, Definition 8, p. 7 |

So `(N, 0, +)` and `(N, 1, ·)` are two values of one type, and the subtraction
tuple `(N, 0, -)` is a third, which is not a monoid.

The third entry is the law itself. Bourbaki's mapping of X × X into X is
computed from it, so the tuple depends on no model of sets.
-/

namespace Aim

universe u

/-- A pointed magma: a carrier, a distinguished element and a law. -/
structure PointedMagmaData where
    carrier : Type u
    distinguishedElement : carrier
    op : LawOfComposition carrier

namespace PointedMagmaData

/-- The first entry fixes the types of both remaining entries. -/
abbrev ofTuple (data : Σ X : Type u, X × BinaryOperation X) : PointedMagmaData :=
    ⟨data.1, data.2.1, data.2.2⟩

variable (M : PointedMagmaData)

/-- The law as a mapping on pairs. -/
def mapping [SetModel M.carrier] [SetModel (M.carrier × M.carrier)]
    [SetModel ((M.carrier × M.carrier) × M.carrier)] :
    Mapping (Set.univ : Set (M.carrier × M.carrier)) (Set.univ : Set M.carrier) :=
    M.op.toMapping

def toTuple : Σ X : Type u, X × BinaryOperation X :=
    ⟨M.carrier, M.distinguishedElement, M.op⟩

-- ## Certificates

/-- The distinguished element is an identity of the law. -/
def IsUnital : Prop :=
    M.op.IsIdentity M.distinguishedElement

/-- The law is associative and the distinguished element is its identity. -/
def IsMonoid : Prop :=
    M.op.Associative ∧ M.IsUnital

/-- The law is commutative. -/
def IsCommutative : Prop :=
    M.op.Commutative

-- ## The tuple

theorem toTuple_ofTuple (data : Σ X : Type u, X × BinaryOperation X) :
    (ofTuple data).toTuple = data := by
    sorry

theorem ofTuple_toTuple : ofTuple M.toTuple = M := by
    sorry

end PointedMagmaData
end Aim
