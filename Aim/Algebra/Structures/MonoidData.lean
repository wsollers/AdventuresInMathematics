import Aim.Algebra.Laws.Operation
import Aim.Algebra.Operations.Interface.LawOfComposition

/-!
# The data (X, e, ⋆)

The third entry is a law of composition on X. Bourbaki's mapping of X × X
into X is computed from it, so the tuple itself depends on no model of
sets. The identity and associativity certificates are separate from the
three entries.
-/

namespace Aim

universe u

structure MonoidData where
  carrier : Type u
  distinguishedElement : carrier
  op : LawOfComposition carrier

namespace MonoidData

/-- The first entry fixes the types of both remaining entries. -/
abbrev ofTuple (data : Σ X : Type u, X × BinaryOperation X) : MonoidData :=
  ⟨data.1, data.2.1, data.2.2⟩

variable (M : MonoidData)

/-- The law as a mapping on pairs. -/
def mapping [SetModel M.carrier] [SetModel (M.carrier × M.carrier)]
    [SetModel ((M.carrier × M.carrier) × M.carrier)] :
    Mapping (Set.univ : Set (M.carrier × M.carrier)) (Set.univ : Set M.carrier) :=
  M.op.toMapping

def toTuple : Σ X : Type u, X × BinaryOperation X :=
  ⟨M.carrier, M.distinguishedElement, M.op⟩

def IsMonoid : Prop :=
  M.op.Associative ∧ M.op.IsIdentity M.distinguishedElement

theorem toTuple_ofTuple (data : Σ X : Type u, X × BinaryOperation X) :
    (ofTuple data).toTuple = data := by
  sorry

theorem ofTuple_toTuple : ofTuple M.toTuple = M := by
  sorry

end MonoidData
end Aim
