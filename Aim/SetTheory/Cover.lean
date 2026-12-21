import Aim.SetTheory.Collection

/-!
# Covers

A collection `C` covers a set `S` when every element of `S` belongs to some
member of `C`. It is stated without elements, by inclusion in the union of
the collection:

  C.Covers S  :⟺  S ⊆ ⋃₀ C

The members of `C` are not required to lie inside `S`, so a collection of
open intervals can cover a closed one.

The words built on it need no definition of their own:

| Phrase | Statement |
|---|---|
| `D` is a subcover of `C` for `S` | `D ⊆ C ∧ D.Covers S` |
| `C` is an open cover of `S` | every member of `C` is open, and `C.Covers S` |
| the family `F` covers `S` | `(Family.range F).Covers S` |

The lemmas are in `Aim/SetTheory/Theorems/Cover.lean`.

The word is also used in order theory, where `b` covers `a` when `a < b`
with nothing between. That is a relation between two elements and is not
this definition.
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X] [SetModel (Set X)]

namespace Collection

/-- `C` covers `S`: every element of `S` belongs to some member of `C`.

  C.Covers S  :⟺  S ⊆ ⋃₀ C -/
def Covers (C : Collection X) (S : Set X) : Prop :=
  S ⊆ ⋃₀ C

end Collection

end Aim
