import Aim.Relations.Relation.Interface.Properties
import Aim.SetTheory.Powerset

/-!
# Relations as elements

A collection of relations from X to Y is a `Set (Relation X Y)`.
A relation on these relations consists of ordered pairs (R, S).
Both constructions use the selected set models.
-/

namespace Aim
namespace Relation

universe u v

section Collections

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The collection of all relations between elements of A and elements of B. -/
def between [SetModel X] [SetModel Y] [SetModel (Relation X Y)]
    (A : Set X) (B : Set Y) : Set (Relation X Y) :=
    𝒫 (A ×ˢ B)

end Collections

section Comparisons

variable (X : Type u) (Y : Type v) [SetModel (X × Y)]
    [SetModel (Relation X Y × Relation X Y)]

/-- Inclusion, viewed as a graph on the relations themselves. -/
def inclusion : Relation (Relation X Y) (Relation X Y) :=
    ofPredicate (fun R S => R ⊆ S)

/-- Two relations have exactly the same inputs. -/
def sameDomain [SetModel X] : Relation (Relation X Y) (Relation X Y) :=
    ofPredicate (fun R S => R.domain = S.domain)

/-- Two relations have exactly the same outputs. -/
def sameRange [SetModel Y] : Relation (Relation X Y) (Relation X Y) :=
    ofPredicate (fun R S => R.range = S.range)

end Comparisons

/-- Ignore the orientation of pairs before comparing the two relations. -/
def sameSymmetricClosure (X : Type u) [SetModel (X × X)]
    [SetModel (Relation X X × Relation X X)] :
    Relation (Relation X X) (Relation X X) :=
    ofPredicate (fun R S => R.symmetricClosure = S.symmetricClosure)

end Relation
end Aim
