import Aim.SetTheory.Product
import Aim.Relations.Graph.Interface.Graph

namespace Aim

universe u v w

/-- We identify a binary relation with its graph. We say that `x` is related
to `y` by `R` precisely when `(x, y) ∈ R`.

For sets `A : Set X` and `B : Set Y`, a relation `R` is between elements
of `A` and elements of `B` precisely when `R ⊆ A ×ˢ B`. -/
abbrev Relation (X : Type u) (Y : Type v) [SetModel (X × Y)] :=
    Graph X Y

namespace Relation

/-- The identity relation on `A` is the diagonal graph of `A`. -/
abbrev id {X : Type u} [SetModel X] [SetModel (X × X)] (A : Set X) : Relation X X :=
    Graph.diagonal A

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The graph of a binary predicate `P` consists of the pairs `(x, y)`
for which `P x y` holds. -/
def ofPredicate (P : X → Y → Prop) : Relation X Y :=
    Graph.ofPredicate (Function.uncurry P)

/-- Read a relation `R` as a binary predicate on its two coordinates. -/
def toPredicate (R : Relation X Y) : X → Y → Prop :=
    Function.curry (Graph.toPredicate R)

/-- Pull a relation back along a function by applying the function to
both coordinates before testing membership. -/
def pullback {X : Type u} {Y : Type v} [SetModel (X × X)] [SetModel (Y × Y)]
    (R : Relation Y Y) (f : X → Y) : Relation X X :=
    ofPredicate (fun x y => (f x, f y) ∈ R)

end Relation

end Aim
