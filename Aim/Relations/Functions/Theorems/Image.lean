import Aim.SetTheory.Theorems.Membership
import Aim.Relations.Relation.Theorems.Relation
import Aim.Relations.Functions.Theorems.Graph

/-!
# Range, image and preimage of a function

Statements are exercises for the learner, ordered by dependency.

`range f`, `image f A` and `preimage f B` are defined through the graph of
`f`. The three membership lemmas below restate them in terms of `f x`, the
form a textbook writes. Every later proof about a range, an image or a
preimage of a function cites these lemmas and does not unfold the
definitions.

A proof of each goes the same way: unfold the function's definition to
reach the graph, use the graph's membership lemma
(`Graph.mem_range_iff`, `Graph.mem_image_iff`,
`Graph.mem_preimage_iff`), then `mem_graph_iff`.

Throughout, `X` and `Y` are types, `f` is a function from `X` to `Y`, `A` is
a set of elements of `X`, `B` is a set of elements of `Y`, `x` is an element
of `X` and `y` is an element of `Y`.

Sources: Enderton, *Elements of Set Theory*, chapter 3, p. 44; Suppes,
*Axiomatic Set Theory*, Definition 9, p. 65. The design is
`architecture/relations-functions-maps.md`.
-/

namespace Aim

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- An element `y` belongs to the range of `f` exactly when `y` is a value
of `f`. -/
theorem mem_range_iff [SetModel Y] {f : X → Y} {y : Y} :
    y ∈ range f ↔ ∃ x : X, f x = y := by
    constructor
    . -- (⇒) an element of the range is a value of f
        intro hy
        sorry
    . -- (⇐) a value of f is in the range
        intro hex

        sorry


/-- An element `y` belongs to the image of `A` under `f` exactly when `y`
is the value of `f` at some element of `A`. -/
theorem mem_image_iff [SetModel X] [SetModel Y] {f : X → Y} {A : Set X} {y : Y} :
    y ∈ image f A ↔ ∃ x : X, x ∈ A ∧ f x = y := by
    sorry

/-- An element `x` belongs to the preimage of `B` under `f` exactly when
`f x ∈ B`.

For a relation the preimage says "some output lies in `B`". A function has
one output, so the "some" disappears. -/
theorem mem_preimage_iff [SetModel X] [SetModel Y] {f : X → Y} {B : Set Y} {x : X} :
    x ∈ preimage f B ↔ f x ∈ B := by
    sorry

/-- The range of `f` is the image of the whole of `X`. -/
theorem range_eq_image_univ [SetModel X] [SetModel Y] (f : X → Y) :
    range f = image f Set.univ := by
    sorry

theorem mem_fiber_iff [SetModel X] {f : X → Y} {x : X} {y : Y} :
    x ∈ fiber f y ↔ f x = y := by
    sorry

theorem mapsTo_iff_image_subset [SetModel X] [SetModel Y] {f : X → Y}
    {A : Set X} {B : Set Y} : MapsTo f A B ↔ image f A ⊆ B := by
    sorry

end Aim
