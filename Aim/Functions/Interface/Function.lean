import Aim.Relations.Interface.Relation

/-!
# Functions

A function from `X` to `Y` is Lean's `f : X → Y`. Nothing is wrapped: `f x`
is the value of `f` at `x`.

This file gives a function its set-theoretic views. The first is its
*graph*, the set of pairs `(x, f x)`. The graph is a relation, so everything
known about relations and about sets applies to it. In a textbook that
builds functions from sets, the graph *is* the function.

The other views are the *range* of `f`, the *image* of a set under `f` and
the *preimage* of a set under `f`. Each is the relation's definition
applied to the graph: `range f` is `(graph f).range`. The form a textbook
writes, `y ∈ range f ↔ ∃ x, f x = y`, is a theorem in
`Aim/Functions/Theorems/Image.lean`, and proofs cite that theorem. The
project then holds one concept of range, of image and of preimage, shared
by relations and functions.

The codomain of `f` is `Y`, the declared target. It is never called the
range. The fiber of a point is in the design and is not written yet.

Throughout, `X` and `Y` are types, `f` is a function from `X` to `Y`, `A` is
a set of elements of `X`, `B` is a set of elements of `Y`, `x` is an element
of `X` and `y` is an element of `Y`.

Sources: Feferman, *The Number Systems*, §2.3, p. 47; Enderton, *Elements
of Set Theory*, chapter 3, p. 42. The design is
`architecture/relations-functions-maps.md`.
-/

namespace Aim

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The graph of `f`: the set of pairs `(x, y)` with `y = f x`. -/
def graph (f : X → Y) : Relation X Y :=
  {p | p.2 = f p.1}

/-- The range of `f`: the set of all values `f x`. It is the range of the
graph of `f`.

A sequence is a function, so `range a` is the set of terms of the sequence
`a`. -/
def range [SetModel Y] (f : X → Y) : Set Y :=
  (graph f).range

/-- The image of `A` under `f`: the set of all values `f x` with `x ∈ A`.
It is the image of `A` under the graph of `f`. -/
def image [SetModel X] [SetModel Y] (f : X → Y) (A : Set X) : Set Y :=
  (graph f).image A

/-- The preimage of `B` under `f`: the set of all `x` with `f x ∈ B`. It is
the preimage of `B` under the graph of `f`. -/
def preimage [SetModel X] [SetModel Y] (f : X → Y) (B : Set Y) : Set X :=
  (graph f).preimage B

end Aim
