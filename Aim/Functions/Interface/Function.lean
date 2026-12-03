import Aim.Relations.Interface.Relation

/-!
# Functions

A function from `X` to `Y` is Lean's `f : X → Y`. Nothing is wrapped: `f x`
is the value of `f` at `x`.

This file gives a function its set-theoretic views. The first is its
*graph*, the set of pairs `(x, f x)`. The graph is a relation, so everything
known about relations and about sets applies to it. In a textbook that
builds functions from sets, the graph *is* the function.

The range, the image of a set, the preimage of a set and the fiber of a
point are in the design and are not written yet.

Throughout, `X` and `Y` are types, `f` is a function from `X` to `Y`, `x` is
an element of `X` and `y` is an element of `Y`.

Sources: Feferman, *The Number Systems*, §2.3, p. 47; Enderton, *Elements
of Set Theory*, chapter 3, p. 42. The design is
`architecture/relations-functions-maps.md`.
-/

namespace Aim

universe u v

/-- The graph of `f`: the set of pairs `(x, y)` with `y = f x`. -/
def graph {X : Type u} {Y : Type v} (f : X → Y) : Relation X Y :=
  {p | p.2 = f p.1}

end Aim
