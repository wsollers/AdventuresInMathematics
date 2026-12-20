/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The Metacategory

Mac Lane's way into category theory: the metagraph, the metacategory and
its two axioms, from *Categories for the Working Mathematician*, 2nd
edition, chapter I, §1, pp. 7–8.

An arrow records its source and target. A metagraph lists objects and arrows.
Identity and composition are functions on those arrows, and the axioms of a
metacategory are stated about them as theorems.

Mac Lane names two axioms, Associativity (1) and the Unit law (2). Three
more conditions stand in his description of Identity and Composition on
p. 7 without a label; §2, p. 10, display (3), states two of them outright
for a category. All five are stated in this file:

| Axiom | Source | Here |
|---|---|---|
| `dom (id a) = a = cod (id a)` | p. 7, unlabelled | `identity_source`, `identity_target` |
| `g ∘ f` is given for `dom g = cod f` | p. 7, unlabelled | `Composable` |
| `dom (g ∘ f) = dom f`, `cod (g ∘ f) = cod g` | p. 7, unlabelled | `composition_source`, `composition_target` |
| Associativity | p. 7, (1) | `composition_assoc` |
| Unit law | p. 8, (2) | `composition_identity`, `identity_composition` |

Everything here is in the namespace `Aim.MetaCategory`, apart from the
category theory proper, which begins with §2 of the book and gets a
namespace of its own. The names `Object` and `Arrow` of this file are
`Aim.MetaCategory.Object` and `Aim.MetaCategory.Arrow`.

In this file `Composition f g` is the book's `g ∘ f`: the arrow that comes
first is the first argument.
-/

namespace Aim.MetaCategory

universe u

abbrev Object := Type u
abbrev Source := Object
abbrev Target := Object

structure Arrow : Type (u + 1) where
  source : Source
  target : Target

abbrev Objects := List Object
abbrev Arrows := List Arrow

class Metagraph : Type (u + 1) where
  objects : Objects
  arrows : Arrows

/-- Return `a` with domain `O`, keeping its codomain. -/
def Metagraph.Domain (O : Object) (a : Arrow) : Arrow :=
  { a with source := O }

/-- Return `a` with codomain `O`, keeping its domain. -/
def Metagraph.Codomain (O : Object) (a : Arrow) : Arrow :=
  { a with target := O }

/-- The identity arrow from `O` to itself. -/
def Identity (O : Object) : Arrow :=
  { source := O, target := O }

/-- The identity arrows in the order of the given objects. -/
def Identities (objects : Objects) : Arrows :=
  objects.map Identity

/-- Return the arrow from the source of `f` to the target of `g`.
This operation does not check that `f.target = g.source`. -/
def Composition (f g : Arrow) : Arrow :=
  { source := f.source, target := g.target }

/-- The source of an identity arrow, Mac Lane p. 7: `id a : a → a`, so
`dom (id a) = a`. Not labelled as an axiom in §1; it is the first equation
of §2, p. 10, display (3). -/
theorem identity_source (a : Object) :
    (Identity a).source = a := by
  trivial

/-- The target of an identity arrow, Mac Lane p. 7: `id a : a → a`, so
`cod (id a) = a`. Not labelled as an axiom in §1; it is the first equation
of §2, p. 10, display (3). -/
theorem identity_target (a : Object) :
    (Identity a).target = a := by
  trivial

/-- The pairs that the book composes, Mac Lane p. 7: `g ∘ f` is given for
the pairs with `dom g = cod f`. Here `f` comes first, so the condition is
that the target of `f` is the source of `g`. `Composition` itself accepts
every pair and does not ask for this. -/
def Composable (f g : Arrow) : Prop :=
  f.target = g.source

/-- The source of a composite, Mac Lane p. 7: `g ∘ f : dom f → cod g`, so
`dom (g ∘ f) = dom f`. Not labelled as an axiom in §1; it is in §2, p. 10,
display (3). -/
theorem composition_source (f g : Arrow) :
    (Composition f g).source = f.source := by
  trivial

/-- The target of a composite, Mac Lane p. 7: `g ∘ f : dom f → cod g`, so
`cod (g ∘ f) = cod g`. Not labelled as an axiom in §1; it is in §2, p. 10,
display (3). -/
theorem composition_target (f g : Arrow) :
    (Composition f g).target = g.target := by
  trivial

/-- Associativity, Mac Lane (1), p. 7: `k ∘ (g ∘ f) = (k ∘ g) ∘ f`. -/
theorem composition_assoc (f g k : Arrow) :
    Composition (Composition f g) k =
      Composition f (Composition g k) := by
  rw [Composition]
  rw [Composition]
  rw [Composition]
  rw [Composition]

/-- Unit law, Mac Lane (2), p. 8, first equation: `1_b ∘ f = f` for
`f : a → b`. -/
theorem composition_identity (f : Arrow) :
    Composition f (Identity f.target) = f := by
  rw [Composition, Identity]

/-- Unit law, Mac Lane (2), p. 8, second equation: `g ∘ 1_b = g` for
`g : b → c`. -/
theorem identity_composition (g : Arrow) :
    Composition (Identity g.source) g = g := by
  rw [Composition, Identity]

end Aim.MetaCategory
