import Aim.SetTheory.Set

/-!
# Finite and infinite sets

A set is *finite* when it can be built from the empty set by adding one
element at a time. A set is *infinite* when it is not finite.

So there are two rules, and nothing is finite except by them:

* `∅` is finite;
* if `S` is finite, then `insert a S` is finite, for any `a`.

The element `a` may already belong to `S`; then `insert a S` is `S` again
and nothing new is said.

This definition uses sets only. It does not mention a function or a natural
number, so order theory and topology can say "finite" without importing a
number system. The definition a textbook gives, "`S` is in one-to-one
correspondence with `{1, …, n}` for some `n`", says the same of the same
sets. Here it will be a theorem, stated when counting is written
(`architecture/cardinality.md`, layer 2).

## How to use it

* To show that a set is finite, build it: `Finite.empty` is the first rule
  and `Finite.insert a hS` is the second, also written `hS.insert a`.
* To prove something about every finite set, use induction: with
  `hS : S.Finite`, the tactic `induction hS` gives one goal for `∅` and one
  for `insert a S`. The same method as a theorem is `Finite.induction_on`
  in `Theorems/Finite.lean`.

The two rules are `protected`: write `Finite.empty` and `Finite.insert`,
never the bare `empty` and `insert`. The bare `insert a S` always means the
set.

The names `Set.Finite` and `Set.Infinite` are Mathlib's. Mathlib's
definition of `Set.Finite` is a different one: the elements of the set,
taken as a type, are a finite type. That the two definitions hold of the
same sets is not proved yet; it belongs in `validation/mathlib`.

Throughout, `X` is a type, `S` is a set of elements of `X` and `a` is an
element of `X`.

The design is `architecture/cardinality.md`, layer 0 (backlog item
CARD-001).
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X]

namespace Set

/-- `S` is finite: it can be built from the empty set by adding one element
at a time. -/
inductive Finite : Set X → Prop
  /-- The empty set is finite. -/
  | protected empty : Finite ∅
  /-- A finite set with one element added is finite. -/
  | protected insert (a : X) {S : Set X} (h : Finite S) : Finite (insert a S)

/-- `S` is infinite: it is not finite. -/
def Infinite (S : Set X) : Prop :=
  ¬ S.Finite

end Set

end Aim
