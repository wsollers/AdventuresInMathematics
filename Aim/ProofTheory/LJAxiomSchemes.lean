/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The sequent system LJ: initial sequents and rules

Placeholder. This file has no declarations and no imports yet. What goes
here is to be written in by the user.

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.4 "Sequent System LJ for Intuitionistic Logic", p. 20.

LJ is Gentzen's sequent system for intuitionistic propositional logic. A
sequent of LJ is `α₁, …, αₘ ⇒ β` with `m ≥ 0`, where `β` is one formula or
is empty: the succedent holds at most one formula. LJ is obtained from LK by
that restriction.

* Initial sequents: every sequent of the form `α ⇒ α`.
* Rules for the logical connectives: `(∨ ⇒)`, `(⇒ ∨1)`, `(⇒ ∨2)`,
  `(∧1 ⇒)`, `(∧2 ⇒)`, `(⇒ ∧)`, `(→ ⇒)`, `(⇒ →)`, `(¬ ⇒)`, `(⇒ ¬)`.

These rules are displayed on p. 20. The rules that follow them in the book
are not listed here.

The Hilbert-style system for the same logic is HJ: HK without the law of
double negation (p. 20).
-/

namespace Aim

end Aim
