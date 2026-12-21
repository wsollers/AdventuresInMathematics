/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The sequent system LK: initial sequents and rules

Placeholder. This file has no declarations and no imports yet. What goes
here is to be written in by the user.

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.2 "Sequent Systems LK for Classical Logic", pp. 7–8.

LK is a sequent system for classical propositional logic. A sequent of LK is
`α₁, …, αₘ ⇒ β₁, …, βₙ` with `m, n ≥ 0`: two finite sequences of formulas,
the antecedents and the succedents.

A sequent system has no axiom schemes. It has initial sequents, which the
book says correspond to the axiom schemes of a Hilbert-style system (p. 7),
and rules.

* Initial sequents: every sequent of the form `α ⇒ α`.
* Rules for the logical connectives: `(∨ ⇒)`, `(⇒ ∨1)`, `(⇒ ∨2)`,
  `(∧1 ⇒)`, `(∧2 ⇒)`, `(⇒ ∧)`, `(→ ⇒)`, `(⇒ →)`, `(¬ ⇒)`, `(⇒ ¬)`.
* The cut rule `(cut)`.
* Structural rules: exchange `(e ⇒)`, `(⇒ e)`; contraction `(c ⇒)`,
  `(⇒ c)`; weakening `(w ⇒)`, `(⇒ w)`.

The rules are displayed on p. 8.
-/

namespace Aim

end Aim
