/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The invertible sequent system LK*: initial sequents and rules

Placeholder. This file has no declarations and no imports yet. What goes
here is to be written in by the user.

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.2, "Invertible System LK*", pp. 14–15.

LK* is a sequent system for classical propositional logic in which every
rule is invertible: the upper sequents are tautologies if and only if the
lower sequent is (Lemma 1.6, p. 15). A sequent of LK* is `Γ ⇒ Δ`, where `Γ`
and `Δ` are multisets of formulas. LK* has no structural rules and no cut
rule.

* Initial sequents: every sequent of the form `p, Γ₀ ⇒ Δ₀, p`, where `p` is
  a propositional variable and `Γ₀`, `Δ₀` are multisets of propositional
  variables, either of which may be empty.
* Rules for the logical connectives: `(∨ ⇒)`, `(⇒ ∨)`, `(∧ ⇒)`, `(⇒ ∧)`,
  `(→ ⇒)`, `(⇒ →)`, `(¬ ⇒)`, `(⇒ ¬)`.

The rules are displayed on p. 15.
-/

namespace Aim

end Aim
