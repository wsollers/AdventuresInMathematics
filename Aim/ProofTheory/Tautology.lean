/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.ProofTheory.Formula

/-!
# Assignments, truth values and tautologies

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.1 "Prologue", "Syntactical Versus Semantical Approach to Logic", pp. 5–6.

The book's truth values are `1` and `0`. Here they are Lean's `true` and
`false`, the two values of `Bool`.

An assignment gives a truth value to every propositional variable. It
extends to every formula by the truth tables of p. 6:

| `a` | `b` | `a ⋎ b` | `a ⋏ b` | `a ⟶ b` |
| --- | --- | --- | --- | --- |
| `true` | `true` | `true` | `true` | `true` |
| `true` | `false` | `true` | `false` | `false` |
| `false` | `true` | `true` | `false` | `true` |
| `false` | `false` | `false` | `false` | `true` |

The constant `0` has the truth value `false`. A formula is a tautology when
its truth value is `true` under every assignment.
-/

namespace Aim

/-- An assignment: a truth value for each propositional variable, by its
number. -/
abbrev Assignment : Type :=
  Nat → Bool

namespace Formula

/-- The truth value of a formula under the assignment `g`, by the truth
tables. The book writes `g(φ)`. -/
def truthValue (g : Assignment) : Formula → Bool
  | var n => g n
  | falsum => false
  | or α β => truthValue g α || truthValue g β
  | and α β => truthValue g α && truthValue g β
  | imp α β => !truthValue g α || truthValue g β

/-- A formula is a tautology when it has the truth value `true` under every
assignment. The book also says such a formula is valid. -/
def IsTautology (φ : Formula) : Prop :=
  ∀ g : Assignment, φ.truthValue g = true

end Formula

end Aim
