/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Formulas of propositional logic

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.1 "Prologue", "Basic Notions and Notations", pp. 3–4.

A formula is built from the propositional variables and the logical constant
`0`, which expresses a contradiction, by disjunction, conjunction and
implication. The book takes a fixed countable set of propositional
variables; here the variables are numbered, and `Formula.var n` is the
variable with number `n`.

Lean keeps `∨`, `∧`, `→` and `¬` for its own propositions, so the
connectives of the formulas are written with other symbols.

| The book | Here | Typed as |
| --- | --- | --- |
| `0` | `0` | `0` |
| `α ∨ β` | `α ⋎ β` | `\curlyvee` |
| `α ∧ β` | `α ⋏ β` | `\curlywedge` |
| `α → β` | `α ⟶ β` | `\hom` |
| `¬α` | `∼α` | `\sim` |

In §1.1 the book reads `¬α` as an abbreviation of `α → 0` (p. 4), and so
does this file: `∼α` is not a constructor. The sequent system LK of §1.2
has rules for `¬`; how negation is treated there is not decided here.

As in the book, `∼` binds more tightly than the other connectives. Among
the others `⋏` binds most tightly, then `⋎`, then `⟶`, and each groups to
the right. The book fixes only the place of `¬`.
-/

namespace Aim

/-- A formula of propositional logic. -/
inductive Formula : Type where
  /-- The propositional variable with number `n`. -/
  | var : Nat → Formula
  /-- The logical constant `0`, which expresses a contradiction. -/
  | falsum : Formula
  /-- The disjunction `α ⋎ β`. -/
  | or : Formula → Formula → Formula
  /-- The conjunction `α ⋏ β`. -/
  | and : Formula → Formula → Formula
  /-- The implication `α ⟶ β`. -/
  | imp : Formula → Formula → Formula

namespace Formula

/-- The numeral `0`, where a formula is expected, is the constant `falsum`. -/
instance : OfNat Formula 0 :=
  ⟨Formula.falsum⟩

@[inherit_doc] infixr:25 " ⟶ " => Formula.imp
@[inherit_doc] infixr:30 " ⋎ " => Formula.or
@[inherit_doc] infixr:35 " ⋏ " => Formula.and

/-- The negation `∼α`, an abbreviation of `α ⟶ 0`. -/
abbrev not (α : Formula) : Formula :=
  α ⟶ 0

@[inherit_doc] prefix:max "∼" => Formula.not

end Formula

end Aim
