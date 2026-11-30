import Init.Data.List.Basic

/-!
# Metalanguage lists

Finite ordered sequences with repetitions, using Lean's host list directly.
A string of symbols is a list of symbols; so is a finite list of formulas.
These are tools for syntax, not a construction of mathematical sequences.
-/

namespace Aim

universe u

/-- A finite sequence in the metalanguage; all host list operations remain available. -/
abbrev MetaList (X : Type u) : Type u :=
  List X

end Aim
