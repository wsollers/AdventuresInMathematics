import Aim.SetTheory.Interface.Set
import Aim.SetTheory.Theorems.Membership

/-!
# Metalanguage sets

`MetaSet X` is the set that the logic layers use. A theory is a `MetaSet` of
formulas, and a class of structures is a `MetaSet` of structures.

Today `MetaSet X` is the project's typed set `Set X` under a second name, so
set-builder notation, `∈`, `⊆`, `∪`, `Set.ext` and the membership lemmas all
apply to it as stated.

## Why it has its own name

Logic is used to describe sets, so logic should not be built from the set
theory it will later describe. The typed set is safe to borrow for now: it is
a predicate on a type, and the set files imported here import nothing outside
`Aim/SetTheory`.

The logic layers write `MetaSet`, never `Set`. When borrowing stops being
safe, `MetaSet` becomes its own predicate type in this file, with the
operations and lemmas that logic uses by then, and no logic statement changes.

**Trigger for the change:** a file imported here comes to need the logic
layers, a number system, relations, functions, cardinality or ordinals.
-/

namespace Aim

universe u

/-- A set in the metalanguage. Today this is the typed set `Set X`. -/
abbrev MetaSet (X : Type u) : Type u :=
  Set X

end Aim
