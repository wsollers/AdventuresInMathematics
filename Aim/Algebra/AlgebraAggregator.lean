/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.Field
import Aim.Algebra.Structures.PositiveCone
import Aim.Algebra.Numerals
import Aim.Algebra.Theorems.Operation
import Aim.Algebra.Theorems.Field
import Aim.Algebra.Theorems.OrderedField
import Aim.Algebra.Theorems.AbsoluteValue
import Aim.Algebra.Theorems.CompleteOrderedField
import Aim.Algebra.Theorems.PositiveCone
import Aim.Algebra.Archimedean
import Aim.Algebra.FiniteVectorSpaces.FiniteVectorSpacesAggregator

/-!
# Algebra

The algebraic structures that the number systems certify against and that
analysis is stated over. The layout was settled with the user on
30 November 2026.

| Folder | Holds | Today |
|---|---|---|
| `Laws/` | one class per axiom | `Operation.lean`: associativity, commutativity, identity, inverse, distributivity. `Ordered.lean`: the order compatible with `+` and `*` |
| `Structures/` | the bundles of laws | `Field.lean`: `Field`, `OrderedField`, `CompleteOrderedField`. `PositiveCone.lean`: the positive cone, a second basis for "ordered" |
| `Theorems/` | the lemmas derived from the laws | `Operation`, `Field`, `OrderedField`, `AbsoluteValue`, `CompleteOrderedField`, `PositiveCone` |

A structure is a noun (`Field`) and its adjectives (ordered, complete). An
adjective is one or more law classes, so it applies to every structure that
has the operations it mentions. A structure file is added when the first
number system certifies against it.

A lemma assumes only the laws it uses. `Theorems/Operation.lean` holds the
lemmas that need no whole structure, so they hold for the natural numbers
and the integers as well as for a field.

"Ordered" has two bases. `OrderedField`, stated with `≤`, is the contract the
rest of the project uses. The positive cone starts from a set of positive
elements instead; `Theorems/PositiveCone.lean` states that the two agree.

Outside the three folders:

* `Numerals.lean`: what a literal such as `2` means.
* `Archimedean.lean`: the cast `natCast` from the natural numbers, and the
  Archimedean property. It is the one file that imports a number system.
* `FiniteVectorSpaces/`: the linear-algebra scaffold, with no declarations.

Order completeness is a property of an order and is defined in
`Aim/OrderTheory/Completeness.lean`. `CompleteOrderedField` uses it.

`OrderedField_Lemmas.md` is the statement worklist. The flashcard deck under
`flashcards/content/ordered-fields` cites these files and their declarations
by name.
-/
