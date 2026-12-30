/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.OperationsAggregator
import Aim.Algebra.Elements.ElementsAggregator
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.BareSet
import Aim.Algebra.Structures.PointedSet
import Aim.Algebra.Structures.Magma
import Aim.Algebra.Structures.Monoid
import Aim.Algebra.Structures.PointedMagmaData
import Aim.Algebra.Structures.Group
import Aim.Algebra.Structures.Semiring
import Aim.Algebra.Structures.Ring
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Structures.Field
import Aim.Algebra.Structures.PositiveCone
import Aim.Algebra.Structures.OrderedFieldPresentations
import Aim.Algebra.Structures.VectorSpace
import Aim.Algebra.Numerals
import Aim.Algebra.Divisibility
import Aim.Algebra.SecondDegreeEquation
import Aim.Algebra.Arithmetic.ArithmeticAggregator
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic
import Aim.Algebra.Theorems.BinaryOperation
import Aim.Algebra.Theorems.Group
import Aim.Algebra.Theorems.Divisibility
import Aim.Algebra.Theorems.Identities.IdentitiesAggregator
import Aim.Algebra.Theorems.Ordered
import Aim.Algebra.Theorems.OrderedRing
import Aim.Algebra.Arithmetic.Division.Field
import Aim.Algebra.Theorems.OrderedField.OrderedFieldAggregator
import Aim.Algebra.Theorems.CompleteOrderedField
import Aim.Algebra.Theorems.PositiveCone
import Aim.Algebra.Theorems.OrderedFieldLT
import Aim.Algebra.Theorems.OrderedFieldLE
import Aim.Algebra.Sums.Finite
import Aim.Algebra.Archimedean
import Aim.Algebra.FiniteVectorSpaces.FiniteVectorSpacesAggregator
import Aim.Algebra.CoordinateSpace.CoordinateSpaceAggregator
import Aim.Algebra.UniversalAlgebra.UniversalAlgebraAggregator

/-!
# Algebra

The algebraic structures that the number systems certify against and that
analysis is stated over. The layout was settled with the user on
30 November 2026.

| Folder | Holds | Today |
|---|---|---|
| `Operations/` | operations before any structure, after Bourbaki, *Algebra I*, chapter I | `BinaryOperation` and the laws of one operation (`Properties`); laws of composition, opposite, induced and quotient laws, translations, laws of action. Its aggregator has the page references |
| `Elements/` | the properties an element can have under one operation | identity, absorbing, idempotent, cancellable and invertible elements |
| `Laws/` | one class per law of `+` or `*`, and one per side where a law has two | `Operation.lean`: distributivity of one operation over another; the classes for associativity, commutativity, identity, absorbing element, inverse, distributivity, cancellation. `Ordered.lean`: the order compatible with `+` and `*` |
| `Structures/` | the bundles of laws | `Magma.lean`: commutative magma, associative magma and unital magma, written with `+` and with `*`, under Bourbaki's names with Mathlib's as `abbrev`s. `Monoid.lean`: monoid and commutative monoid, built from them. `Group.lean`: group and abelian group, written with `+` and with `*`, the commutative group with zero, subtraction and division. `Semiring.lean`: `CommSemiring`. `Ring.lean`: `CommRing`. `Ordered.lean`: `IsOrderedAddMonoid`, `IsOrderedCancelAddMonoid`, `IsStrictOrderedRing`, the classes that say an order agrees with `+` and `*`. `Field.lean`: `Field`, a commutative ring that is a commutative group with zero; `OrderedField`, a field with a linear order that is a strictly ordered ring; `CompleteOrderedField`. `PositiveCone.lean`: the positive cone, a second basis for "ordered". `OrderedFieldPresentations.lean`: an ordered field given by `<`, by `≤` and by its positive elements, one class for each |
| `Arithmetic/` | one folder for each operation: the operation for any type that has the symbol, its classes as laws of that operation, and the lemmas derived from them | `Addition/`: `addition X`, its properties, identity and rearrangement, cancellation, order, signs, and arithmetic tactic rules. `Subtraction/`: `-x` and `a - b`. `Multiplication/`: `multiplication X`, its properties, zero, negation, order and signs. `Division/`: `x⁻¹` and `a / b`. `AbsoluteValue/`: `abs` and its lemmas |
| `Theorems/` | what is not the arithmetic of one operation | `BinaryOperation` (distributivity: the theorem proved once for two operations, and the classes as general laws of `multiplication` over `addition`), `Group` (an abelian group has cancellation), `Ordered` (the laws of ordered structures that follow from the others), `OrderedRing` (a strictly ordered ring from the textbook's law of positive products), `OrderedField/` (`Order/`, the aggregator and the proof worklist), `CompleteOrderedField`, `PositiveCone` (the cone and its order, and the certificate that a field with a cone is an ordered field), `OrderedFieldLT` and `OrderedFieldLE` (the certificates for a field given by `<` and by `≤`), `Divisibility`, `Identities/` |

An ordered structure is written as Mathlib writes it, with three classes:
the structure, the order `LinearOrder`, and the class that says they
agree, as in `[AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]`.
The names of the structures, of these classes and of the laws are
Mathlib's. The design is `architecture/algebra-laws-rungs-certificates.md`.

A structure is a noun (`Field`) and its adjectives (ordered, complete). An
adjective is one or more law classes, so it applies to every structure that
has the operations it mentions. A structure file is added when the first
number system certifies against it. `Monoid.lean` and `Semiring.lean` hold
the nouns the natural numbers will certify against. Since 27 December 2026
`Field` is built from them. `Group.lean` was added
on 8 December 2026 at the user's instruction, before any number system
certifies against it: the design for vector spaces asks for an abelian
group under `+`.

A law with a left and a right form is two classes. Where one side follows
from other laws, `Theorems/` proves it and gives the instance, so a lemma
may assume either side.

The elementary laws of addition in `Arithmetic/Addition/` apply to each number
system through its own algebra certificates. `Arithmetic/Subtraction/`,
`Arithmetic/Multiplication/` and `Arithmetic/Division/` supply the
identities for negation, subtraction, multiplication and division.

"Ordered" has two bases. `OrderedField`, stated with `≤`, is the contract the
rest of the project uses. The positive cone starts from a set of positive
elements instead; `Theorems/PositiveCone.lean` states that the two agree.

Outside these folders:

* `Numerals.lean`: what a literal such as `2` means.
* `Divisibility.lean`: `a ∣ b`, the words divisor, factor and multiple,
  and `Even` and `Odd`. The laws of `∣` are in
  `Theorems/Divisibility.lean`, each stated for the lowest structure that
  has the laws it uses.
* `SecondDegreeEquation.lean`: `secondDegree`, the left side of the
  general second-degree equation `a x² + b x y + c y² + d x + e y + f = 0`
  in two variables. The conic sections of
  `Aim/Geometry/AnalyticGeometry/ConicSections/` are its sets of solutions.
  It writes the squares with the borrowed power of `Aim/Borrowed/Power.lean`.
* `Archimedean.lean`: the cast `natCast` from the natural numbers, and the
  Archimedean property. It is the one file that imports a number system.
* `Sums/Finite.lean`: `finSum`, the sum of the values of a function on
  `Fin n`.
* `Theorems/Identities/`: algebraic identities, starting with Gray’s
  product of two sums of two squares over a commutative ring.
* `FiniteVectorSpaces/`: the linear-algebra scaffold, with no declarations.
* `CoordinateSpace/`: `Vector F n`, the vectors with `n` entries in `F`, and
  what is made from the entries: the vectors with one, two and three
  entries, the standard basis vectors, the dot product and the cross
  product. It holds what works over any field; lengths and angles are in
  `Aim/Analysis/Euclidean`.
* `UniversalAlgebra/`: added on 18 December 2026 at the user's word. It
  holds one subfolder, `CongruenceRelations/`, whose one file is a
  placeholder with no declarations.

Vector spaces (added 10 December 2026): the class is
`Structures/VectorSpace.lean`. The operations on vectors and their laws are
`CoordinateSpace/VectorOperations.lean`, and the first vector space is
`VectorSpaces.R2` in `CoordinateSpace/R2.lean`. `VectorSpaces.R3`, in
`CoordinateSpace/R3.lean`, and the examples file
`CoordinateSpace/Examples.lean` were added the same day.

Order completeness is a property of an order and is defined in
`Aim/OrderTheory/Bounds/Completeness.lean`. `CompleteOrderedField` uses it.

`OrderedField_Lemmas.md` is the statement worklist. The flashcard deck under
`flashcards/content/ordered-fields` cites these files and their declarations
by name.
-/
