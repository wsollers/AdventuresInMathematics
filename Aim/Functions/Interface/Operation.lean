/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Functions.Interface.Function

/-!
# Operations as functions

A binary operation on `X` is a function, so it has a graph. Read on pairs,
the operation is a relation between the pairs of elements of `X` and the
elements of `X`: the pair `(a, b)` is related to `op a b`.

This is the view in which a textbook checks that a rule is an operation:
the rule must give an answer for every pair (total) and only one answer
(single-valued). `Aim/Functions/Theorems/Operation.lean` proves both for
every binary operation.

The laws of an operation relative to a set (closure, and the laws named
with `On`) are in the design and are not written yet.

Throughout, `X` is a type and `op` is a binary operation on `X`.

The design is `architecture/relations-functions-maps.md`, sections
"Operations" and "Operations as functions".
-/

namespace Aim

universe u

namespace BinaryOperation

/-- The operation as a relation from pairs to elements: the pair `(a, b)` is
related to `op a b`. It is the graph of the operation read as a function of
one pair. -/
def toRelation {X : Type u} [SetModel ((X × X) × X)] (op : BinaryOperation X) : Relation (X × X) X :=
  graph (fun p : X × X => op p.1 p.2)

end BinaryOperation

end Aim
