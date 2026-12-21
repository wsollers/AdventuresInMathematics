/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Functions.Interface.Operation
import Aim.Functions.Theorems.Graph

/-!
# The operation certificate

Every binary operation, read as a relation from pairs to elements, is total
and single-valued. Every proof in this file is written.

* `BinaryOperation.toRelation_total`: each pair has an answer.
* `BinaryOperation.toRelation_singleValued`: each pair has one answer.

These two statements are what a textbook checks before it calls a rule an
operation. For an operation given as a Lean function they hold with nothing
to check, because a function gives one value for each argument; the proofs
cite `graph_total` and `graph_singleValued`. "Closed" is the type of the
function: the answer is an element of `X`.

The check has content again where an operation is defined on
representatives, as for the integers, the rationals and the reals. There
the work is done before the Lean function exists: showing that the answer
does not depend on the representative chosen.

For the addition of a type, the certificate is
`(addition X).toRelation_total` and `(addition X).toRelation_singleValued`.

Throughout, `X` is a type and `op` is a binary operation on `X`.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- Every binary operation is total: each pair has an answer. -/
theorem toRelation_total {X : Type u} [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.toRelation.Total := by
  exact graph_total (fun p : X × X => op p.1 p.2)

/-- Every binary operation is single-valued: each pair has one answer. -/
theorem toRelation_singleValued {X : Type u} [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.toRelation.SingleValued := by
  exact graph_singleValued (fun p : X × X => op p.1 p.2)

end BinaryOperation

end Aim
