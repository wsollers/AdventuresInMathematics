import Aim.Algebra.Theorems.OrderedField.Addition.AdditionAggregator
import Aim.Algebra.Theorems.OrderedField.Subtraction.SubtractionAggregator
import Aim.Algebra.Theorems.OrderedField.Multiplication.MultiplicationAggregator
import Aim.Algebra.Theorems.OrderedField.Division.DivisionAggregator
import Aim.Algebra.Theorems.OrderedField.Order.OrderAggregator
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValueAggregator

/-!
# Ordered-field theorems

Addition, signs and sums, negation, subtraction, multiplication, signs of
products and squares, inverses, division, halves and the ε-principle.

Import this module to use `aim_algebra` for elementary identities and
`aim_order` for short comparison chains. For an explicit algebra step use
`add_both_sides c at h`, `multiply_both_sides c at h`, `cancel_add`,
`cancel_mul`, or `cross_multiply`. The last three also work at a hypothesis.
The order rules apply to ascending and descending comparisons. When clearing
a denominator, supply a proof of its sign for an inequality or a proof
that it is nonzero for an equation or disequality.

Use `aim_abs` to simplify an absolute value with a known sign or to apply
the basic absolute-value bounds, including the triangle inequality.
-/
