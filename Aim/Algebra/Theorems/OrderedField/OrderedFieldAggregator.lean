import Aim.Algebra.Theorems.OrderedField.Addition.AdditionAggregator
import Aim.Algebra.Theorems.OrderedField.Subtraction.SubtractionAggregator
import Aim.Algebra.Theorems.OrderedField.Multiplication.MultiplicationAggregator
import Aim.Algebra.Theorems.OrderedField.Division.DivisionAggregator
import Aim.Algebra.Theorems.OrderedField.Order.OrderAggregator
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValueAggregator
import Aim.Algebra.Theorems.OrderedField.Satisfies.SatisfiesAggregator

/-!
# Ordered-field theorems

Addition, signs and sums, negation, subtraction, multiplication, signs of
products and squares, inverses, division, halves and the ε-principle.

## Elementary algebra moves

Type `help?` in a proof for a checked next step. Select the suggestion in
Lean’s infoview to replace `help?` with the move. Until then the proof
state stays the same. Use `help? at h` to focus on a particular hypothesis.
For example, with `h : a < c - b` and goal `a + b < c`, it suggests
`add_both_sides b at h` and previews `h : a + b < c`.

Use `at h` to work on a hypothesis. Expression rewrites and cancellation
act on the goal when the location is omitted.

| Move | Example | Effect |
| --- | --- | --- |
| Distribute | `expand_products at h` | Expand products over sums and differences. |
| Factor | `factor_common at h` | Turn `p*x + q*x` into `(p+q)*x`, or extract a shared left factor. |
| Collect or rearrange | `rewrite_expr (2*x + x) as (3*x) at h` | Prove the replacement by elementary algebra and rewrite that expression. |
| Add or subtract | `subtract_both_sides b at h` | Remove an added term on both sides. The companion move is `add_both_sides`. |
| Multiply or divide | `divide_both_sides c at h` | Divide both sides and cancel. The companion move is `multiply_both_sides`. |
| Cancel | `cancel_add at h`, `cancel_mul at h` | Remove a common summand or factor. |
| Clear fractions | `cross_multiply at h` | Clear denominators using nonzero or sign hypotheses. |
| Evaluate absolute value | `aim_abs at h` | Apply a known sign, simplify negations, or use a basic absolute-value bound. |

Division of equations and disequalities requires a nonzero denominator.
Division of inequalities requires a strict sign. A negative divisor reverses
the comparison, including when written with `>` or `≥`.

For example, from `h : x * m + b ≤ y` and `hm : m < 0`,
`subtract_both_sides b at h` gives `x * m ≤ y - b`.
Then `divide_both_sides m at h` gives `(y - b) / m ≤ x`.

Use `aim_algebra` to finish an elementary identity and `aim_order` to
finish a comparison chain of any length.
-/
