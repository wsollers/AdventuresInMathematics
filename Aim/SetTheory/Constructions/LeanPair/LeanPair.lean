/-!
# Lean's ordered pair

The construction is Lean's own ordered pair: `(a, b)` of the type `X × Y`,
with first term `p.1` and second term `p.2`. This is the ordered pair the
rest of the project uses, in the product of two sets and in relations.

There is nothing to define. The file has one theorem, the law of the ordered
pair, stated for `(a, b)`. The certificate that Lean's pair satisfies the
ordered pair contract is in `Satisfies/OrderedPairInterface.lean`.

The two terms may have different types. A triple `(a, b, c)` is
`(a, (b, c))`: Lean nests to the right.

Source: Feferman, *The Number Systems*, (2:3-5), p. 37.
-/

namespace Aim

universe u v

/-- Two ordered pairs are equal exactly when their first terms are equal and
their second terms are equal. Feferman (2:3-5). -/
theorem orderedPair_eq_iff {X : Type u} {Y : Type v} {a c : X} {b d : Y} :
    (a, b) = (c, d) ↔ a = c ∧ b = d := by
  sorry

end Aim
