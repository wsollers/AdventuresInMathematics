/-!
# Ordered Pair Interface

An ordered pair puts two terms together and keeps their order. One law says
all that is asked of it: two ordered pairs are equal exactly when their first
terms are equal and their second terms are equal. Any way of forming pairs
that obeys this law will do.

The contract is that law. `P` is the type the pairs belong to, `X` is the
type of the first term and `Y` is the type of the second term.

Three constructions certify against it, each in its own folder under
`Aim/SetTheory/Constructions/`:

- `LeanPair`: Lean's ordered pair `(a, b)` of the type `X × Y`. Its two
  terms may have different types. This is the ordered pair the project uses.
- `KuratowskiPair`: the collection `{{a}, {a, b}}`. It shows that an ordered
  pair can be built from sets alone. Both terms have one type.
- `ZFCSet.orderedPair` encodes two ZFC objects by the same formula inside
  ZFC. Its certificate supplies injectivity for the product space.

Other subjects write `(a, b)` directly. No theorem outside the set-theory
folder carries an `[OrderedPairInterface X Y P]` assumption.

The contract does not say that every element of `P` is a pair. Lean's pair
has that property; the Kuratowski pair does not, since most collections are
not pairs.

Sources: Feferman, *The Number Systems*, (2:3-5), p. 37; Enderton, *Elements
of Set Theory*, chapter 3, pp. 35–36, and Theorem 3A; Jech, *Set Theory*,
3rd edition, (1.1), p. 7.
-/

namespace Aim

universe u v w

/-- The law required of a way of forming ordered pairs. `pair a b` is the
ordered pair with first term `a` and second term `b`. -/
class OrderedPairInterface (X : Type u) (Y : Type v) (P : Type w) where
  pair : X → Y → P
  pair_eq_pair_iff : ∀ {a c : X} {b d : Y}, pair a b = pair c d ↔ a = c ∧ b = d

end Aim
