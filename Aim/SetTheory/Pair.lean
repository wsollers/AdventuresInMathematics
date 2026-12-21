import Aim.SetTheory.Set

/-!
# Pairs

The pair of `a` and `b` is the set `{a, b}`. It has no order:
`{a, b} = {b, a}`. When `a = b` it has one element.

It is an abbreviation, not a new type. A pair is a set, so the set
operations and the membership lemmas for `{a}` and `insert` apply to it as
stated.

An ordered pair is a different thing. Its contract is in
`OrderedPairInterface.lean`. The project's ordered pair is Lean's
`(a, b)`; the Kuratowski pair `{{a}, {a, b}}`, built from the pair defined
here, is a second construction under `Constructions/KuratowskiPair/`.

Sources: Feferman, *The Number Systems*, §2.3, p. 37; Jech, *Set Theory*,
3rd edition, chapter 1, pp. 6–7.
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X]

namespace Set

/-- The pair of `a` and `b`: the set `{a, b}`. It has no order. -/
abbrev pair (a b : X) : Set X :=
  {a, b}

end Set

end Aim
