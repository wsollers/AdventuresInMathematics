import Aim.SetTheory.Theorems.Pair
import Aim.SetTheory.Collection

/-!
# The Kuratowski pair

The Kuratowski pair of `a` and `b` is the collection `{{a}, {a, b}}`. It is
an ordered pair built from sets alone, so the ordered pair need not be taken
as a primitive notion. Kuratowski gave the definition in 1921.

It is an abbreviation, not a new type. A Kuratowski pair is a collection, so
the membership lemmas for `{a}` and `insert` apply to it as stated, and it
is the pair of the sets `{a}` and `{a, b}`: `Set.pair {a} (Set.pair a b)`.

Both terms must be elements of one type, because `{a, b}` is a set of
elements of one type, and the pair is a collection, not an element. That is
why the product of two sets and relations use Lean's ordered pair `(a, b)`
and not this one. The construction belongs with the axiomatic set theories,
where every object is a set; `Constructions/ZFCSet/` uses its own
Kuratowski pair to encode the members of product spaces.

Other subjects import `Aim/SetTheory/`, never this file.

The statements below are exercises for the learner. The certificate that the
Kuratowski pair satisfies the ordered pair contract is in
`Satisfies/OrderedPairInterface.lean`; it is the last theorem of this file.

Sources: Feferman, *The Number Systems*, Exercise Group 2.3, exercise 1(b),
p. 53. Enderton, *Elements of Set Theory*, chapter 3, p. 36, gives the
definition and proves the law as Theorem 3A. Jech, *Set Theory*, 3rd
edition, chapter 1, p. 7, takes the same definition and leaves the law as
Exercise 1.1.
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X] [SetModel (Set X)]

namespace Set

/-- The Kuratowski pair of `a` and `b`: the collection `{{a}, {a, b}}`. It
is an ordered pair, with first term `a` and second term `b`. -/
abbrev kuratowskiPair (a b : X) : Collection X :=
  {{a}, {a, b}}

/-- A set belongs to the Kuratowski pair of `a` and `b` exactly when it is
`{a}` or it is `{a, b}`. -/
theorem mem_kuratowskiPair_iff {a b : X} {S : Set X} :
    S ∈ kuratowskiPair a b ↔ S = {a} ∨ S = pair a b := by
  sorry

/-- Two Kuratowski pairs are equal exactly when their first terms are equal
and their second terms are equal. Feferman, exercise 1(b); this is the law
(2:3-5) of the ordered pair. -/
theorem kuratowskiPair_eq_iff {a b c d : X} :
    kuratowskiPair a b = kuratowskiPair c d ↔ a = c ∧ b = d := by
  sorry

end Set

end Aim
