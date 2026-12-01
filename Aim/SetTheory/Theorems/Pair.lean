import Aim.SetTheory.Theorems.Membership
import Aim.SetTheory.Interface.Pair

/-!
# Pairs

Statements are exercises for the learner, ordered by dependency.

Throughout, `X` is a type and `a`, `b`, `c`, `d` and `x` are elements of `X`.

The last theorem is what the Kuratowski pair rests on; see
`Constructions/KuratowskiPair/KuratowskiPair.lean`.

Source: Feferman, *The Number Systems*, Exercise Group 2.3, exercise 1(a),
p. 53.
-/

namespace Aim
namespace Set

universe u

/-- An element belongs to the pair of `a` and `b` exactly when it is `a` or
it is `b`. -/
theorem mem_pair_iff {X : Type u} {a b x : X} :
    x ∈ pair a b ↔ x = a ∨ x = b := by
  sorry

/-- A pair has no order. -/
theorem pair_comm {X : Type u} (a b : X) :
    pair a b = pair b a := by
  sorry

/-- Two pairs are equal exactly when their elements match in one order or
in the other. The elements need not be distinct. Feferman, exercise 1(a). -/
theorem pair_eq_pair_iff {X : Type u} {a b c d : X} :
    pair a b = pair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  sorry

end Set
end Aim
