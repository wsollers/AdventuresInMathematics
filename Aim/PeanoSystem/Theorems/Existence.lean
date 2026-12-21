import Aim.PeanoSystem.Interface.PeanoSystem
import Aim.PeanoSystem.Theorems.IsPeanoSystem

/-!
# A Peano system exists

Feferman, *The Number Systems*, Chapter 3, p. 65, assumes as Axiom 3.2 that
there exists at least one Peano system. Here it is not an axiom. A
construction satisfies it by its Peano certificate: a triple `(S, f, a)`
with `IsPeanoSystem S f a`. An instance of the class `PeanoSystem N` is
that certificate on the whole type, by `PeanoSystem.isPeanoSystem`.

Two theorems turn a certificate into the statement of Axiom 3.2.

* `exists_isPeanoSystem`: his statement as he makes it, for triples. It
  cites `PeanoSystem.isPeanoSystem`, and is as proved as that theorem.
* `exists_of_instance`: the same for the class. It cites nothing.

Each construction states the result for itself, beside its certificate:

| Construction | Where a Peano system comes from |
|---|---|
| `LeanNat` | the inductive type `Nat`; no axiom is used |
| Zermelo's or von Neumann's numerals | the axiom of infinity of the set theory they are built in |

Throughout, `N` is a Peano system.
-/

namespace Aim
namespace PeanoSystem

universe u

/-- **Feferman's Axiom 3.2, from a certificate.** If `N` is a Peano system,
then there exists at least one Peano system. -/
theorem exists_of_instance (N : Type u) [h : PeanoSystem N] :
    ∃ M : Type u, Nonempty (PeanoSystem M) := by
  exact ⟨N, ⟨h⟩⟩

/-- **Feferman's Axiom 3.2, for triples.** If `N` is a Peano system, then
there exist a type `X`, a set `S` of elements of `X`, a function `f` from
`X` to `X` and an element `a` of `X` such that `(S, f, a)` is a Peano
system. The same type works for every selection of set models. -/
theorem exists_isPeanoSystem (N : Type u) [PeanoSystem N] :
    ∃ X : Type u, ∀ [SetModel X] [SetModel (X × X)] [SetModel (Set X)],
      ∃ (S : Set X) (f : X → X) (a : X), IsPeanoSystem S f a := by
  refine ⟨N, ?_⟩
  intro _ _ _
  exact ⟨Set.univ, succ, PeanoSystem.base, PeanoSystem.isPeanoSystem⟩

end PeanoSystem
end Aim
