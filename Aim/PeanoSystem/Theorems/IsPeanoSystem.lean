import Aim.Relations.Functions.Theorems.Graph
import Aim.PeanoSystem.Interface.IsPeanoSystem
import Aim.PeanoSystem.Interface.PeanoSystem

/-!
# What a Peano triple gives, and the class as a triple

The first field of `IsPeanoSystem S f a` says that `S` is generated from
the start along the step. This file draws its three consequences, which
with the other two fields are Feferman's Definition 3.1 in full:

* `IsPeanoSystem.start_mem`: the start belongs to `S`.
* `IsPeanoSystem.step_mem`: `S` is closed under the step.
* `IsPeanoSystem.induction`: induction over `S`, his condition (iii).

It then states that the class is one triple:

* `PeanoSystem.isPeanoSystem`: for every `[PeanoSystem N]`, the triple
  `(Set.univ, succ, base)` is a Peano system.

So a construction that gives an instance of the class has given the Peano
certificate on the whole type.

Statements are exercises for the learner.

Throughout, `X` is a type, `S` is a set of elements of `X`, `f` is a
function from `X` to `X`, `a` and `x` are elements of `X`, `N` is a Peano
system, and `n` is an element of `N`.

Source: Feferman, *The Number Systems*, Chapter 3, Definition 3.1, p. 65.
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel (Set X)]

/-- The start of a Peano system belongs to its carrier. -/
theorem IsPeanoSystem.start_mem {S : Set X} {f : X → X} {a : X}
    (h : IsPeanoSystem S f a) :
    a ∈ S := by
    rw [h.generated]
    exact start_mem_generatedFrom a (graph f)

/-- The carrier of a Peano system is closed under the step. -/
theorem IsPeanoSystem.step_mem {S : Set X} {f : X → X} {a : X}
    (h : IsPeanoSystem S f a) {x : X} (hx : x ∈ S) :
    f x ∈ S := by
    --rw [h.generated]
    have gg := start_mem_generatedFrom x (graph f)
    --have hh := step_mem_generatedFrom gg (graph f)

    sorry


/-- **Induction on a Peano system.** If `P` holds at the start, and `P`
passes from each `x` in the carrier to `f x`, then `P` holds for every
element of the carrier. -/
theorem IsPeanoSystem.induction {S : Set X} {f : X → X} {a : X}
    (h : IsPeanoSystem S f a) (P : X → Prop) (start : P a)
    (step : ∀ x : X, x ∈ S → P x → P (f x)) :
    ∀ x : X, x ∈ S → P x := by
    intro x hx
    have gg := step x hx
    --have jj := gg start

    sorry

/-- **The class is one triple.** On a type `N` with the Peano axioms, the
whole type, the successor and the base are a Peano system. -/
theorem PeanoSystem.isPeanoSystem {N : Type u} [PeanoSystem N]
    [SetModel N] [SetModel (N × N)] [SetModel (Set N)] :
    IsPeanoSystem (Set.univ : Set N) succ PeanoSystem.base := by
    sorry

end Aim
