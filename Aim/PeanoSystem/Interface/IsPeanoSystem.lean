import Aim.Induction.GeneratedFrom
import Aim.Relations.Functions.Interface.Function

/-!
# The Peano triple

Feferman defines a Peano system as a triple `(P, Sc, 1)`: a set, a function
on it, and an element of it. This file keeps that shape. A Peano system is
a triple `(S, f, a)` of

* a carrier set `S` of elements of a type `X`,
* a step `f : X → X`, and
* a start `a : X`,

satisfying the three conditions of `IsPeanoSystem S f a`. The three are
passed as plain arguments, and nothing is bundled.

The carrier is a set and not a type, so that a construction whose numbers
are some of the elements of a larger type, as the numerals `∅`, `{∅}`,
`{{∅}}`, … are some of the sets, can state that it is a Peano system. This
statement is the Peano certificate of a construction.

| Feferman, 3.1 | Here |
|---|---|
| `1 ∈ P`, and `Sc x ∈ P` for `x ∈ P` | theorems, from `generated` |
| (i) `Sc x ≠ 1` | `start_not_step` |
| (ii) `Sc` is one-to-one | `step_injective` |
| (iii) a subset containing `1` and closed under `Sc` is all of `P` | a theorem, from `generated` |

The first field says that `S` is the set generated from the start along
the step. It gives three facts at once: the start belongs to `S`, `S` is
closed under the step, and induction over `S`. They are stated in
`Theorems/IsPeanoSystem.lean`.

The class `PeanoSystem N` is the case where the carrier is the whole type:
`IsPeanoSystem Set.univ succ PeanoSystem.base`, also in
`Theorems/IsPeanoSystem.lean`. Arithmetic is written against the class, with
`succ n` and no hypothesis `n ∈ S`.

Throughout, `X` is a type, `S` is a set of elements of `X`, `f` is a
function from `X` to `X`, and `a`, `x` and `y` are elements of `X`.

Source: Feferman, *The Number Systems*, Chapter 3, Definition 3.1, p. 65.
The design is `architecture/natural-numbers.md`, "The triple: carrier set,
step and start".
-/

namespace Aim

universe u

/-- The triple `(S, f, a)` is a Peano system: `S` is the set generated from
the start `a` along the step `f`, no step from `S` returns to the start,
and the step is injective on `S`. -/
structure IsPeanoSystem {X : Type u} [SetModel X] [SetModel (X × X)] [SetModel (Set X)]
    (S : Set X) (f : X → X) (a : X) : Prop where
    /-- `S` is the set generated from `a` along `f`. -/
    generated : S = generatedFrom a (graph f)
    /-- The start is not a step from an element of `S`: `f x ≠ a`. -/
    start_not_step : ∀ x : X, x ∈ S → f x ≠ a
    /-- The step is injective on `S`: if `f x = f y` then `x = y`. -/
    step_injective : ∀ x y : X, x ∈ S → y ∈ S → f x = f y → x = y

end Aim
