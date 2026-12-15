/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Intervals
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue

/-!
# Balls on the real line

The ε-neighborhood of an element `a` of the real line, for a positive
radius `ε`: the set of `x` such that `abs (x - a) < ε`. The real line here
is an ordered field `R`.

The source is Bartle and Sherbert, *Introduction to Real Analysis*, 4th
edition, section 2.2, page 35:

* Definition 2.2.7, the ε-neighborhood: `EpsilonNeighborhood`.
* The remark after it, that `x` belongs to the ε-neighborhood of `a` if and
  only if `-ε < x - a < ε`, if and only if `a - ε < x < a + ε`:
  `mem_epsilonNeighborhood_iff_sub` and `mem_epsilonNeighborhood_iff_lt_and_lt`.
* Theorem 2.2.8, an element in every ε-neighborhood of `a` is `a`:
  `eq_of_forall_mem_epsilonNeighborhood`.

Examples 2.2.9 (a), (b) and (c) of the book are not stated yet.

`self_mem_epsilonNeighborhood` and `EpsilonNeighborhoodAtOne` are not in the
book.

This is the step from intervals to balls. It is true in dimension one only:
it uses the order of `R`.

This file imports order theory and algebra. It imports nothing from
`Aim/Topology/` and nothing from `Aim/MetricSpaces/`. The balls of a metric
space in general are in `Aim/MetricSpaces/Spaces/MetricBalls.lean`.
-/

namespace Aim

universe u

-- ## The ε-neighborhood (Bartle 2.2.7)

/-- The ε-neighborhood of `a`: the set of `x` whose distance from `a` is
less than `ε`. Bartle, Definition 2.2.7, where it is written `V_ε(a)` and
is defined for a real number `a` and `ε > 0`.

  EpsilonNeighborhood a ε hε  :=  {x : R | |x - a| < ε}

The third argument is a proof that `ε` is positive, as the book requires. -/
def EpsilonNeighborhood {R : Type u} [OrderedField R]
    (a ε : R) (_hε : 0 < ε) : Set R :=
  {x : R | abs (x - a) < ε}

/-- `V[ε](a)` is the ε-neighborhood of `a`, the book's `V_ε(a)`. The proof
that `ε` is positive is looked for among the hypotheses. -/
notation "V(" ε ", " a ")" => EpsilonNeighborhood a ε

/-- Example, not in the book: the ε-neighborhood of `1`. -/
def EpsilonNeighborhoodAtOne {R : Type u} [OrderedField R]
    (ε : R) (hε : 0 < ε) : Set R :=
  EpsilonNeighborhood (1 : R) ε hε

/-- `x` belongs to the ε-neighborhood of `a` if and only if the distance
from `x` to `a` is less than `ε`. This is the definition, unfolded.

  ∀ a ε x : R,  0 < ε → (x ∈ V_ε(a) ↔ |x - a| < ε) -/
theorem mem_epsilonNeighborhood_iff {R : Type u} [OrderedField R]
    {a ε x : R} (hε : 0 < ε) :
    x ∈ EpsilonNeighborhood a ε hε ↔ abs (x - a) < ε := by
  constructor
  . --
    intro hx
    exact hx
  . --
    intro habs
    exact habs

-- ## The remark after 2.2.7

/-- `x` belongs to the ε-neighborhood of `a` if and only if `x - a` lies
strictly between `-ε` and `ε`. Bartle, after Definition 2.2.7.

  ∀ a ε x : R,  0 < ε → (x ∈ V_ε(a) ↔ -ε < x - a ∧ x - a < ε) -/
theorem mem_epsilonNeighborhood_iff_sub {R : Type u} [OrderedField R]
    {a ε x : R} (hε : 0 < ε) :
    x ∈ EpsilonNeighborhood a ε hε ↔ -ε < x - a ∧ x - a < ε := by
  constructor
  . --
    intro hneigh
    rw [← abs_lt_iff]
    exact hneigh
  . --
    intro hball
    rw [← abs_lt_iff] at hball
    exact hball

/-- `x` belongs to the ε-neighborhood of `a` if and only if `x` lies strictly
between `a - ε` and `a + ε`. Bartle, after Definition 2.2.7.

  ∀ a ε x : R,  0 < ε → (x ∈ V_ε(a) ↔ a - ε < x ∧ x < a + ε) -/
theorem mem_epsilonNeighborhood_iff_lt_and_lt {R : Type u} [OrderedField R]
    {a ε x : R} (hε : 0 < ε) :
    x ∈ EpsilonNeighborhood a ε hε ↔ a - ε < x ∧ x < a + ε := by
  constructor
  . --
    intro hneigh
    rw [← abs_sub_lt_iff]
    exact hneigh
  . --
    intro habs
    rw [← abs_sub_lt_iff] at habs
    exact habs


-- ## The centre

/-- The centre belongs to each of its ε-neighborhoods, since `|a - a| = 0`.
Not in the book.

  ∀ a ε : R,  0 < ε → a ∈ V_ε(a) -/
theorem self_mem_epsilonNeighborhood {R : Type u} [OrderedField R]
    (a ε : R) (hε : 0 < ε) :
    a ∈ EpsilonNeighborhood a ε hε := by
  rw [mem_epsilonNeighborhood_iff hε]
  rw [sub_self]
  rw [abs_zero]
  exact hε

-- ## An element in every neighborhood (Bartle 2.2.8)

/-- An element that belongs to every ε-neighborhood of `a` is `a`. Bartle,
Theorem 2.2.8.

  ∀ a x : R,  (∀ ε : R, 0 < ε → x ∈ V_ε(a)) → x = a

The book's proof cites its Theorem 2.1.9. In the project the same statement
written with `abs` is `eq_of_forall_pos_abs_sub_lt`. -/
theorem eq_of_forall_mem_epsilonNeighborhood {R : Type u} [OrderedField R]
    {a x : R} (h : ∀ (ε : R) (hε : 0 < ε), x ∈ EpsilonNeighborhood a ε hε) :
    x = a := by
  exact eq_of_forall_pos_abs_sub_lt h

end Aim
