/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.RealLine.Bounds.Bounds

/-!
# The algebra of bounds on the real line

The arithmetic of bounds, extrema, suprema and infima of subsets of the real
line: what happens to a bound, a supremum or an infimum when a set is moved
(`S + c`), scaled (`c S`), reflected (`-S`), or combined with another set
(`S + T`, `S - T`, `S T`).

The real line here is an ordered field `R`. A supremum is a hypothesis,
`IsSup S a`, and not a value: "the supremum of `S + T` is `a + b`" is
`IsSup S a → IsSup T b → IsSup (S + T) (a + b)`. So no statement here needs
completeness.

Each law is proved by its own argument, from the definitions and the ε form
of the supremum. No order isomorphism is used.

The statements that use only `≤` and the set operations are in
`Aim/OrderTheory/Bounds/`. The ones here use `+`, `*`, `-x`, `x⁻¹` or `abs`.

This file imports order theory and algebra. It imports nothing from
`Aim/Topology/` and nothing from `Aim/MetricSpaces/`.

Written so far: the ε form of the supremum and of the infimum (Bartle and
Sherbert, *Introduction to Real Analysis*, 4th edition, Lemma 2.3.4,
page 38).

Still to be written, from the analysis part of BND-001 in `TODO.md`:

* a set is bounded if and only if `abs x ≤ M` for some `M` and all its
  elements;
* displacement, dilation and reflection of a set, and their bounds;
* the supremum and infimum of `S + c`, `c S`, `-S`, `S + T`, `S - T`,
  `abs S`, `S⁻¹`, `S T` and `S / T`.
-/

namespace Aim

universe u

-- ## The ε form of the supremum and of the infimum (Bartle 2.3.4)

/-- An element of `S` lies within `ε` of the supremum: if `a` is the
supremum of `S` and `ε` is positive, some element of `S` is greater than
`a - ε`. Bartle, Lemma 2.3.4, the direction from the supremum.

  ∀ S : Set R, ∀ a ε : R,  IsSup S a → 0 < ε → ∃ x : R, x ∈ S ∧ a - ε < x

From `h : IsSup S a` and `hε : 0 < ε` it is written `h.exists_mem_sub_lt hε`. -/
theorem IsSup.exists_mem_sub_lt {R : Type u} [SetModel R] [OrderedField R]
    {S : Set R} {a ε : R} (h : IsSup S a) (hε : 0 < ε) :
    ∃ x : R, x ∈ S ∧ a - ε < x := by
  rw [IsSup, IsLUB] at h
  sorry

/-- An element of `S` lies within `ε` of the infimum: if `a` is the infimum
of `S` and `ε` is positive, some element of `S` is less than `a + ε`.

  ∀ S : Set R, ∀ a ε : R,  IsInf S a → 0 < ε → ∃ x : R, x ∈ S ∧ x < a + ε

From `h : IsInf S a` and `hε : 0 < ε` it is written `h.exists_mem_lt_add hε`. -/
theorem IsInf.exists_mem_lt_add {R : Type u} [SetModel R] [OrderedField R]
    {S : Set R} {a ε : R} (h : IsInf S a) (hε : 0 < ε) :
    ∃ x : R, x ∈ S ∧ x < a + ε := by
  sorry

/-- `a` is the supremum of `S` if and only if `a` is an upper bound of `S`
and, for every positive `ε`, some element of `S` is greater than `a - ε`.
Bartle, Lemma 2.3.4, page 38.

  ∀ S : Set R, ∀ a : R,
    IsSup S a ↔
      a ∈ upperBounds S ∧ ∀ ε : R, 0 < ε → ∃ x : R, x ∈ S ∧ a - ε < x

The book supposes that `a` is an upper bound and states the rest as the
equivalence. Here "`a` is an upper bound" is the first half of the right
side, as in `isSup_iff_forall_lt_exists_mem_gt`. -/
theorem isSup_iff_forall_pos_exists_mem_sub_lt {R : Type u} [SetModel R] [OrderedField R]
    {S : Set R} {a : R} :
    IsSup S a ↔
      a ∈ upperBounds S ∧ ∀ ε : R, 0 < ε → ∃ x : R, x ∈ S ∧ a - ε < x := by
  sorry

/-- `a` is the infimum of `S` if and only if `a` is a lower bound of `S`
and, for every positive `ε`, some element of `S` is less than `a + ε`. The
statement of Lemma 2.3.4 for the infimum.

  ∀ S : Set R, ∀ a : R,
    IsInf S a ↔
      a ∈ lowerBounds S ∧ ∀ ε : R, 0 < ε → ∃ x : R, x ∈ S ∧ x < a + ε -/
theorem isInf_iff_forall_pos_exists_mem_lt_add {R : Type u} [SetModel R] [OrderedField R]
    {S : Set R} {a : R} :
    IsInf S a ↔
      a ∈ lowerBounds S ∧ ∀ ε : R, 0 < ε → ∃ x : R, x ∈ S ∧ x < a + ε := by
  sorry

end Aim
