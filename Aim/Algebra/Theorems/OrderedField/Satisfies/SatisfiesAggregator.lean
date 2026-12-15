/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Satisfies.IsOrderedAddMonoid
import Aim.Algebra.Theorems.OrderedField.Satisfies.IsStrictOrderedRing

/-!
# What an ordered field satisfies

The certificates that an ordered field is an ordered monoid under `+` and a
strictly ordered ring, with Mathlib's names. With them a lemma stated for

    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]
    [CommRing X]     [LinearOrder X] [IsStrictOrderedRing X]

applies to an ordered field. The design is
`architecture/algebra-laws-rungs-certificates.md`.
-/
