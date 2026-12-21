/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.R2
import Aim.Algebra.CoordinateSpace.R3
import Aim.Algebra.Numerals

/-!
# Vectors: Examples

Worked examples for `Aim/Algebra/CoordinateSpace`: particular vectors, and
what addition, scalar multiplication, the dot product and the cross product
give on them.

The examples are written by the user. The file has one section so far, `R3Examples`, for vectors with three
entries. Inside it `F` is a complete ordered field, `v` and `w` are vectors
of `R3 F`, and `a` and `b` are scalars, so an example there does not have to
say so again. `R3` is a vector space (`VectorSpaces.R3`, in `R3.lean`), so
the laws of a vector space apply to `v` and `w`.

Lengths, norms and distances do not go here. `Aim/Algebra` holds what works
over any field and does not import analysis; an example that uses the
Euclidean norm goes beside it, in `Aim/Analysis/Euclidean`.

How to write an example with numbers. In the section `R3Examples` a
vector with the entries `1`, `2` and `3` is written `vec3 1 2 3`. `vec3` is
`R3.mk` with the field of the section, `F`, already filled in. It exists
only inside that section. With it no type has to be written:
`(vec3 1 2 3 + vec3 4 5 6) 0 = 1 + 4`.

Outside the section, or with `R3.mk` and `R2.mk` themselves, a vector
written with numbers needs its type, or Lean does not know which vectors
are meant. A number has no type of its own, and three numbers do not say
which field they are in. When an entry is taken of a sum, the type goes on
the whole bracket: `((R2.mk 1 2 + R2.mk 3 4 : R2 F)) 0`. For a scalar it is
`(2 : F)`.

Entry `i` of a vector `v` is `v[i]` or `v i`: `v[0]` and `v 0` are the
same entry, equal by `rfl`. They are spelled differently, and `rw` matches
by spelling: a hypothesis `h : v 0 = a` does not rewrite a goal `v[0] = a`.
There `exact h` closes it, or `show v 0 = a` first puts the goal in the
other spelling. An entry of a sum or of a scalar
multiple is true by `rfl`: `(v + w)[i] = v[i] + w[i]`. An equation between
numbers, such as `1 + 3 = 4`, is not; it is a theorem about the field.
Numbers such as `3` come from `Aim/Algebra/Numerals.lean`, which this file
imports.

The keywords `exercise` and `counterexample` of `Aim/Common/Common.lean`
are `example` under a textbook name.

Throughout, `F` is a complete ordered field, `v` and `w` are vectors, and
`a` and `b` are scalars, elements of `F`.
-/

namespace Aim

universe u

-- ## Vectors with three entries

section R3Examples

variable {F : Type u} [SetModel F] [CompleteOrderedField F] (v w : R3 F) (a b : F)

/-- `vec3 a b c` is the vector of `R3 F` with the entries `a`, `b` and `c`,
for the field `F` of this section. It is `R3.mk` with `F` filled in, so that
a vector written with numbers needs no type: `vec3 1 2 3`. -/
local notation "vec3" => @R3.mk F _

example : (vec3 1 2 3 + vec3 4 5 6) 0 = 1 + 4 := by
  rfl

-- `rw [h]` does not close this one: `rw` looks for the spelling `v 0`, and
-- the goal has `v[0]`. Its message is "Did not find an occurrence of the
-- pattern v 0 in v[0] = a". `exact` checks up to `rfl`, so it does.
example (h : v 0 = a) : v[0] = a := by
  exact h

end R3Examples

end Aim
