/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field

/-!
# The Complex Plane

A complex number is a pair of real numbers: its real part and its imaginary
part. `Complex F` is the type of the complex numbers whose two parts are in
`F`. The complex number with real part `a` and imaginary part `b`, written
`a + bi` on paper, is `⟨a, b⟩` or `Complex.mk a b`, and the parts of `z` are
`z.re` and `z.im`.

`F` stands for the real numbers. The type asks nothing of `F`, and each
operation asks only for what it uses: addition for `+` on `F`, scalar
multiplication for `*` on `F`, and multiplication for a field, because it
subtracts.

For complex numbers `z = a + bi` and `w = c + di` and a real number `r`:

| Operation | Written | Value |
|---|---|---|
| addition | `z + w` | `(a + c) + (b + d)i` |
| multiplication | `z * w` | `(a * c - b * d) + (a * d + b * c)i` |
| scalar multiplication | `r • z` | `(r * a) + (r * b)i` |

The operations are data: nothing is proved to give them. This file has no
theorems yet. The source book and the order of topics are not recorded here;
they are to be written in when the work starts.

Inside `namespace Aim` the name `Complex` is this one. Mathlib has a
`Complex` of its own, which is `_root_.Complex` in a file that imports both.
-/

namespace Aim

universe u

/-- A complex number with parts in `F`: the real part `re` and the imaginary
part `im`. -/
structure Complex (F : Type u) where
  /-- The real part. -/
  re : F
  /-- The imaginary part. -/
  im : F

namespace Complex

-- ## The operations

/-- Addition of complex numbers, part by part:
`(a + bi) + (c + di) = (a + c) + (b + d)i`. -/
instance {F : Type u} [Add F] : Add (Complex F) :=
  ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩

/-- Multiplication of complex numbers:
`(a + bi) * (c + di) = (a * c - b * d) + (a * d + b * c)i`. -/
instance {F : Type u} [Field F] : Mul (Complex F) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

/-- Multiplication of a complex number by a real number, part by part:
`r • (a + bi) = (r * a) + (r * b)i`. -/
instance {F : Type u} [Mul F] : SMul F (Complex F) :=
  ⟨fun r z => ⟨r * z.re, r * z.im⟩⟩

end Complex

end Aim
