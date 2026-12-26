/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.IdentityElement
import Aim.Algebra.Elements.Interface.AbsorbingElement
import Aim.Algebra.Elements.Interface.IdempotentElement
import Aim.Algebra.Elements.Interface.CancellableElement
import Aim.Algebra.Elements.Interface.InvertibleElement
import Aim.Algebra.Elements.Theorems.IdentityElement
import Aim.Algebra.Elements.Theorems.AbsorbingElement
import Aim.Algebra.Elements.Theorems.IdempotentElement
import Aim.Algebra.Elements.Theorems.CancellableElement
import Aim.Algebra.Elements.Theorems.InvertibleElement

/-!
# Elements

The properties an element can have under one binary operation. The Bourbaki
references are to *Algebra I*, chapter I.

| File | Notion | Reference |
|---|---|---|
| `IdentityElement` | identity, or neutral, element | §2, no. 1, Definition 1, p. 12 |
| `AbsorbingElement` | absorbing element | Howie, *Fundamentals of Semigroup Theory*, §1.1, p. 2 |
| `IdempotentElement` | idempotent element | §1, no. 4, Example 2, p. 7 |
| `CancellableElement` | cancellable, or regular, element | §2, no. 2, Definition 5, p. 15 |
| `InvertibleElement` | inverse, invertible element | §2, no. 3, Definition 6, p. 15 |

These are properties, and several elements of one set can share one. The
distinguished element of a tuple such as `(N, 0, +)` is data: `PointedMagmaData`
and `PointedSet` list it, and a statement such as `op.IsIdentity 0` is its
certificate.

Zero divisors, nilpotent, irreducible and prime elements need two operations
and are not here.
-/
