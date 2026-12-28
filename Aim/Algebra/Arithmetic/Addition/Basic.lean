/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Common.Common
import Aim.Algebra.Arithmetic.Addition.Properties
import Aim.Algebra.Structures.Monoid

/-!
# Identity and rearrangement for abstract addition

Each statement asks for the structure it works over, and no more.

| Statements | Structure | Binder |
|---|---|---|
| `add_assoc` | a magma whose `+` is associative | `[Add R] [IsAddAssoc R]` |
| `add_comm` | a magma whose `+` is commutative | `[Add R] [IsAddComm R]` |
| `add_zero` | a magma with `0` a right identity | `[Add R] [Zero R] [IsAddZero R]` |
| `zero_add` | a magma with `0` a left identity | `[Add R] [Zero R] [IsZeroAdd R]` |
| `add_eq_iff_swap` | a commutative magma | `[AddCommMagma X]` |
| `zero_unique`, `zero_unique_right` | a unital magma | `[AddUnitalMagma R]` |
| `add_add_rev`, `add_left_comm`, `add_right_comm`, `add_add_add_comm` | a commutative associative magma | `[AddCommAssocMagma R]` |

The first four rows are the laws themselves. Each asks for its own class, so
that any statement which has the law can cite it. The other rows are derived
lemmas. Each asks for the weakest of Bourbaki's structures that proves it;
the structures are in `Aim/Algebra/Structures/Magma.lean`.

`add_zero_of_add_comm` is of another kind. It proves one law from two
others and is followed by the instance, so it lists exactly the laws its
proof uses.

The natural numbers, an abelian group and a field have every structure in
the table, so they have every lemma here.
-/

namespace Aim

universe u

/-- Addition is associative, in every structure where it is.

  ∀ a b c : R,  a + b + c = a + (b + c) -/
theorem add_assoc {R : Type u} [Add R] [IsAddAssoc R] (a b c : R) :
    a + b + c = a + (b + c) := by
  exact IsAddAssoc.add_assoc a b c

/-- Addition is commutative, in every structure where it is.

  ∀ a b : R,  a + b = b + a -/
theorem add_comm {R : Type u} [Add R] [IsAddComm R] (a b : R) :
    a + b = b + a := by
  exact IsAddComm.add_comm a b

/-- A sum equals `c` exactly when the sum with its inputs swapped equals `c`. -/
theorem add_eq_iff_swap {X : Type u} [AddCommMagma X] (a b c : X) :
    a + b = c ↔ b + a = c := by
    sorry

/-- Reversing three summands does not change their sum. -/
lemma add_add_rev {R : Type u} [AddCommAssocMagma R]
    (a b c : R) : a + b + c = c + (b + a) := by
  ac_rfl

/-- A left identity for addition is a right identity when addition is
commutative. This derives the law; to use the law, cite `add_zero`. -/
corollary add_zero_of_add_comm {R : Type u}
  [Zero R] [Add R] [IsZeroAdd R] [IsAddComm R] (x : R) : x + 0 = x := by
  rw [IsAddComm.add_comm x]
  rw [IsZeroAdd.zero_add]

/-- With commutativity, a left identity for addition is a right identity.
`add_zero_of_add_comm` is the proof. -/
instance {R : Type u} [Zero R] [Add R] [IsZeroAdd R] [IsAddComm R] :
    IsAddZero R :=
  ⟨add_zero_of_add_comm⟩

-- | `add_zero` | `x + 0 = x` | `zero_add` (ax) | Z a |
/-- `x + 0 = x`, in every structure where zero is a right identity for
addition. -/
corollary add_zero {R : Type u}
  [Zero R] [Add R] [IsAddZero R] (x : R) : x + 0 = x := by
  exact IsAddZero.add_zero x

-- | `zero_add` | `0 + x = x` | `zero_add` (ax) | Z a |
/-- `0 + x = x`, in every structure where zero is a left identity for
addition. -/
corollary zero_add {R : Type u}
  [Zero R] [Add R] [IsZeroAdd R] (x : R) : 0 + x = x := by
  exact IsZeroAdd.zero_add x

-- | `zero_unique` (left) | `(∀ x, z + x = x) → z = 0` | `(∀ x, x + z = x) → z = 0` | Z a.1° |
/-- In a unital magma an element that acts as a left identity is `0`. The
proof uses only that `0` is a right identity. -/
proposition zero_unique {R : Type u}
  [AddUnitalMagma R] (z : R) : (∀ x, z + x = x) → z = 0 := by
  intro h
  have hx0 := h 0
  rw [add_zero] at hx0
  exact hx0

-- | `zero_unique_right` | `(∀ x, x + z = x) → z = 0` | `zero_unique` | Z a.1° |
/-- In a unital magma an element that acts as a right identity is `0`. The
proof uses only that `0` is a left identity. -/
proposition zero_unique_right {R : Type u}
  [AddUnitalMagma R] (z : R) : (∀ x, x + z = x) → z = 0 := by
  intro h
  have hx0 := h 0
  rw [zero_add] at hx0
  exact hx0

-- | `lemma` | `add_left_comm` | `x + (y + z) = y + (x + z)` | — | — |
/-- The first two of three summands exchange.

  ∀ x y z : R,  x + (y + z) = y + (x + z) -/
lemma add_left_comm {R : Type u} [AddCommAssocMagma R]
  (x y z : R) : x + (y + z) = y + (x + z) := by
  rw [← IsAddAssoc.add_assoc, IsAddComm.add_comm x y, IsAddAssoc.add_assoc]

-- | `lemma` | `add_right_comm` | `x + y + z = x + z + y` | — | — |
/-- The last two of three summands exchange.

  ∀ x y z : R,  x + y + z = x + z + y -/
lemma add_right_comm {R : Type u} [AddCommAssocMagma R]
  (x y z : R) : x + y + z = x + z + y := by
  sorry

-- | `lemma` | `add_add_add_comm` | `x + y + (z + w) = x + z + (y + w)` | — | — |
/-- The two middle summands of a sum of two sums exchange.

  ∀ x y z w : R,  x + y + (z + w) = x + z + (y + w) -/
lemma add_add_add_comm {R : Type u} [AddCommAssocMagma R]
  (x y z w : R) : x + y + (z + w) = x + z + (y + w) := by
  sorry

end Aim
