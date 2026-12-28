/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Addition.Basic

/-!
# Cancellation of a common summand

Each statement asks for the structure it works over, and no more.

| Statements | Structure | Binder |
|---|---|---|
| `add_left_cancel`, `add_right_inj` | a magma with cancellation on the left | `[Add R] [IsAddLeftCancel R]` |
| `add_right_cancel`, `add_left_inj` | a magma with cancellation on the right | `[Add R] [IsAddRightCancel R]` |

No statement of the table assumes negation. `add_left_cancel_of_add_neg` and
`add_right_cancel_of_add_neg` are of another kind: each proves the law of
cancellation from negation and is followed by the instance, so it lists
exactly the laws its proof uses. Through those two instances every structure
with negation has the lemmas of the table. The natural numbers have them
through their own proofs of cancellation.

`add_left_inj` and `add_right_inj` are Mathlib's names, and the arithmetic
tactics cite them. Until 27 December 2026 each had a proved copy under the
name `add_eq_add_iff_right` or `add_eq_add_iff_left`.
-/

namespace Aim

universe u

/-- With negation, a summand on the left can be cancelled. This derives
the law; to use the law, cite `add_left_cancel`. -/
proposition add_left_cancel_of_add_neg {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
  (x y z : R) : x + y = x + z → y = z := by
  intro h
  have heq : x + y + -x = x + z + -x := congrArg (· + -x) h
  rw [IsAddComm.add_comm x y] at heq
  rw [IsAddComm.add_comm x z] at heq
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [add_zero] at heq
  rw [add_zero] at heq
  exact heq

/-- A structure with negation has cancellation on the left.
`add_left_cancel_of_add_neg` is the proof. -/
instance {R : Type u}
    [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R] :
    IsAddLeftCancel R :=
  ⟨add_left_cancel_of_add_neg⟩

-- | `proposition` | `add_left_cancel` | `x + y = x + z → y = z` | `add_right_cancel` | Z a.3° |
/-- A summand on the left can be cancelled, in every structure that has
cancellation on the left. -/
proposition add_left_cancel {R : Type u}
  [Add R] [IsAddLeftCancel R] (x y z : R) : x + y = x + z → y = z := by
  exact IsAddLeftCancel.add_left_cancel x y z

/-- With negation, a summand on the right can be cancelled. This derives
the law; to use the law, cite `add_right_cancel`. -/
proposition add_right_cancel_of_add_neg {R : Type u}
  [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R]
  (x y z : R) : y + x = z + x → y = z := by
  intro h
  have heq : y + x + -x = z + x + -x := congrArg (· + -x) h
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [IsAddAssoc.add_assoc] at heq
  rw [IsAddNegCancel.add_neg_cancel] at heq
  rw [add_zero] at heq
  rw [add_zero] at heq
  exact heq

/-- A structure with negation has cancellation on the right.
`add_right_cancel_of_add_neg` is the proof. -/
instance {R : Type u}
    [Add R] [Zero R] [IsZeroAdd R] [IsAddAssoc R] [IsAddComm R] [Neg R] [IsAddNegCancel R] :
    IsAddRightCancel R :=
  ⟨add_right_cancel_of_add_neg⟩

-- | `proposition` | `add_right_cancel` | `y + x = z + x → y = z` | `add_left_cancel` | Z a.3° |
/-- A summand on the right can be cancelled, in every structure that has
cancellation on the right. -/
proposition add_right_cancel {R : Type u}
  [Add R] [IsAddRightCancel R] (x y z : R) : y + x = z + x → y = z := by
  exact IsAddRightCancel.add_right_cancel x y z

-- | `lemma` | `add_left_inj` | `y + x = z + x ↔ y = z` | — | — |
/-- A summand on the right cancels from both sides of `=`, as an equivalence.

  ∀ x y z : R,  y + x = z + x ↔ y = z -/
lemma add_left_inj {R : Type u}
  [Add R] [IsAddRightCancel R]
  (x : R) {y z : R} : y + x = z + x ↔ y = z := by
  exact ⟨add_right_cancel x y z, congrArg (· + x)⟩

-- | `lemma` | `add_right_inj` | `x + y = x + z ↔ y = z` | — | — |
/-- A summand on the left cancels from both sides of `=`, as an equivalence.

  ∀ x y z : R,  x + y = x + z ↔ y = z -/
lemma add_right_inj {R : Type u}
  [Add R] [IsAddLeftCancel R]
  (x : R) {y z : R} : x + y = x + z ↔ y = z := by
  exact ⟨add_left_cancel x y z, congrArg (x + ·)⟩

end Aim
