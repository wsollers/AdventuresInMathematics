/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.CoordinateSpace

/-!
# The operations on vectors, and their laws

Vectors with `n` entries are added, negated and multiplied by a scalar entry
by entry. Johnston, *Introduction to Linear and Matrix Algebra*, section 1.1:
Definition 1.1.1 (addition, page 3), Definition 1.1.2 (scalar
multiplication, page 5), the zero vector, `-v` and `v - w = v + -w`
(page 5).

The file has three parts.

* The operations. They are data: nothing is proved to give them.
* One lemma for each operation that says what the entry at position `i` is.
  Each is true by definition.
* The laws: Johnston, Theorem 1.1.1 (page 3), the two facts of page 6, and
  Theorem 1.1.2 (page 6), with `1 • v = v`. They are open. Each proof has
  the same three moves: `funext i`, the entry lemmas, one law of the field.

The laws are theorems with names, so that the instances which make `R2` a
vector space (`R2.lean`) cite them, and so that the operations themselves do
not depend on an open proof.

Throughout, `F` is a field, `n` is the number of entries, `v`, `w` and `x`
are vectors with `n` entries in `F`, `i` is a position, and `c` and `d` are
scalars.
-/

namespace Aim

universe u

namespace Vector

-- ## The operations, entry by entry

/-- Addition of vectors. Johnston, Definition 1.1.1. -/
instance {F : Type u} [Add F] {n : Nat} : Add (Vector F n) := ⟨fun v w i => v i + w i⟩

/-- The zero vector: every entry is `0`. -/
instance {F : Type u} [Zero F] {n : Nat} : Zero (Vector F n) := ⟨fun _ => 0⟩

/-- The negative of a vector. -/
instance {F : Type u} [Neg F] {n : Nat} : Neg (Vector F n) := ⟨fun v i => -v i⟩

/-- Subtraction is the derived operation `v + -w`, as it is in a field. -/
instance {F : Type u} [Add F] [Neg F] {n : Nat} : Sub (Vector F n) := ⟨fun v w => v + -w⟩

instance {F : Type u} [Add F] [Neg F] {n : Nat} : IsSubEqAddNeg (Vector F n) := ⟨fun _ _ => rfl⟩

/-- Multiplication of a vector by a scalar. Johnston, Definition 1.1.2. -/
instance {F : Type u} [Mul F] {n : Nat} : SMul F (Vector F n) := ⟨fun c v i => c * v i⟩

-- ## The entry at position `i`

theorem add_apply {F : Type u} [Add F] {n : Nat} (v w : Vector F n) (i : Fin n) :
    (v + w) i = v i + w i := by rfl

theorem zero_apply {F : Type u} [Zero F] {n : Nat} (i : Fin n) :
    (0 : Vector F n) i = 0 := by rfl

theorem neg_apply {F : Type u} [Neg F] {n : Nat} (v : Vector F n) (i : Fin n) :
    (-v) i = -v i := by rfl

theorem sub_apply {F : Type u} [Add F] [Neg F] {n : Nat} (v w : Vector F n) (i : Fin n) :
    (v - w) i = v i + -w i := by rfl

theorem smul_apply {F : Type u} [Mul F] {n : Nat} (c : F) (v : Vector F n) (i : Fin n) :
    (c • v) i = c * v i := by rfl

-- ## The laws of addition

/-- Vector addition is commutative. Johnston, Theorem 1.1.1 (a). -/
theorem add_comm {F : Type u} [Field F] {n : Nat} (v w : Vector F n) :
    v + w = w + v := by
  sorry

/-- Vector addition is associative. Johnston, Theorem 1.1.1 (b), his
Exercise 1.1.14. -/
theorem add_assoc {F : Type u} [Field F] {n : Nat} (v w x : Vector F n) :
    (v + w) + x = v + (w + x) := by
  sorry

/-- Adding the zero vector on the left changes nothing. -/
theorem zero_add {F : Type u} [Field F] {n : Nat} (v : Vector F n) :
    0 + v = v := by
  sorry

/-- A vector plus its negative is the zero vector. Johnston, page 6:
`v - v = 0`. -/
theorem add_neg {F : Type u} [Field F] {n : Nat} (v : Vector F n) :
    v + -v = 0 := by
  sorry

-- ## The laws of scalar multiplication

/-- A scalar distributes over a sum of vectors. Johnston, Theorem 1.1.2 (a). -/
theorem smul_add {F : Type u} [Field F] {n : Nat} (c : F) (v w : Vector F n) :
    c • (v + w) = c • v + c • w := by
  sorry

/-- A vector distributes over a sum of scalars. Johnston, Theorem 1.1.2 (b),
his Exercise 1.1.15. -/
theorem add_smul {F : Type u} [Field F] {n : Nat} (c d : F) (v : Vector F n) :
    (c + d) • v = c • v + d • v := by
  sorry

/-- Multiplying by a product of scalars is multiplying twice. Johnston,
Theorem 1.1.2 (c), his Exercise 1.1.15. -/
theorem mul_smul {F : Type u} [Field F] {n : Nat} (c d : F) (v : Vector F n) :
    (c * d) • v = c • (d • v) := by
  sorry

/-- The scalar `1` changes nothing. -/
theorem one_smul {F : Type u} [Field F] {n : Nat} (v : Vector F n) :
    (1 : F) • v = v := by
  sorry

end Vector

end Aim
