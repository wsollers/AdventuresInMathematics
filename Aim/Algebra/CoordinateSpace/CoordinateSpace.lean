/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Division.Field
import Aim.Algebra.Sums.Finite

/-!
# Vectors with `n` entries

`Vector F n` is the set of vectors with `n` entries in `F`: the functions
from `Fin n` to `F`. The entry of `v` at position `i` is `v i`, and positions
start at `0`. It is also written `v[i]`, with `i` a natural number: `v[0]`,
`v[1]`. The two are equal by `rfl`, and `v[i]` is refused when `i` is not
less than `n`. The theorems are stated with `v i`. Johnston, *Introduction to Linear and Matrix Algebra*, section
1.1, page 1; Axler, *Linear Algebra Done Right*, 1.8 and 1.11.

Inside `namespace Aim` the name `Vector` is this one. Lean has a `Vector` of
its own (an array of fixed length), which is `_root_.Vector`. After
`open Aim` the bare name is ambiguous; write `Aim.Vector` there.

`Rn F n` is the same set when `F` is a complete ordered field, and `R1`,
`R2` and `R3` are `Rn` with one, two and three entries.

This file has no algebra of vectors: it is the type, the entries, equality,
and the vectors written out with one, two and three entries. Addition,
negation and scalar multiplication are in `VectorOperations.lean`, and the
first vector space, `R2`, is in `R2.lean`.

The standard basis vectors, the dot product and the cross product are here
because they work over any field. Lengths and angles need the order of the
scalars and are in `Aim/Analysis/Euclidean/Euclidean.lean`.
-/
namespace Aim

universe u v w

abbrev Vector (F : Type u) (n : Nat) := Fin n → F
abbrev Rn (F : Type u) [SetModel F] [CompleteOrderedField F] (n : Nat) := Vector F n
abbrev R1 (F : Type u) [SetModel F] [CompleteOrderedField F] := Rn F 1
abbrev R2 (F : Type u) [SetModel F] [CompleteOrderedField F] := Rn F 2
abbrev R3 (F : Type u) [SetModel F] [CompleteOrderedField F] := Rn F 3

-- ## The entry at a position, written `v[i]`

/-- `v[i]` is the entry of the vector `v` at position `i`, for a natural
number `i` less than `n`. It is `v i` with the position written as a number:
`v[0] = v 0` by `rfl`. Lean must be able to see that `i < n`; for a position
written out, such as `v[2]`, it checks this itself, and `v[3]` on a vector
with three entries is refused. -/
instance {F : Type u} {n : Nat} : GetElem (Vector F n) Nat F (fun _ i => i < n) where
  getElem v i h := v ⟨i, h⟩

namespace Vector

theorem ext {α : Type u} {n : Nat} {v w : Vector α n} (h : ∀ i, v i = w i) : v = w := by
  exact funext h

def mk1 {F : Type u} (a : F) : Vector F 1 := fun _ => a
def mk2 {F : Type u} (a b : F) : Vector F 2 := Fin.cases a (mk1 b)
def mk3 {F : Type u} (a b c : F) : Vector F 3 := Fin.cases a (mk2 b c)

def basis {F : Type u} [Field F] {n : Nat} (i : Fin n) : Vector F n :=
  fun j => if i = j then 1 else 0

def dot {F : Type u} [Field F] {n : Nat} (v w : Vector F n) : F :=
  finSum fun i => v i * w i

end Vector

abbrev R1.mk {F : Type u} [SetModel F] [CompleteOrderedField F] (a : F) : R1 F := Vector.mk1 a
abbrev R2.mk {F : Type u} [SetModel F] [CompleteOrderedField F] (a b : F) : R2 F := Vector.mk2 a b
abbrev R3.mk {F : Type u} [SetModel F] [CompleteOrderedField F] (a b c : F) : R3 F := Vector.mk3 a b c

abbrev Vector.e {F : Type u} [Field F] {n : Nat} (i : Fin n) : Vector F n := Vector.basis i

abbrev R2.i {F : Type u} [SetModel F] [CompleteOrderedField F] : R2 F := Vector.e 0
abbrev R2.j {F : Type u} [SetModel F] [CompleteOrderedField F] : R2 F := Vector.e 1
abbrev R3.i {F : Type u} [SetModel F] [CompleteOrderedField F] : R3 F := Vector.e 0
abbrev R3.j {F : Type u} [SetModel F] [CompleteOrderedField F] : R3 F := Vector.e 1
abbrev R3.k {F : Type u} [SetModel F] [CompleteOrderedField F] : R3 F := Vector.e 2

def Vector.cross {F : Type u} [Field F] (v w : Vector F 3) : Vector F 3 :=
  mk3 (v 1 * w 2 - v 2 * w 1) (v 2 * w 0 - v 0 * w 2) (v 0 * w 1 - v 1 * w 0)

abbrev R3.cross {F : Type u} [SetModel F] [CompleteOrderedField F] (v w : R3 F) := Vector.cross v w
end Aim
