/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.VectorSpace
import Aim.Algebra.Sums.Finite

/-! # Coordinate vectors and pointwise vector algebra -/
namespace Aim

universe u v w

abbrev Tuple (F : Type u) (n : Nat) := Fin n → F
abbrev Rn (F : Type u) [CompleteOrderedField F] (n : Nat) := Tuple F n
abbrev R1 (F : Type u) [CompleteOrderedField F] := Rn F 1
abbrev R2 (F : Type u) [CompleteOrderedField F] := Rn F 2
abbrev R3 (F : Type u) [CompleteOrderedField F] := Rn F 3

namespace Tuple

theorem ext {α : Type u} {n : Nat} {v w : Tuple α n} (h : ∀ i, v i = w i) : v = w := by
  exact funext h

def mk1 {F : Type u} (a : F) : Tuple F 1 := fun _ => a
def mk2 {F : Type u} (a b : F) : Tuple F 2 := Fin.cases a (mk1 b)
def mk3 {F : Type u} (a b c : F) : Tuple F 3 := Fin.cases a (mk2 b c)

def basis {F : Type u} [Field F] {n : Nat} (i : Fin n) : Tuple F n :=
  fun j => if i = j then 1 else 0

def dot {F : Type u} [Field F] {n : Nat} (v w : Tuple F n) : F :=
  finSum fun i => v i * w i

end Tuple

abbrev R1.mk {F : Type u} [CompleteOrderedField F] (a : F) : R1 F := Tuple.mk1 a
abbrev R2.mk {F : Type u} [CompleteOrderedField F] (a b : F) : R2 F := Tuple.mk2 a b
abbrev R3.mk {F : Type u} [CompleteOrderedField F] (a b c : F) : R3 F := Tuple.mk3 a b c

abbrev Tuple.e {F : Type u} [Field F] {n : Nat} (i : Fin n) : Tuple F n := Tuple.basis i

abbrev R2.i {F : Type u} [CompleteOrderedField F] : R2 F := Tuple.e 0
abbrev R2.j {F : Type u} [CompleteOrderedField F] : R2 F := Tuple.e 1
abbrev R3.i {F : Type u} [CompleteOrderedField F] : R3 F := Tuple.e 0
abbrev R3.j {F : Type u} [CompleteOrderedField F] : R3 F := Tuple.e 1
abbrev R3.k {F : Type u} [CompleteOrderedField F] : R3 F := Tuple.e 2

def Tuple.cross {F : Type u} [Field F] (v w : Tuple F 3) : Tuple F 3 :=
  mk3 (v 1 * w 2 - v 2 * w 1) (v 2 * w 0 - v 0 * w 2) (v 0 * w 1 - v 1 * w 0)

abbrev R3.cross {F : Type u} [CompleteOrderedField F] (v w : R3 F) := Tuple.cross v w
end Aim
