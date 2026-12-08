/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation

/-!
# Sketch: `rw` does not see through a spelling or a definition

This file is a sketch kept beside the design note
`architecture/algebra-moves-and-certificates.md`, Part 1b, and Q31 of
`Aim/Topology/Topology/NOTES.md`. It is not part of the library: nothing
imports it, it is not under `Aim/`, and its declarations are in the
namespace `AimSketch`.

To check it:

    lake env lean architecture/sketches/RewriteSpelling.lean

The rule it records: `rw` looks for the left side of a law as it is written
and does not unfold notation or definitions to make a match; `exact` does
unfold them. So a statement made through an abstraction is accepted by
`exact` and is not found by `rw`.

Each failure is written with `fail_if_success`, which succeeds exactly when
the tactic after it fails. The file therefore compiles, and it stops
compiling if Lean ever starts accepting one of these rewrites.
-/

namespace AimSketch
open Aim

universe u

-- ## The numeral is the field

/-- `0` is notation for `Zero.zero`. -/
example {X : Type u} [Zero X] : (0 : X) = Zero.zero := by
  rfl

/-- `1` is notation for `One.one`. -/
example {X : Type u} [One X] : (1 : X) = One.one := by
  rfl

-- ## The words can be written

section
open Zero One

/-- `a + zero = a` is the existing law `add_zero`, by `exact`. -/
example {X : Type u} [Zero X] [Add X] [IsAddZero X] (a : X) :
    a + zero = a := by
  exact IsAddZero.add_zero a

/-- `a * one = a` is the existing law `mul_one`, by `exact`. -/
example {X : Type u} [One X] [Mul X] [IsMulOne X] (a : X) :
    a * one = a := by
  exact IsMulOne.mul_one a

end

-- ## A law in one spelling, a goal in the other

/-- The right identity law of addition, written with `Zero.zero` in place
of `0`. A test object only. -/
class IsAddZeroWord (X : Type u) [Zero X] [Add X] : Prop where
  add_zero : ∀ a : X, a + Zero.zero = a

/-- `exact` accepts the law in the other spelling. -/
example {X : Type u} [Zero X] [Add X] [IsAddZeroWord X] (a : X) :
    a + 0 = a := by
  exact IsAddZeroWord.add_zero a

/-- `rw` does not: the law has `Zero.zero`, the goal has `0`. -/
example {X : Type u} [Zero X] [Add X] [IsAddZeroWord X] (a b : X)
    (h : a = b) : a + 0 = b := by
  fail_if_success rw [IsAddZeroWord.add_zero]
  have h0 : a + 0 = a := IsAddZeroWord.add_zero a
  rw [h0]
  exact h

/-- Nor in the other direction: the law has `0`, the goal has
`Zero.zero`. -/
example {X : Type u} [Zero X] [Add X] [IsAddZero X] (a b : X)
    (h : a = b) : a + Zero.zero = b := by
  fail_if_success rw [IsAddZero.add_zero]
  have h0 : a + Zero.zero = a := IsAddZero.add_zero a
  rw [h0]
  exact h

-- ## A law stated for a general operation

/-- A binary operation on `X`. Repeated from `Operations.lean`, because a
sketch file cannot import another. -/
abbrev BinaryOperation (X : Type u) : Type u := X → X → X

/-- `e` is a right identity of the operation. -/
def BinaryOperation.IsRightIdentity {X : Type u} (op : BinaryOperation X)
    (e : X) : Prop :=
  ∀ a : X, op a e = a

/-- The addition of `X`: the binary operation written `+`. -/
def addition (X : Type u) [Add X] : BinaryOperation X :=
  fun a b => a + b

/-- `exact` accepts the general law for `a + 0 = a`. -/
example {X : Type u} [Zero X] [Add X] (a : X)
    (hid : (addition X).IsRightIdentity 0) : a + 0 = a := by
  exact hid a

/-- `rw` does not find the general law in a goal written with `+`. -/
example {X : Type u} [Zero X] [Add X] (a b : X)
    (hid : (addition X).IsRightIdentity 0) (h : a = b) : a + 0 = b := by
  fail_if_success rw [hid]
  have h0 : a + 0 = a := hid a
  rw [h0]
  exact h

-- ## Ways through

/-- Way 1 (preferred). Restate the law in the goal's spelling with `have`,
then rewrite with that. -/
example {X : Type u} [Zero X] [Add X] (a b : X)
    (hid : (addition X).IsRightIdentity 0) (h : a = b) : a + 0 = b := by
  have h0 : a + 0 = a := hid a
  rw [h0]
  exact h

/-- Way 2. Restate the goal in the law's spelling with `change`, then
rewrite. -/
example {X : Type u} [Zero X] [Add X] [IsAddZeroWord X] (a b : X)
    (h : a = b) : a + 0 = b := by
  change a + Zero.zero = b
  rw [IsAddZeroWord.add_zero]
  exact h

/-- Way 3. Use `exact` when the law closes the goal as it stands. -/
example {X : Type u} [Zero X] [Add X] (a : X)
    (hid : (addition X).IsRightIdentity 0) : a + 0 = a := by
  exact hid a

/-- Way 4. `erw` unfolds more than `rw`. -/
example {X : Type u} [Zero X] [Add X] [IsAddZeroWord X] (a b : X)
    (h : a = b) : a + 0 = b := by
  erw [IsAddZeroWord.add_zero]
  exact h

end AimSketch
