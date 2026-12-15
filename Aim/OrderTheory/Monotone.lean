/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.OrderRelations

/-!
# Monotone and Antitone Functions

A function between two ordered types is monotone when it keeps the order:
a larger argument gives a value at least as large. It is antitone when it
turns the order round: a larger argument gives a value at most as large.

Both notions need only a relation `≤` on each of the two types. Nothing
assumes a law of order, and the two types may be different. A theorem that
needs a law of order says which one.

The function is a Lean function `f : X → Y`, defined on every element of
`X`. A sequence is the case where `X` is the type of its indices, so a
rising sequence of left endpoints is a monotone function and a falling
sequence of right endpoints is an antitone one.

Neither notion is strict: a constant function is both. The strict forms,
with `<` in place of `≤`, are not in this file.

`IsMonotoneOperator` in `Aim/Induction/GeneratedSet.lean` is the same
condition for a function from sets to sets, with `⊆` written out.

Statements are exercises for the learner.

Source: Davey and Priestley, *Introduction to Lattices and Order*, 1.34 (i),
where a monotone function is called an order-preserving map. The book has
no name for an antitone one; the name is Mathlib's.
-/

namespace Aim

universe u v

-- # Part 1. Definitions

/-- `f` is monotone: it keeps the order. If `a` is at most `b` then `f a` is
at most `f b`.

  Monotone f  :⟺  ∀ a b : X, a ≤ b → f a ≤ f b -/
def Monotone {X : Type u} {Y : Type v} [LE X] [LE Y] (f : X → Y) : Prop :=
  ∀ a b : X, a ≤ b → f a ≤ f b

/-- `f` is antitone: it turns the order round. If `a` is at most `b` then
`f b` is at most `f a`.

  Antitone f  :⟺  ∀ a b : X, a ≤ b → f b ≤ f a -/
def Antitone {X : Type u} {Y : Type v} [LE X] [LE Y] (f : X → Y) : Prop :=
  ∀ a b : X, a ≤ b → f b ≤ f a

-- # Part 2. Theorems

-- ## 1. The definitions, by name

/-- A function is monotone if and only if it keeps the order.

  ∀ f : X → Y,  Monotone f ↔ ∀ a b : X, a ≤ b → f a ≤ f b -/
lemma monotone_iff {X : Type u} {Y : Type v} [LE X] [LE Y]
  {f : X → Y} : Monotone f ↔ ∀ a b : X, a ≤ b → f a ≤ f b := by
  sorry

/-- A function is antitone if and only if it turns the order round.

  ∀ f : X → Y,  Antitone f ↔ ∀ a b : X, a ≤ b → f b ≤ f a -/
lemma antitone_iff {X : Type u} {Y : Type v} [LE X] [LE Y]
  {f : X → Y} : Antitone f ↔ ∀ a b : X, a ≤ b → f b ≤ f a := by
  sorry

end Aim
