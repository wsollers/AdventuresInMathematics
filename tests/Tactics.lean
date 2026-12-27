import Aim.Common.Common

-- The logical laws work without any set theory imports.
example (P Q : Prop) : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q := by
  DeMorgan -classical

example (P Q : Prop) : ¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q := by
  fail_if_success DeMorgan -classical
  DeMorgan

example (p : Nat → Prop) : (¬ ∃ x, p x) ↔ ∀ x, ¬ p x := by DeMorgan
example (p : Nat → Prop) : (¬ ∀ x, p x) ↔ ∃ x, ¬ p x := by DeMorgan

example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ (Q ∨ P) := by
  DeMorgan at *
  guard_hyp h : ¬ P ∧ ¬ Q
  guard_target = ¬ Q ∧ ¬ P
  exact ⟨h.2, h.1⟩

example (P : Prop) (h : ¬ P) : ¬ P := by
  fail_if_success DeMorgan at h
  fail_if_success DeMorgan
  exact h

-- Importing Common should make the tactics available without opening a namespace.
example (a b : Nat) (h : a = b) : a + a = b + a := by
  nth_rewrite 1 [h]
  rfl

example (a b : Nat) (h : a = b) : a + a + a = a + b + b := by
  nth_rw 2 3 [h]

-- Rewrite only the first occurrence in a hypothesis, preserving its RHS.
example (a b c : Nat) (hab : a = b) (h : c + b = b) : c + a = b := by
  nth_rewrite 1 [← hab] at h
  exact h

-- Each successive rule counts occurrences in the updated expression.
example (a b c : Nat) (hab : a = b) (hbc : b = c) : a + a = c + a := by
  nth_rw 1 [hab, hbc]

example (P Q : Prop) (h : ¬ Q → ¬ P) : P → Q := by
  contrapositive
  guard_target = ¬ Q → ¬ P
  exact h

example (P Q : Prop) (h : P → Q) : ¬ Q → ¬ P := by
  contrapositive at h
  guard_hyp h : ¬ Q → ¬ P
  exact h

-- Preserve literal double negations.
example (P Q : Prop) (h : ¬ P → Q) : ¬ P → Q := by
  contrapositive at h
  guard_hyp h : ¬ Q → ¬ ¬ P
  contrapositive
  exact h

-- Both double negations must be visible to push_neg without a change step.
example (P Q : Prop) (h : ¬ Q → ¬ P) : P → Q := by
  contrapositive at h
  push_neg at h
  exact h

-- Quantified statements work after introducing the quantified variable.
example (P Q : Nat → Prop) (h : ∀ n, ¬ Q n → ¬ P n) : ∀ n, P n → Q n := by
  fail_if_success contrapositive
  intro n
  contrapositive
  exact h n

-- Unsupported targets and hypotheses fail without changing the proof state.
example (P : Prop) (h : P) : P := by
  fail_if_success contrapositive
  fail_if_success contrapositive at h
  fail_if_success contrapositive at missing
  exact h

example : Nat → Nat := by
  fail_if_success contrapositive
  exact fun n => n

-- Replacing a proof that occurs in the target would leave a dependency behind.
example (P Q : Prop) (h : P → Q) : h = h := by
  fail_if_success contrapositive at h
  rfl

-- Only the focused goal is changed.
example (P Q : Prop) (h : ¬ Q → ¬ P) : (P → Q) ∧ True := by
  constructor
  · contrapositive
    exact h
  · trivial

-- `push_neg`: the logical rules, at the goal and at a hypothesis.
example (P : Prop) (h : P) : ¬ ¬ P := by
  push_neg
  guard_target = P
  exact h

example (P : Prop) (h : ¬ ¬ ¬ P) : ¬ P := by
  push_neg at h
  guard_hyp h : ¬ P
  exact h

example (P Q : Prop) (h : ¬ (P ∧ Q)) : P → ¬ Q := by
  push_neg at h
  guard_hyp h : P → ¬ Q
  exact h

example (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
  push_neg +distrib at h
  guard_hyp h : ¬ P ∨ ¬ Q
  exact h

example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ P ∧ ¬ Q := by
  push_neg at h
  guard_hyp h : ¬ P ∧ ¬ Q
  exact h

example (P Q : Prop) (h : ¬ (P → Q)) : P ∧ ¬ Q := by
  push_neg at h
  guard_hyp h : P ∧ ¬ Q
  exact h

example (P Q : Prop) (h : ¬ (P ↔ Q)) : (P ∧ ¬ Q) ∨ (¬ P ∧ Q) := by
  push_neg at h
  guard_hyp h : (P ∧ ¬ Q) ∨ (¬ P ∧ Q)
  exact h

-- Quantifiers swap, and the bound-variable names are kept.
example (p : Nat → Nat → Prop) (h : ¬ ∀ x, ∃ y, p x y) : ∃ x, ∀ y, ¬ p x y := by
  push_neg at h
  guard_hyp h : ∃ x, ∀ y, ¬ p x y
  exact h

example (p : Nat → Prop) (h : ∀ n, ¬ p n) : ¬ ∃ n, p n := by
  push_neg
  guard_target = ∀ n, ¬ p n
  exact h

-- A bounded quantifier: `∀ n, n > 0 → _` becomes `∃ n, n > 0 ∧ _`.
example (p : Nat → Prop) (h : ¬ ∀ n, n > 0 → p n) : ∃ n, n > 0 ∧ ¬ p n := by
  push_neg at h
  guard_hyp h : ∃ n, n > 0 ∧ ¬ p n
  exact h

-- Equality and its negation.
example (a b : Nat) (h : ¬ a = b) : a ≠ b := by
  fail_if_success push_neg
  exact h

example (a b : Nat) (h : ¬ a ≠ b) : a = b := by
  push_neg at h
  guard_hyp h : a = b
  exact h

example (P : Prop) (a b : Nat) (h : ¬ (P ∨ a = b)) : ¬ P ∧ a ≠ b := by
  push_neg at h
  guard_hyp h : ¬ P ∧ a ≠ b
  exact h

-- `at *` rewrites every hypothesis and the goal that it can.
example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ ¬ ¬ P := by
  push_neg at *
  guard_hyp h : ¬ P ∧ ¬ Q
  guard_target = ¬ P
  exact h.1

-- Nothing to push is an error, and the proof state is unchanged.
example (P : Prop) (h : ¬ P) : ¬ P := by
  fail_if_success push_neg
  fail_if_success push_neg at h
  exact h

-- No rule is built in for a relation: `¬ a ≤ b` on `Nat` is left alone here.
-- A tagged lemma supplies the rule. The project's own `not_le` and `not_lt`
-- are tagged in Aim/OrderTheory/Orders/TotalOrder.lean and tested in tests/Algebra.lean.
example (a b : Nat) (h : ¬ a ≤ b) : ¬ a ≤ b := by
  fail_if_success push_neg at h
  exact h

theorem Nat.test_not_le (a b : Nat) : ¬ a ≤ b ↔ b < a := by
  exact Nat.not_le

attribute [local push] Nat.test_not_le

example (a b : Nat) (h : ¬ a ≤ b) : b < a := by
  push_neg at h
  guard_hyp h : b < a
  exact h

example (h : ¬ ∀ a : Nat, ∃ b, a ≤ b) : ∃ a : Nat, ∀ b, b < a := by
  push_neg at h
  guard_hyp h : ∃ a : Nat, ∀ b, b < a
  exact h

-- `@[push]` refuses a lemma whose left-hand side is not a negation.
theorem Nat.test_not_a_negation (a : Nat) : a + 0 = a := by
  rfl

/-- error: `@[push]` expects an equation or equivalence whose left-hand side is a negation -/
#guard_msgs in
attribute [local push] Nat.test_not_a_negation
