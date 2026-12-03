import Aim.Common.Common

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
