/-
Copyright (c) 2022 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll

Adapted from Mathlib/Tactic/NthRewrite.lean:
https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/NthRewrite.lean

Modifications (2026): import Lean directly instead of Mathlib.Init, use the
Aim.Common.Tactics namespace, and shorten the documentation. The macros retain
the upstream implementation. No Mathlib dependency is introduced.
The accompanying LICENSE applies to this adapted file.
-/
import Lean

/-!
# Proof convenience tactics

`nth_rewrite` and `nth_rw` select one or more occurrences, numbered from 1.
Both accept rewrite direction (`←`), configuration options, and locations (`at h`).
`nth_rw` also attempts reflexivity, like core Lean's `rw`.

`contrapositive` changes a goal `P → Q` to `¬ Q → ¬ P`, using classical
reasoning. `contrapositive at h` replaces `h : P → Q` with its contrapositive
constructively. Negations are kept literally (including double negations).
Introduce any outer quantified variables first. A hypothesis cannot be replaced
if the target or another hypothesis depends on its proof.

The contrapositive tactic is project-owned; only the rewriting macros above
are adapted from Mathlib.
-/

namespace Aim.Common.Tactics

open Lean Elab Tactic Meta Parser.Tactic

/-- Rewrite only the specified occurrences, numbered from 1. -/
macro "nth_rewrite" c:optConfig ppSpace nums:(num)+ s:rwRuleSeq loc:(location)? : tactic => do
  `(tactic| rewrite $[$(getConfigItems c)]* (occs := .pos [$[$nums],*]) $s:rwRuleSeq $(loc)?)

/-- Like `nth_rewrite`, also try closing the goal by reflexivity. -/
macro "nth_rw" c:optConfig ppSpace nums:(num)+ s:rwRuleSeq loc:(location)? : tactic => do
  `(tactic| rw $[$(getConfigItems c)]* (occs := .pos [$[$nums],*]) $s:rwRuleSeq $(loc)?)

private def contrapositiveParts (type : Expr) : MetaM (Expr × Expr) := do
  let type ← whnf (← instantiateMVars type)
  match type with
  | .forallE _ p q _ =>
    if q.hasLooseBVars then
      throwError "contrapositive expects a nondependent implication P → Q between propositions"
    unless (← isProp p) && (← isProp q) do
      throwError "contrapositive expects a nondependent implication P → Q between propositions"
    return (p, q)
  | _ =>
    throwError "contrapositive expects a nondependent implication P → Q between propositions"

/-- Change `P → Q` into `¬ Q → ¬ P`, at the goal or at one hypothesis.
No simplification of negations is performed. -/
syntax (name := contrapositive) "contrapositive" (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| contrapositive $[at $h]?) => withMainContext do
  let goal ← getMainGoal
  if let some h := h then
    let fvarId ← getFVarId h
    let decl ← fvarId.getDecl
    let (p, q) ← contrapositiveParts decl.type
    let proof ← withLocalDeclD `hnq (mkNot q) fun hnq =>
      withLocalDeclD `hp p fun hp =>
        mkLambdaFVars #[hnq, hp] (mkApp hnq (mkApp (mkFVar fvarId) hp))
    let (_, newGoal) ← goal.note decl.userName proof
    -- Clearing must succeed: silently retaining the original would not replace it.
    let newGoal ← newGoal.clear fvarId
    replaceMainGoal [newGoal]
  else
    let (p, q) ← contrapositiveParts (← goal.getType)
    let newGoal ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot q) (mkNot p))
    let proof ← withLocalDeclD `hp p fun hp => do
      let contradiction ← withLocalDeclD `hnq (mkNot q) fun hnq =>
        mkLambdaFVars #[hnq] (mkApp2 newGoal hnq hp)
      mkLambdaFVars #[hp] (← mkAppM ``Classical.byContradiction #[contradiction])
    goal.assign proof
    replaceMainGoal [newGoal.mvarId!]

end Aim.Common.Tactics
