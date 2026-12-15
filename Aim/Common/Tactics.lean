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

The `push_neg` tactic and the `@[push]` attribute are adapted from three
Mathlib files, each released under the Apache 2.0 license:

* Mathlib/Tactic/Push.lean
  Copyright (c) 2019 Patrick Massot. All rights reserved.
  Authors: Jovan Gerbscheid, Patrick Massot, Simon Hudon, Alice Laroche,
  Frédéric Dupuis, Jireh Loreaux
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/Push.lean
* Mathlib/Tactic/Push/Attr.lean
  Copyright (c) 2025 Jovan Gerbscheid. All rights reserved.
  Authors: Jovan Gerbscheid
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/Push/Attr.lean
* Mathlib/Util/AtLocation.lean
  Copyright (c) 2022 Mario Carneiro. All rights reserved.
  Authors: Mario Carneiro, Heather Macbeth
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Util/AtLocation.lean

Modifications (2026), from the Mathlib tag v4.32.1: import Lean only; keep
the negation case alone (no general `push c`, no `pull`, no `conv` form, no
discharger, no `#push` commands); move the logical rules that Mathlib adds
with `attribute [push]` into the built-in step, because an attribute cannot
be used in the file that declares it; make `@[push]` accept negation lemmas
only; and drop the unused simp-context parameter of the location helpers.
-/
import Lean

/-!
# Proof convenience tactics

`nth_rewrite` and `nth_rw` select one or more occurrences, numbered from 1.
Both accept rewrite direction (`←`), configuration options, and locations (`at h`).
`nth_rw` also attempts reflexivity, like core Lean's `rw`.

`push_neg` pushes negations inward, at the goal or `at h` or `at *`:
`¬ ∀ x, ∃ y, p x y` becomes `∃ x, ∀ y, ¬ p x y`, and bound-variable names are
kept. The logical rules are built in. A rule about a relation is added by
tagging its lemma: `attribute [push] not_le` makes `push_neg` turn `¬ a ≤ b`
into `b < a`. `push_neg +distrib` turns `¬ (p ∧ q)` into `¬ p ∨ ¬ q` in place
of `p → ¬ q`.

`contrapositive` changes a goal `P → Q` to `¬ Q → ¬ P`, using classical
reasoning. `contrapositive at h` replaces `h : P → Q` with its contrapositive
constructively. Negations are kept literally (including double negations).
Introduce any outer quantified variables first. A hypothesis cannot be replaced
if the target or another hypothesis depends on its proof.

`aim_sub_order` proves additive order shifts using the ordered-field rules in
`Aim.Algebra.Theorems.OrderedField.Subtraction.Rules`.

`aim_algebra` combines the elementary moves registered by the ordered-field
operation modules. Use `add_both_sides c at h`, `multiply_both_sides c at h`,
`cancel_add`, `cancel_mul`, or `cross_multiply` for an individual step.
The cancellation and fraction tactics also accept `at h`. Strict order
uses the sign of the factor, and cancelling in an equation requires it to
be nonzero.

The contrapositive and subtraction-order tactics are project-owned; the rewriting macros and
`push_neg` are adapted from Mathlib.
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

-- ## `push_neg`

universe u

-- The logical rules, as equations. `p` and `q` are propositions and `s` is a
-- predicate on `α`.

theorem not_not_eq (p : Prop) : (¬ ¬ p) = p := by
  exact propext Classical.not_not

theorem not_and_eq (p q : Prop) : (¬ (p ∧ q)) = (p → ¬ q) := by
  exact propext not_and

theorem not_and_or_eq (p q : Prop) : (¬ (p ∧ q)) = (¬ p ∨ ¬ q) := by
  exact propext Classical.not_and_iff_not_or_not

theorem not_or_eq (p q : Prop) : (¬ (p ∨ q)) = (¬ p ∧ ¬ q) := by
  exact propext not_or

theorem not_imp_eq (p q : Prop) : (¬ (p → q)) = (p ∧ ¬ q) := by
  exact propext Classical.not_imp

theorem not_iff_eq (p q : Prop) : (¬ (p ↔ q)) = ((p ∧ ¬ q) ∨ (¬ p ∧ q)) := by
  apply propext
  constructor
  · intro h
    by_cases hp : p
    · by_cases hq : q
      · exact absurd ⟨fun _ => hq, fun _ => hp⟩ h
      · exact Or.inl ⟨hp, hq⟩
    · by_cases hq : q
      · exact Or.inr ⟨hp, hq⟩
      · exact absurd ⟨fun hp' => absurd hp' hp, fun hq' => absurd hq' hq⟩ h
  · intro h hpq
    cases h with
    | inl h => exact h.2 (hpq.mp h.1)
    | inr h => exact h.1 (hpq.mpr h.2)

theorem not_forall_eq {α : Sort u} (s : α → Prop) : (¬ ∀ x, s x) = (∃ x, ¬ s x) := by
  exact propext Classical.not_forall

theorem not_exists_eq {α : Sort u} (s : α → Prop) : (¬ ∃ x, s x) = (∀ x, ¬ s x) := by
  exact propext not_exists

theorem not_eq_eq {α : Sort u} (a b : α) : (¬ a = b) = (a ≠ b) := by
  rfl

theorem not_ne_eq {α : Sort u} (a b : α) : (¬ a ≠ b) = (a = b) := by
  exact propext Classical.not_not

/-- The lemmas tagged `@[push]`, indexed by their left-hand sides. -/
initialize pushNegExt : SimpleScopedEnvExtension SimpTheorem (DiscrTree SimpTheorem) ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := fun d e => d.insertKeyValue e.keys e
  }

/-- Whether the left-hand side of the equation or equivalence `declName` is a
negation (the right-hand side, when `inv` is set). -/
private def isNegationLemma (declName : Name) (inv : Bool) : MetaM Bool := do
  let cinfo ← getConstInfo declName
  forallTelescope cinfo.type fun _ type => do
    let some (lhs, rhs) := type.eqOrIff? | return false
    let lhs := if inv then rhs else lhs
    return (← whnfR lhs).not?.isSome

/--
The `push` attribute tags a lemma that `push_neg` uses to remove a negation,
for example
```lean
@[push] theorem not_le : ¬ a ≤ b ↔ b < a
```
The lemma is an equation or an equivalence whose left-hand side is a negation.
To use the reverse direction of the lemma, write `@[push ←]`.

This is the negation case of Mathlib's `@[push]`.
-/
syntax (name := pushAttr) "push" (" ←" <|> " <-")? (ppSpace prio)? : attr

@[inherit_doc pushAttr]
initialize registerBuiltinAttribute {
  name := `pushAttr
  descr := "attribute for push_neg"
  add := fun declName stx kind => MetaM.run' do
    let inv := !stx[1].isNone
    let prio ← getAttrParamOptPrio stx[2]
    unless ← isNegationLemma declName inv do
      throwError "`@[push]` expects an equation or equivalence whose left-hand side is a negation"
    let #[thm] ← mkSimpTheoremFromConst declName (inv := inv) (prio := prio) |
      throwError "couldn't generate a simp theorem for `push_neg`"
    pushNegExt.add thm kind
}

/-- The configuration options for the `push_neg` tactic. -/
structure PushNegConfig where
  /-- If `true` (default `false`), rewrite `¬ (p ∧ q)` into `¬ p ∨ ¬ q` instead of `p → ¬ q`. -/
  distrib : Bool := false

/-- Function elaborating `PushNegConfig`. -/
declare_config_elab elabPushNegConfig PushNegConfig

/--
`pushNegBuiltin` rewrites `¬ e`, given `e`, by the logical rules.
- `¬ ¬ p` turns into `p`.
- `¬ (p ∧ q)` turns into `p → ¬ q` or `¬ p ∨ ¬ q`, depending on the `distrib` configuration.
- `¬ (p ∨ q)` turns into `¬ p ∧ ¬ q`, and `¬ (p → q)` into `p ∧ ¬ q`.
- `¬ (p ↔ q)` turns into `(p ∧ ¬ q) ∨ (¬ p ∧ q)`.
- `¬ ∀ a, p` turns into `∃ a, ¬ p` and `¬ ∃ a, p` into `∀ a, ¬ p`, where the
  binder name `a` is preserved.
- `¬ a = b` turns into `a ≠ b`, and `¬ a ≠ b` into `a = b`.
-/
private def pushNegBuiltin (cfg : PushNegConfig) : Simp.Simproc := fun e => do
  let e := (← instantiateMVars e).cleanupAnnotations
  match e with
  | .app (.const ``Not _) p =>
    -- `.visit`, because after a double negation is removed the result may
    -- itself be a negation to push.
    return Simp.Step.visit { expr := p, proof? := some (mkApp (.const ``not_not_eq []) p) }
  | .app (.app (.const ``And _) p) q =>
    if cfg.distrib then
      return mkSimpStep (mkOr (mkNot p) (mkNot q)) (mkApp2 (.const ``not_and_or_eq []) p q)
    else
      return mkSimpStep (.forallE `_ p (mkNot q) .default) (mkApp2 (.const ``not_and_eq []) p q)
  | .app (.app (.const ``Or _) p) q =>
    return mkSimpStep (mkAnd (mkNot p) (mkNot q)) (mkApp2 (.const ``not_or_eq []) p q)
  | .app (.app (.const ``Iff _) p) q =>
    return mkSimpStep (mkOr (mkAnd p (mkNot q)) (mkAnd (mkNot p) q))
      (mkApp2 (.const ``not_iff_eq []) p q)
  | .app (.app (.const ``Exists _) _) (.lam name ty body binfo) =>
    return mkSimpStep (.forallE name ty (mkNot body) binfo)
      (← mkAppM ``not_exists_eq #[.lam name ty body binfo])
  | .app (.app (.app (.const ``Eq _) _) a) b =>
    return mkSimpStep (← mkAppM ``Ne #[a, b]) (← mkAppM ``not_eq_eq #[a, b])
  | .app (.app (.app (.const ``Ne _) _) a) b =>
    return mkSimpStep (← mkEq a b) (← mkAppM ``not_ne_eq #[a, b])
  | .const ``True _ =>
    return mkSimpStep (.const ``False []) (.const ``not_true_eq_false [])
  | .const ``False _ =>
    return mkSimpStep (.const ``True []) (.const ``not_false_eq_true [])
  | .forallE name ty body binfo =>
    if (← isProp ty) && !body.hasLooseBVars then
      return mkSimpStep (mkAnd ty (mkNot body)) (mkApp2 (.const ``not_imp_eq []) ty body)
    else
      let body' : Expr := .lam name ty (mkNot body) binfo
      let body'' : Expr := .lam name ty body binfo
      return mkSimpStep (← mkAppM ``Exists #[body']) (← mkAppM ``not_forall_eq #[body''])
  | _ =>
    return Simp.Step.continue
where
  mkSimpStep (e : Expr) (pf : Expr) : Simp.Step :=
    Simp.Step.continue (some { expr := e, proof? := some pf })

/-- The `simp` configuration used in `push_neg`. -/
def pushNegSimpConfig : Simp.Config where
  zeta := false
  proj := false

/-- Try to rewrite a negation, first with a `@[push]` lemma, then by the logical rules. -/
def pushNegStep (cfg : PushNegConfig) : Simp.Simproc := fun e => do
  let e_whnf ← whnf e
  let some body := e_whnf.not? | return Simp.Step.continue
  let thms := pushNegExt.getState (← getEnv)
  if let some r ← Simp.rewrite? e thms {} "push_neg" false then
    -- We return `.visit r` instead of `.continue r`, because in the case of a triple negation,
    -- after rewriting `¬ ¬ ¬ p` into `¬ p`, we may want to rewrite `¬ p` again.
    return Simp.Step.visit r
  pushNegBuiltin cfg body

/-- Common entry point to the implementation of `push_neg`. -/
def pushNegCore (cfg : PushNegConfig) (tgt : Expr) : MetaM Simp.Result := do
  let ctx : Simp.Context ← Simp.mkContext pushNegSimpConfig
      (simpTheorems := #[])
      (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := { pre := pushNegStep cfg, post _ := return .continue }
  (·.1) <$> Simp.main tgt ctx (methods := methods)

/-- Use the procedure `m` to rewrite the provided goal. -/
private def pushNegAtTarget (m : Expr → MetaM Simp.Result) (goal : MVarId) :
    MetaM (Option MVarId) := do
  let tgt ← instantiateMVars (← goal.getType)
  let r ← m tgt
  -- we use expression equality here (rather than defeq) to be consistent with, e.g.,
  -- `applySimpResultToTarget`
  if tgt.cleanupAnnotations == r.expr.cleanupAnnotations then
    throwError "`push_neg` made no progress on the goal"
  if r.expr.isTrue then
    goal.assign (← mkOfEqTrue (← r.getProof))
    pure none
  else
    applySimpResultToTarget goal tgt r

/-- Use the procedure `m` to rewrite hypothesis `fvarId`. -/
private def pushNegAtLocalDecl (m : Expr → MetaM Simp.Result) (fvarId : FVarId) (goal : MVarId) :
    MetaM (Option MVarId) := do
  let ldecl ← fvarId.getDecl
  if ldecl.isImplementationDetail then
    throwError "Cannot run `push_neg` at `{Expr.fvar fvarId}`, it is an implementation detail"
  let tgt ← instantiateMVars (← fvarId.getType)
  let r ← m tgt
  if tgt.cleanupAnnotations == r.expr.cleanupAnnotations then
    throwError "`push_neg` made no progress at `{Expr.fvar fvarId}`"
  return (← applySimpResultToLocalDecl goal fvarId r false).map Prod.snd

/--
`push_neg` rewrites the goal by pushing negations deeper into an expression.
For instance, the goal `¬ ∀ x, ∃ y, x ≤ y` will be transformed by `push_neg` into
`∃ x, ∀ y, y < x`, once `not_le` is tagged `@[push]`. Binder names are preserved.

* `push_neg at l1 l2 ...` rewrites at the given locations.
* `push_neg at *` rewrites at each hypothesis and the goal.
* `push_neg +distrib` rewrites `¬ (p ∧ q)` into `¬ p ∨ ¬ q` (by default, the tactic rewrites it
  into `p → ¬ q` instead).

The tactic fails when it changes nothing. Mathlib now writes this tactic
`push Not`; this copy keeps the one spelling `push_neg`.
-/
elab (name := pushNeg) "push_neg" cfg:optConfig loc:(location)? : tactic => do
  let cfg ← elabPushNegConfig cfg
  let loc := (loc.map expandLocation).getD (.targets #[] true)
  withLocation loc
    (fun fvarId => liftMetaTactic1 (pushNegAtLocalDecl (pushNegCore cfg) fvarId))
    (liftMetaTactic1 (pushNegAtTarget (pushNegCore cfg)))
    fun _ => throwError "`push_neg` made no progress anywhere"

end Aim.Common.Tactics

namespace Aim

initialize aimRingExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_ring "Additive normalization for Aim."

initialize aimOrderCancelExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_order_cancel "Cancel common summands in inequalities."

initialize aimOrderSumExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_order_sum "Sort and cancel summands in endpoint differences."

initialize aimComparisonExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_comparison "Normalize negated order comparisons."

initialize aimAbsExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_abs_rule "Evaluate absolute values and prove their basic bounds."

initialize aimProductExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_product "Expand and sort products."

initialize aimFactorCancelExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_factor_cancel "Cancel a common factor using its sign or a nonzero proof."

initialize aimCrossExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_cross "Clear one fraction using its denominator hypothesis."

initialize aimFractionExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_fraction "Simplify field inverses and quotients."

/-- Close additive order shifts by comparing the differences of the endpoints. -/
macro "aim_sub_order" : tactic =>
  `(tactic| (
    repeat intro
    try (constructor <;> intro)
    all_goals
      try simp only [aim_ring] at *
      try simp only [aim_order_cancel] at *
      first
      | assumption
      | first
        | apply $(Lean.mkIdent `Aim.le_of_le_of_diff_eq) (by assumption)
        | apply $(Lean.mkIdent `Aim.lt_of_lt_of_diff_eq) (by assumption)
        simp only [aim_ring, aim_order_sum] <;> done))

-- The laws below are provided by the operation modules at the tactic call site.
macro "aim_side_condition" : tactic =>
  `(tactic| first
    | assumption
    | exact $(Lean.mkIdent `Aim.ne_of_lt) (by assumption)
    | exact Ne.symm ($(Lean.mkIdent `Aim.ne_of_lt) (by assumption))
    | exact $(Lean.mkIdent `Aim.le_of_lt) (by assumption)
    | fail "no matching sign or nonzero hypothesis")

/-- Add the given term to both sides of a hypothesis and simplify the sums. -/
macro "add_both_sides " c:term " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := $(Lean.mkIdent `Aim.add_le_add_right) $h $c
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add_right) $h $c
    | replace $h := congrArg (· + $c) $h
    | replace $h := fun e => $h (($(Lean.mkIdent `Aim.add_eq_add_iff_right) _ _ $c).mp e)
    try simp only [aim_ring] at $h:ident))

/-- Subtract a term from both sides and cancel additive inverses. -/
macro "subtract_both_sides " c:term " at " h:ident : tactic =>
  `(tactic| add_both_sides (- $c) at $h)

/-- Cancel a shared summand in the goal or in a hypothesis. -/
macro "cancel_add" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [ne_eq, aim_order_cancel] $[$loc]?)

/-- Multiply both sides of a hypothesis. The sign determines the order direction. -/
macro "multiply_both_sides " c:term " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := congrArg (· * $c) $h
    | replace $h := (($(Lean.mkIdent `Aim.mul_lt_mul_iff_of_pos_right)
        (show 0 < $c from by assumption)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.mul_lt_mul_iff_of_neg_right)
        (show $c < 0 from by assumption)).mpr $h)
    | replace $h := $(Lean.mkIdent `Aim.mul_le_mul_of_nonneg_right) $h
        (show 0 ≤ $c from by aim_side_condition)
    | replace $h := $(Lean.mkIdent `Aim.mul_le_mul_of_nonpos_right) $h
        (show $c ≤ 0 from by aim_side_condition)
    | replace $h := fun e => $h (($(Lean.mkIdent `Aim.mul_eq_mul_right_iff)
        (show $c ≠ 0 from by aim_side_condition)).mp e)
    try simp (disch := aim_side_condition) only [aim_fraction] at $h:ident))

/-- Divide both sides by a nonzero term, using its sign for a comparison. -/
macro "divide_both_sides " c:term " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := (($(Lean.mkIdent `Aim.div_same_eq_iff)
        (show $c ≠ 0 from by aim_side_condition)).mpr $h)
    | replace $h := fun e => $h (($(Lean.mkIdent `Aim.div_same_eq_iff)
        (show $c ≠ 0 from by aim_side_condition)).mp e)
    | replace $h := (($(Lean.mkIdent `Aim.div_same_lt_iff_pos)
        (show 0 < $c from by assumption)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.div_same_lt_iff_neg)
        (show $c < 0 from by assumption)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.div_same_le_iff_pos)
        (show 0 < $c from by assumption)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.div_same_le_iff_neg)
        (show $c < 0 from by assumption)).mpr $h)
    | fail "division needs a nonzero denominator for equality or a strict sign for order"
    try simp (disch := aim_side_condition) only [aim_fraction] at $h:ident))

/-- Cancel a common factor when its sign or a nonzero proof is available. -/
macro "cancel_mul" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := aim_side_condition) only [ne_eq, aim_factor_cancel] $[$loc]?)

/-- Clear fractions in a comparison with known denominator signs or nonzero proofs. -/
macro "cross_multiply" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := aim_side_condition) only [ne_eq, aim_cross] $[$loc]?)

register_label_attr aim_order_step

/-- Close a short order chain in either direction using the local hypotheses. -/
macro "aim_order" : tactic =>
  `(tactic| (
    (try simp only [aim_comparison] at *) <;> first
    | assumption
    | solve_by_elim (maxDepth := 4) only [*, Eq.symm, Ne.symm]
        using $(Lean.mkIdent `aim_order_step)))

/-- Simplify absolute values using the local sign hypotheses and elementary bounds. -/
macro "aim_abs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := aim_side_condition) only [aim_abs_rule] $[$loc]?)

initialize aimExpandExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `aim_expand "Distribute products over sums and differences."

/-- Distribute products over sums and differences in the goal or at a hypothesis. -/
macro "expand_products" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [aim_expand] $[$loc]?)

/-- Extract a common factor from two adjacent products. -/
macro "factor_common" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [← $(Lean.mkIdent `Aim.IsMulAdd.mul_add),
    ← $(Lean.mkIdent `Aim.IsAddMul.add_mul), ← $(Lean.mkIdent `Aim.mul_sub),
    ← $(Lean.mkIdent `Aim.sub_mul)] $[$loc]?)

/-- Solve elementary algebra by clearing fractions, cancelling and expanding. -/
macro "aim_algebra" : tactic =>
  `(tactic| (
    first
    | assumption
    | (try cross_multiply at *) <;>
      (try simp (disch := aim_side_condition) only
        [aim_abs_rule, aim_comparison, ne_eq, aim_order_cancel, aim_factor_cancel, aim_fraction] at *) <;>
      (try simp (disch := aim_side_condition) only
        [aim_ring, aim_order_sum, aim_fraction, aim_product] at *) <;>
      first | assumption | rfl | ac_rfl | exact Eq.symm (by assumption)
            | exact Ne.symm (by assumption) | aim_sub_order | aim_order
    | aim_sub_order))

/-- Replace a chosen expression by an algebraically equal expression. -/
macro "rewrite_expr " old:term " as " new:term loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    have heq : $old = $new := ?identity
    case identity => aim_algebra <;> done
    rw [heq] $[$loc]?
    all_goals clear heq))

open Lean Elab Tactic Meta in
/-- Preview one move on the current goal, then restore the proof and its messages. -/
private def previewArithmeticMove (move : TSyntax `tactic) (hyp? : Option Ident)
    (allowPartial : Bool) : TacticM (Option String) := do
  let saved ← Tactic.saveState
  try
    withoutRecover do
      let before ← withMainContext do
        if let some h := hyp? then (← getFVarId h).getType else getMainTarget
      evalTactic move
      let goals ← getUnsolvedGoals
      if goals.isEmpty then return some "This closes the goal."
      withMainContext do
        let after ← if let some h := hyp? then (← getFVarId h).getType else getMainTarget
        if ← isDefEq before after then return none
        if !allowPartial then
          evalTactic (← `(tactic| assumption))
          unless (← getUnsolvedGoals).isEmpty do return none
          return some "After this step, assumption closes the goal."
        let label := hyp?.map (fun h => s!"{h.getId} becomes") |>.getD "Next goal:"
        return some s!"{label} {← ppExpr after}"
  catch ex =>
    if ex.isInterrupt then throw ex
    return none
  finally saved.restore (restoreInfo := true)

open Lean Elab Tactic Meta in
private def arithmeticHelp (h? : Option Ident) : TacticM Unit := focus do
  withMainContext do
    let ref ← getRef
    let suggestAt := fun (target? : Option Ident) (move : TSyntax `tactic) (why : String) (partialOK : Bool) => do
      if let some result ← previewArithmeticMove move target? partialOK then
        Meta.Tactic.TryThis.addSuggestion ref move (header := why) (footer := m!"\n{result}")
        return true
      return false
    let suggest := suggestAt h?
    if let some h := h? then
      let type := (← instantiateMVars (← (← getFVarId h).getType)).consumeMData
      for (move, why) in #[
        (← `(tactic| cancel_add at $h:ident), "Cancel the common summand."),
        (← `(tactic| cancel_mul at $h:ident), "Cancel the common factor using its sign or nonzero proof."),
        (← `(tactic| cross_multiply at $h:ident), "Clear a denominator."),
        (← `(tactic| aim_abs at $h:ident), "Simplify the absolute value."),
        (← `(tactic| expand_products at $h:ident), "Distribute the product."),
        (← `(tactic| factor_common at $h:ident), "Factor out the common term.")] do
        if ← suggest move why false then return
      if ← suggest (← `(tactic| cross_multiply at $h:ident)) "Clear a denominator." true then return
      if [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains (type.getAppFn.constName?.getD .anonymous) then
        for side in #[type.getRevArg! 1, type.getRevArg! 0] do
          let side := side.consumeMData
          let op := side.getAppFn.constName?
          if ![some ``HAdd.hAdd, some ``HSub.hSub, some ``HMul.hMul].contains op then continue
          let term ← Meta.Tactic.TryThis.delabToRefinableSyntax (side.getRevArg! 0)
          let (move, why) ← match op with
            | some ``HAdd.hAdd => pure (← `(tactic| subtract_both_sides $term at $h), "Undo the addition on both sides.")
            | some ``HSub.hSub => pure (← `(tactic| add_both_sides $term at $h), "Undo the subtraction on both sides.")
            | _ => pure (← `(tactic| divide_both_sides $term at $h), "Divide both sides by the factor.")
          if ← suggest move why true then return
      logInfo "No checked move found on this hypothesis. For a factor or denominator, check whether its sign or nonzero proof is available."
    else
      for (move, why) in #[
        (← `(tactic| assumption), "The goal is already a hypothesis."),
        (← `(tactic| cancel_add), "Cancel the common summand."),
        (← `(tactic| cancel_mul), "Cancel the common factor."),
        (← `(tactic| aim_abs), "Use the absolute-value rules."),
        (← `(tactic| cross_multiply), "Clear the denominators."),
        (← `(tactic| expand_products), "Distribute the products."),
        (← `(tactic| factor_common), "Extract a common factor.")] do
        if ← suggest move why false then return
      let target ← instantiateMVars (← getMainTarget)
      if target.isAppOf ``Iff then
        if ← suggest (← `(tactic| constructor)) "Prove each direction of the equivalence." true then return
      if let .forallE binder domain _ _ := target then
        let base := if ← isProp domain then `h else if binder.isAnonymous then `x else binder
        let name := mkIdent ((← getLCtx).getUnusedName base)
        if ← suggest (← `(tactic| intro $name:ident)) "Introduce the next variable or hypothesis." true then return
      -- Prefer an explicit move on a visible hypothesis to a general solver.
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.userName.hasMacroScopes then continue
        unless ← isProp decl.type do continue
        let h := mkIdent decl.userName
        for (move, why) in #[
          (← `(tactic| cancel_add at $h:ident), "Cancel the common summand in the hypothesis."),
          (← `(tactic| cancel_mul at $h:ident), "Cancel the common factor in the hypothesis."),
          (← `(tactic| cross_multiply at $h:ident), "Clear the denominator in the hypothesis.")] do
          if ← suggestAt (some h) move why false then return
      for (move, why) in #[
        (← `(tactic| aim_sub_order), "Shift the additive terms across the comparison."),
        (← `(tactic| aim_order), "Join the order comparisons."),
        (← `(tactic| aim_algebra), "Normalize the algebraic expressions.")] do
        if ← suggest move why false then return
      logInfo "No checked arithmetic hint found. Use help? at h to explore a move on a hypothesis."

/-- Preview a checked arithmetic step for the current goal. -/
elab "help?" : tactic => arithmeticHelp none

/-- Preview a checked arithmetic step on a named hypothesis. -/
elab "help?" " at " h:ident : tactic => arithmeticHelp (some h)

end Aim
