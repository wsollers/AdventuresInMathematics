/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Lean
import Aim.Common.DeMorgan

/-!
# The project's own tactics

Every tactic in this file is written for this project. Tactics adapted from
Mathlib are in `Aim/Common/Tactics.lean`, and only there.

This file and its De Morgan module depend only on Lean and hold no mathematics.
`DeMorgan` looks up available laws from the central list in `DeMorganRules.lean`.
The arithmetic tactics name lemmas declared later in
the `Rules.lean` files under `Aim/Algebra/Theorems/OrderedField/`. A tactic
works only in a file that imports the rules it names; the simp sets
(`aim_ring`, `aim_order_cancel` and the others) are filled there too.

`aim_sub_order` proves additive order shifts using the ordered-field rules in
`Aim.Algebra.Arithmetic.Subtraction.Rules`.

`aim_order` joins the comparisons in the context into a chain of any
length. A numeral such as `2` is known to be positive, and so nonzero, in
an ordered field (`Multiplication/NumeralRules.lean`).

`aim_algebra` combines the elementary moves registered by the ordered-field
operation modules. Use `add_both_sides c at h`, `multiply_both_sides c at h`,
`cancel_add`, `cancel_mul`, or `cross_multiply` for an individual step.
The cancellation and fraction tactics also accept `at h`. Strict order
uses the sign of the factor, and cancelling in an equation requires it to
be nonzero. The sign of a constant factor such as `1 / 2` or `-3 / 4` is
proved by `aim_sign`; `multiply_both_sides (-1) at h` negates both sides.

Two facts are combined by `add_inequalities h₁ h₂ at h` and
`subtract_inequalities h₁ h₂ at h` (comparisons; subtracting turns the
second one round: `a ≤ b` and `c ≤ d` give `a - d ≤ b - c`), and by
`add_equations h₁ h₂ at h` and `subtract_equations h₁ h₂ at h`. The result
goes into `h`, which may be one of the two or a new name.

`fold_sub` writes every `x + -y` as `x - y`, in the goal or `at h`. The
moves above leave sums of negatives; this puts the subtractions back.

`exact_comm h` closes the goal with `h` when the two differ only in the
order and grouping of their sums and products. `add_both_sides c at h`
adds on the right, so it leaves `b + c` where the goal may have `c + b`.

`contrapositive` changes a goal `P → Q` to `¬ Q → ¬ P`, using classical
reasoning. `contrapositive at h` replaces `h : P → Q` with its contrapositive
constructively. Negations are kept literally (including double negations).
Introduce any outer quantified variables first. A hypothesis cannot be replaced
if the target or another hypothesis depends on its proof. It needs no rules
file.

`help?` tries the moves on the goal, and `help? at h` on a hypothesis, and
suggests the first one that makes progress. It changes nothing itself. It
suggests a single step and never a solver (`aim_sub_order`, `aim_order`,
`aim_algebra`), because a solver is the whole proof. In a file that
imports no `Rules.lean` file it says that it has no moves there.
-/

namespace Aim

-- ## Logic: the contrapositive

open Lean Meta in
/-- The two sides `P` and `Q` of an implication `P → Q` between propositions. -/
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

open Lean Elab Tactic Meta in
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
    -- Inference gives the lambda type ¬ Q → P → False, hiding ¬ P from push_neg.
    let contraType ← mkArrow (mkNot q) (mkNot p)
    let (_, newGoal) ← goal.note decl.userName proof (some contraType)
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

open Lean in
/-- The summands of a sum, from left to right. -/
private partial def summands (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 then
    summands (e.getArg! 4) ++ summands (e.getArg! 5)
  else
    #[e]

open Lean Meta in
/-- Remove a term and its negative from a sum, wherever the two stand:
`a + (-b + (c + b))` becomes `a + c`. The other terms keep their order. -/
simproc_decl cancelOpposites (_ + _) := fun e => do
  unless e.isAppOfArity ``HAdd.hAdd 6 do return .continue
  let terms := summands e
  -- Find a term and, at another place, its negative.
  let mut pair? : Option (Nat × Nat) := none
  for i in [0:terms.size] do
    for j in [0:terms.size] do
      if pair?.isNone && i != j && terms[j]!.isAppOfArity ``Neg.neg 3
          && terms[j]!.appArg! == terms[i]! then
        pair? := some (i, j)
  let some (i, j) := pair? | return .continue
  let add := e.appFn!.appFn!
  let pairSum := mkApp2 add terms[i]! terms[j]!
  let mut rest : Array Expr := #[]
  for k in [0:terms.size] do
    if k != i && k != j then rest := rest.push terms[k]!
  try
    -- `cancel : x + -x = 0`.
    let cancel ← mkAppM `Aim.IsAddNegCancel.add_neg_cancel #[terms[i]!]
    let some (_, _, zero) := (← inferType cancel).eq? | return .continue
    if rest.isEmpty then
      let reorder ← mkFreshExprMVar (← mkEq e pairSum)
      AC.rewriteUnnormalizedRefl reorder.mvarId!
      return .visit { expr := zero, proof? := some (← mkEqTrans reorder cancel) }
    let restSum := rest.pop.foldr (fun term sum => mkApp2 add term sum) rest.back!
    -- `reorder : e = (x + -x) + rest`, true by associativity and commutativity.
    let reorder ← mkFreshExprMVar (← mkEq e (mkApp2 add pairSum restSum))
    AC.rewriteUnnormalizedRefl reorder.mvarId!
    let context ← withLocalDeclD `z (← inferType restSum) fun z =>
      mkLambdaFVars #[z] (mkApp2 add z restSum)
    -- `(x + -x) + rest = 0 + rest = rest`.
    let step ← mkCongrArg context cancel
    let dropZero ← mkAppM `Aim.zero_add #[restSum]
    let proof ← mkEqTrans (← mkEqTrans reorder step) dropZero
    return .visit { expr := restSum, proof? := some proof }
  catch _ => return .continue

/-- Prove an equation between two sums: cancel each term against its
negative, then compare the two sides up to the order of their terms. -/
macro "aim_sum_identity" : tactic =>
  `(tactic| first
    | (simp only [aim_ring, aim_order_sum]; done)
    | ((try simp only [aim_ring, cancelOpposites]); first | done | rfl | ac_rfl))

open Lean Elab Tactic Meta in
/-- Close a comparison that one hypothesis gives once terms are moved across
it. Every comparison in the context is tried, the newest first. -/
elab "aim_shift_from_hypothesis" : tactic => withMainContext do
  let le := mkIdent `Aim.le_of_le_of_diff_eq
  let lt := mkIdent `Aim.lt_of_lt_of_diff_eq
  let decls := (← getLCtx).foldl (fun found decl => found.push decl) #[]
  for decl in decls.reverse do
    if decl.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars decl.type)
    unless type.isAppOfArity ``LE.le 4 || type.isAppOfArity ``LT.lt 4 do continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| (first | apply $le $h | apply $lt $h) <;> aim_sum_identity))
      if (← getUnsolvedGoals).isEmpty then return
      saved.restore
    catch ex =>
      if ex.isInterrupt then throw ex
      saved.restore
  throwError "aim_sub_order: no hypothesis gives this comparison by moving terms across it"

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
      | aim_shift_from_hypothesis))

/-- Prove that `1` or a numeral from `2` upward is positive. -/
macro "aim_numeral_pos" : tactic =>
  `(tactic| first
    | exact $(Lean.mkIdent `Aim.ofNat_pos) _
    | exact $(Lean.mkIdent `Aim.zero_lt_one))

/-- Prove the sign of a constant: `0 < c` or `c < 0`, where `c` is built
from positive numerals, and from terms whose sign is a hypothesis, with
`-`, `/` and `⁻¹`. So `0 < 3 / 4`, `-3 / 4 < 0` and `-1 < 0` are proved.

Each step is one named lemma: `neg_neg_of_pos`, `neg_pos_of_neg`,
`div_pos`, `div_neg_of_neg_of_pos`, `div_neg_of_pos_of_neg`,
`div_pos_of_neg_of_neg`, `inv_pos_of_pos`. -/
syntax "aim_sign" : tactic

macro_rules
  | `(tactic| aim_sign) => `(tactic| first
    | assumption
    | aim_numeral_pos
    | (apply $(Lean.mkIdent `Aim.neg_neg_of_pos); aim_sign)
    | (apply $(Lean.mkIdent `Aim.neg_pos_of_neg); aim_sign)
    | (apply $(Lean.mkIdent `Aim.div_pos) <;> aim_sign)
    | (apply $(Lean.mkIdent `Aim.div_neg_of_neg_of_pos) <;> aim_sign)
    | (apply $(Lean.mkIdent `Aim.div_neg_of_pos_of_neg) <;> aim_sign)
    | (apply $(Lean.mkIdent `Aim.div_pos_of_neg_of_neg) <;> aim_sign)
    | (apply $(Lean.mkIdent `Aim.inv_pos_of_pos); aim_sign))

-- The laws below are provided by the operation modules at the tactic call site.
/-- Prove a sign or nonzero condition from a hypothesis, or for a constant
such as `2`, `-1`, `3 / 4` or `-3 / 4`. -/
macro "aim_side_condition" : tactic =>
  `(tactic| first
    | assumption
    | exact $(Lean.mkIdent `Aim.ne_of_lt) (by assumption)
    | exact Ne.symm ($(Lean.mkIdent `Aim.ne_of_lt) (by assumption))
    | exact $(Lean.mkIdent `Aim.le_of_lt) (by assumption)
    | aim_sign
    | exact $(Lean.mkIdent `Aim.ne_of_lt) (by aim_sign)
    | exact Ne.symm ($(Lean.mkIdent `Aim.ne_of_lt) (by aim_sign))
    | exact $(Lean.mkIdent `Aim.le_of_lt) (by aim_sign)
    | fail "no matching sign or nonzero hypothesis")

/-- Tidy a sum in the hypothesis `h`, after a move has added terms to it.

It cites its laws itself, so that it works also in a file that imports no
`Rules.lean`, where the rule set `aim_ring` is empty. In order:

* `IsSubEqAddNeg.sub_eq_add_neg`, so that a subtracted term `a - c` is
  read as `a + -c` and cancels against an added `c`;
* `neg_add_rev`, `neg_neg` and `neg_zero`, so that `-(a + b)` is read as
  `-b + -a`, `- -c` as `c` and `-0` as `0`;
* the cancelling of opposites;
* `IsZeroAdd.zero_add` and `IsAddZero.add_zero`, to remove `0 + x` and
  `x + 0`.

A law that the type does not have, or that the file does not import, is
passed over. -/
macro "aim_tidy_sum " h:ident : tactic =>
  `(tactic| (
    try simp only [$(Lean.mkIdent `Aim.IsSubEqAddNeg.sub_eq_add_neg):term] at $h:ident
    try simp only [$(Lean.mkIdent `Aim.neg_add_rev):term] at $h:ident
    try simp only [$(Lean.mkIdent `Aim.neg_neg):term] at $h:ident
    try simp only [$(Lean.mkIdent `Aim.neg_zero):term] at $h:ident
    try simp only [aim_ring, cancelOpposites] at $h:ident
    try simp only [$(Lean.mkIdent `Aim.IsZeroAdd.zero_add):term,
      $(Lean.mkIdent `Aim.IsAddZero.add_zero):term] at $h:ident))

/-- The step of `add_both_sides`, with Lean's own error when it fails. -/
macro "add_both_sides_step " c:term " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := $(Lean.mkIdent `Aim.add_le_add_left) $h $c
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add_left) $h $c
    | replace $h := congrArg (· + $c) $h
    | replace $h := fun e => $h (($(Lean.mkIdent `Aim.add_left_inj) $c).mp e)
    aim_tidy_sum $h))

open Lean Elab Tactic in
/-- Add the given term to both sides of a hypothesis and simplify the sums.

The sums are tidied by `aim_tidy_sum`: a subtracted term cancels against
the term added, and `0 + x` and `x + 0` are removed, also in a file that
imports no `Rules.lean`.

When nothing can be added it says why. In a type with no negation, such
as an `AddCancelCommMonoid`, a term `-a` does not exist; the message says
so and names the cancelling lemmas to use in its place. -/
elab "add_both_sides " c:term " at " h:ident : tactic => do
  let saved ← saveState
  try
    evalTactic (← `(tactic| add_both_sides_step $c at $h))
  catch ex =>
    if ex.isInterrupt then throw ex
    saved.restore
    -- Does the term to add mean anything here?
    let termAccepted ← try
        evalTactic (← `(tactic| have := $c))
        pure true
      catch _ => pure false
    saved.restore
    if termAccepted then
      throwError "add_both_sides: nothing was added. The hypothesis must be a comparison (≤ or <), an equation or a ≠, of a type with ordered addition, in a file that imports the addition lemmas."
    else
      let isNegation := match c with
        | `(-$_) => true
        | `((-$_)) => true
        | _ => false
      -- Some other fault in the term: Lean's own error says what.
      unless isNegation do
        evalTactic (← `(tactic| have := $c))
      throwError "add_both_sides: this type has no negation, so `{c}` does not exist and nothing can be subtracted.\nWhere the type has cancellation, cancel in its place: `le_of_add_le_add_left : c + a ≤ c + b → a ≤ b`, `le_of_add_le_add_right : a + c ≤ b + c → a ≤ b`, and the same two with `lt`.\nA side with no sum on it must first be written with a zero: `a` as `a + 0` by `IsAddZero.add_zero`, or as `0 + a` by `IsZeroAdd.zero_add`, read from right to left with `nth_rw`."

/-- Subtract a term from both sides and cancel additive inverses.

It adds `-c` to both sides, so the type must have a negation; where it
has none, the message of `add_both_sides` says so. -/
macro "subtract_both_sides " c:term " at " h:ident : tactic =>
  `(tactic| add_both_sides (- $c) at $h)

-- ## Two facts into one

/-- Add two comparisons, left sides together and right sides together:
from `h₁ : a ≤ b` and `h₂ : c ≤ d` it puts `a + c ≤ b + d` in `h`. Each
may be `≤` or `<`; the result is `<` when either is.

`h` may be one of the two, which is then replaced, or a new name. The
sums are tidied as by `add_both_sides`: opposites cancel and zeros go, so
`a < 0` and `b ≤ 0` give `a + b < 0`.

One named lemma does the step: `add_le_add`, `add_lt_add`,
`add_lt_add_of_lt_of_le` or `add_lt_add_of_le_of_lt`. -/
macro "add_inequalities " h₁:ident ppSpace h₂:ident " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := $(Lean.mkIdent `Aim.add_le_add) $h₁ $h₂
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add) $h₁ $h₂
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add_of_lt_of_le) $h₁ $h₂
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add_of_le_of_lt) $h₁ $h₂
    | fail "add_inequalities needs two comparisons, each ≤ or <. For two equations use add_equations."
    aim_tidy_sum $h))

/-- Subtract the second comparison from the first. The second one turns
round: from `h₁ : a ≤ b` and `h₂ : c ≤ d` it puts `a - d ≤ b - c` in `h`.
The least of the first minus the greatest of the second is below the
greatest of the first minus the least of the second. Each may be `≤` or
`<`; the result is `<` when either is.

It negates `h₂` by `neg_le_neg` or `neg_lt_neg`, which turns it round,
and then adds as `add_inequalities` does. So it works where
`Subtraction/Negation.lean` is imported. -/
macro "subtract_inequalities " h₁:ident ppSpace h₂:ident " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := $(Lean.mkIdent `Aim.add_le_add) $h₁
        ($(Lean.mkIdent `Aim.neg_le_neg) $h₂)
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add) $h₁
        ($(Lean.mkIdent `Aim.neg_lt_neg) $h₂)
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add_of_lt_of_le) $h₁
        ($(Lean.mkIdent `Aim.neg_le_neg) $h₂)
    | replace $h := $(Lean.mkIdent `Aim.add_lt_add_of_le_of_lt) $h₁
        ($(Lean.mkIdent `Aim.neg_lt_neg) $h₂)
    | fail "subtract_inequalities needs two comparisons, each ≤ or <, in a file that imports the negation lemmas. For two equations use subtract_equations."
    aim_tidy_sum $h
    -- Write `x + -y` back as `x - y`, as `fold_sub` does.
    try simp only [← $(Lean.mkIdent `Aim.IsSubEqAddNeg.sub_eq_add_neg):term] at $h:ident))

/-- Add two equations, left sides together and right sides together: from
`h₁ : a = b` and `h₂ : c = d` it puts `a + c = b + d` in `h`. Opposites
cancel and zeros go, so `x + y = c` and `x - y = d` give `x + x = c + d`.

It needs only `+` on the type; the tidy uses the laws the type has. -/
macro "add_equations " h₁:ident ppSpace h₂:ident " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := congr (congrArg (fun x y => x + y) ($h₁ : _ = _)) ($h₂ : _ = _)
    | fail "add_equations needs two equations. For two comparisons use add_inequalities."
    try dsimp only at $h:ident
    aim_tidy_sum $h))

/-- Subtract the second equation from the first, side by side: from
`h₁ : a = b` and `h₂ : c = d` it puts `a - c = b - d` in `h`. Nothing
turns round, unlike `subtract_inequalities`. Opposites cancel and zeros
go, so `x + y = c` and `x - y = d` give `y + y = c - d`. -/
macro "subtract_equations " h₁:ident ppSpace h₂:ident " at " h:ident : tactic =>
  `(tactic| (
    first
    | replace $h := congr (congrArg (fun x y => x - y) ($h₁ : _ = _)) ($h₂ : _ = _)
    | fail "subtract_equations needs two equations. For two comparisons use subtract_inequalities."
    try dsimp only at $h:ident
    aim_tidy_sum $h
    -- Write `x + -y` back as `x - y`, as `fold_sub` does.
    try simp only [← $(Lean.mkIdent `Aim.IsSubEqAddNeg.sub_eq_add_neg):term] at $h:ident))

open Lean Elab Tactic Meta in
/-- If one side of the comparison or equation `h` is a single term that is
also a summand of the other side, write `h` with that term last on both
sides and a zero beside the bare one: `a ≤ a + b` becomes `0 + a ≤ b + a`.
Then the cancelling rules, which need a sum on both sides, apply. -/
private def exposeBareSide (h : TSyntax `ident) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let type := (← instantiateMVars decl.type).consumeMData
  let isLE := type.isAppOfArity ``LE.le 4
  let isLT := type.isAppOfArity ``LT.lt 4
  let some (lhs, rhs) :=
    (if isLE || isLT then some (type.getArg! 2, type.getArg! 3)
    else if type.isAppOfArity ``Eq 3 then some (type.getArg! 1, type.getArg! 2)
    else none) | return
  let ls := summands lhs
  let rs := summands rhs
  -- The bare side, the summands of the other side, and which side is bare.
  let (bare, others, bareOnLeft) ←
    if ls.size == 1 && rs.size > 1 && rs.contains ls[0]! then pure (ls[0]!, rs, true)
    else if rs.size == 1 && ls.size > 1 && ls.contains rs[0]! then pure (rs[0]!, ls, false)
    else return
  let some i := others.findIdx? (· == bare) | return
  let rest := others.extract 0 i ++ others.extract (i + 1) others.size
  let term ← Term.exprToSyntax bare
  let mut restSum ← Term.exprToSyntax rest[0]!
  for k in [1:rest.size] do
    restSum ← `($restSum + $(← Term.exprToSyntax rest[k]!))
  let withZero ← `(0 + $term)
  let withRest ← `($restSum + $term)
  let (l, r) := if bareOnLeft then (withZero, withRest) else (withRest, withZero)
  let newType ← if isLE then `($l ≤ $r) else if isLT then `($l < $r) else `($l = $r)
  evalTactic (← `(tactic|
    replace $h : $newType := by
      rw [$(mkIdent `Aim.IsZeroAdd.zero_add):term]
      first
      | exact $h
      | (ac_nf at $h:ident ⊢
         all_goals exact $h)))

open Lean Elab Tactic in
/-- Cancel a term that stands on both sides of a comparison or an equation,
in the goal or `at h`: `a + c ≤ a + b` becomes `c ≤ b`.

`at h`, a side that is the bare term counts as that term plus zero:
`a ≤ a + b` becomes `0 ≤ b`, and `b + a < a` becomes `b < 0`.

It uses the rules tagged `aim_order_cancel`. In a file that imports no
`Rules.lean` it cites the four lemmas of `Arithmetic/Addition/Order.lean` itself:
`add_le_add_iff_left`, `add_le_add_iff_right`, `add_lt_add_iff_left`,
`add_lt_add_iff_right`. Cancelling needs no negation, so it works in an
`AddCancelCommMonoid`, where nothing can be subtracted. -/
elab "cancel_add" loc:(Lean.Parser.Tactic.location)? : tactic => do
  if let some l := loc then
    match l with
    | `(Lean.Parser.Tactic.location| at $h:ident) =>
      try exposeBareSide h catch ex => if ex.isInterrupt then throw ex
    | _ => pure ()
  evalTactic (← `(tactic| first
    | simp only [ne_eq, aim_order_cancel] $[$loc]?
    | simp only [ne_eq,
        $(mkIdent `Aim.add_le_add_iff_left):term, $(mkIdent `Aim.add_le_add_iff_right):term,
        $(mkIdent `Aim.add_lt_add_iff_left):term, $(mkIdent `Aim.add_lt_add_iff_right):term] $[$loc]?
    | fail "cancel_add: nothing was cancelled. It cancels a term that stands on both sides of a comparison, or of an equation where Addition/Rules.lean is imported."))

/-- Write every `x + -y` as `x - y`, in the goal or in a hypothesis.

It cites one law, `IsSubEqAddNeg.sub_eq_add_neg : a - b = a + -b`, read
from right to left. For one place only, use
`nth_rw n [← IsSubEqAddNeg.sub_eq_add_neg] at h`. -/
macro "fold_sub" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only
    [← $(Lean.mkIdent `Aim.IsSubEqAddNeg.sub_eq_add_neg):term] $[$loc]?)

/-- Close the goal with the hypothesis `h` when the two differ only in the
order and the grouping of their sums and products, as `b + a ≤ c` and
`a + b ≤ c` do. A subtraction `x - y` is read as `x + -y`.

It reorders with the type's own commutative and associative laws, so in a
structure where `+` does not commute it refuses. It does not turn a
comparison round and does not move a term across. -/
macro "exact_comm " h:ident : tactic =>
  `(tactic| first
    | exact $h
    | (try simp only
        [$(Lean.mkIdent `Aim.IsSubEqAddNeg.sub_eq_add_neg):term] at $h:ident ⊢
       ac_nf at $h:ident ⊢
       all_goals exact $h))

open Lean Elab Term Meta in
/-- `side_type_of% h c` is `c`, read in the type of the two sides of the
comparison `h`. Without it a numeral such as `2` in a side condition
`2 ≠ 0` is read as a natural number, and not in the field. -/
elab "side_type_of% " h:ident c:term:max : term => do
  let type := (← instantiateMVars (← inferType (← elabTerm h none))).consumeMData
  let type := if type.isAppOfArity ``Not 1 then type.appArg!.consumeMData else type
  let comparisons := [``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt]
  if comparisons.any type.isAppOf && type.getAppNumArgs ≥ 3 then
    elabTermEnsuringType c (some (type.getArg! 0))
  else
    elabTerm c none

/-- Multiply both sides of a hypothesis. The sign determines the order direction.

The factor may be a constant such as `2`, `1 / 2`, `-3 / 4`: its sign is
proved by `aim_sign`, and a negative factor turns the comparison round.

`multiply_both_sides (-1) at h` negates both sides: `a ≤ b` becomes
`-b ≤ -a`, by `neg_le_neg` or `neg_lt_neg`. It needs no `*`, so it also
works in an ordered additive group. -/
macro "multiply_both_sides " c:term " at " h:ident : tactic => do
  let isNegOne := match c with
    | `(-1) => true
    | `((-1)) => true
    | _ => false
  if isNegOne then
    return ← `(tactic| first
      | replace $h := $(Lean.mkIdent `Aim.neg_le_neg) $h
      | replace $h := $(Lean.mkIdent `Aim.neg_lt_neg) $h
      | replace $h := congrArg Neg.neg $h
      | fail "multiplying by -1 needs a comparison or an equation")
  let c ← `((side_type_of% $h ($c)))
  `(tactic| (
    first
    | replace $h := congrArg (· * $c) $h
    | replace $h := (($(Lean.mkIdent `Aim.mul_lt_mul_iff_of_pos_right)
        (show 0 < $c from by aim_side_condition)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.mul_lt_mul_right_of_neg)
        (show $c < 0 from by aim_side_condition)).mpr $h)
    | replace $h := $(Lean.mkIdent `Aim.mul_le_mul_of_nonneg_right) $h
        (show 0 ≤ $c from by aim_side_condition)
    | replace $h := $(Lean.mkIdent `Aim.mul_le_mul_of_nonpos_right) $h
        (show $c ≤ 0 from by aim_side_condition)
    | replace $h := fun e => $h (($(Lean.mkIdent `Aim.mul_left_inj')
        (show $c ≠ 0 from by aim_side_condition)).mp e)
    try simp (disch := aim_side_condition) only [aim_fraction] at $h:ident))

/-- Divide both sides by a nonzero term, using its sign for a comparison. -/
macro "divide_both_sides " c:term " at " h:ident : tactic => do
  let c ← `((side_type_of% $h ($c)))
  `(tactic| (
    first
    | replace $h := (($(Lean.mkIdent `Aim.div_left_inj')
        (show $c ≠ 0 from by aim_side_condition)).mpr $h)
    | replace $h := fun e => $h (($(Lean.mkIdent `Aim.div_left_inj')
        (show $c ≠ 0 from by aim_side_condition)).mp e)
    | replace $h := (($(Lean.mkIdent `Aim.div_lt_div_iff_of_pos_right)
        (show 0 < $c from by aim_side_condition)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.div_lt_div_right_of_neg)
        (show $c < 0 from by aim_side_condition)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.div_le_div_iff_of_pos_right)
        (show 0 < $c from by aim_side_condition)).mpr $h)
    | replace $h := (($(Lean.mkIdent `Aim.div_le_div_right_of_neg)
        (show $c < 0 from by aim_side_condition)).mpr $h)
    | fail "division needs a nonzero denominator for equality or a strict sign for order"
    try simp (disch := aim_side_condition) only [aim_fraction] at $h:ident))

/-- Cancel a common factor when its sign or a nonzero proof is available. -/
macro "cancel_mul" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := aim_side_condition) only [ne_eq, aim_factor_cancel] $[$loc]?)

/-- Clear fractions in a comparison with known denominator signs or nonzero proofs. -/
macro "cross_multiply" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := aim_side_condition) only [ne_eq, aim_cross] $[$loc]?)

register_label_attr aim_order_step

open Lean in
/-- A comparison `lhs ≤ rhs`, or `lhs < rhs` when `strict`, with its proof. -/
private structure OrderStep where
  lhs : Expr
  rhs : Expr
  strict : Bool
  proof : Expr

open Lean Meta in
/-- Read `type` as a comparison. `a ≥ b` and `a > b` are read as `b ≤ a`
and `b < a`. -/
private def orderStep? (proof type : Expr) : MetaM (Option OrderStep) := do
  let type ← whnfR (← instantiateMVars type)
  if type.isAppOfArity ``LE.le 4 then
    return some { lhs := type.getArg! 2, rhs := type.getArg! 3, strict := false, proof }
  if type.isAppOfArity ``LT.lt 4 then
    return some { lhs := type.getArg! 2, rhs := type.getArg! 3, strict := true, proof }
  return none

open Lean Meta in
/-- Join comparisons end to end into a proof of `source ≤ target`, or of
`source < target` when `needStrict`. The search goes outward from `source`
one comparison at a time and visits each term at most twice, so a long
chain costs no more than a short one. -/
private def orderChain? (steps : Array OrderStep) (source target : Expr)
    (needStrict : Bool) : MetaM (Option Expr) := do
  -- Each entry: a term reached from `source`, whether a strict comparison
  -- was used on the way, and the proof (none at `source` itself).
  let mut reached : Array (Expr × Bool × Option Expr) := #[(source, false, none)]
  let mut next := 0
  while next < reached.size do
    let (term, strict, proof?) := reached[next]!
    next := next + 1
    if term == target && (strict || !needStrict) then
      match proof? with
      | none => return some (← mkAppM `Aim.le_refl #[term])
      | some proof =>
        if strict && !needStrict then return some (← mkAppM `Aim.le_of_lt #[proof])
        return some proof
    for step in steps do
      unless step.lhs == term do continue
      let strictNow := strict || step.strict
      -- A term already reached strictly, or as weakly as now, gains nothing.
      if reached.any (fun (seen, seenStrict, _) => seen == step.rhs && (seenStrict || !strictNow)) then
        continue
      let proofNow ← match proof? with
        | none => pure step.proof
        | some proof =>
          let join := match strict, step.strict with
            | false, false => `Aim.le_trans
            | false, true => `Aim.lt_of_le_of_lt
            | true, false => `Aim.lt_of_lt_of_le
            | true, true => `Aim.lt_trans
          mkAppM join #[proof, step.proof]
      reached := reached.push (step.rhs, strictNow, some proofNow)
  return none

open Lean Elab Tactic Meta in
/-- Close `a ≤ b`, `a < b`, `a = b` or `a ≠ b` by joining the comparisons
in the context into a chain of any length. -/
elab "aim_order_chain" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut steps : Array OrderStep := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some step ← orderStep? decl.toExpr decl.type then steps := steps.push step
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let mut proof? : Option Expr := none
  if target.isAppOfArity ``Eq 3 then
    -- `a = b` from a chain each way.
    let a := target.getArg! 1
    let b := target.getArg! 2
    if let some there ← orderChain? steps a b false then
      if let some back ← orderChain? steps b a false then
        proof? := some (← mkAppM `Aim.le_antisymm #[there, back])
  else if target.isAppOfArity ``Ne 3 then
    -- `a ≠ b` from a strict chain in either direction.
    let a := target.getArg! 1
    let b := target.getArg! 2
    if let some there ← orderChain? steps a b true then
      proof? := some (← mkAppM `Aim.ne_of_lt #[there])
    else if let some back ← orderChain? steps b a true then
      proof? := some (← mkAppM ``Ne.symm #[← mkAppM `Aim.ne_of_lt #[back]])
  else if let some wanted ← orderStep? (mkMVar goal) target then
    proof? ← orderChain? steps wanted.lhs wanted.rhs wanted.strict
  let some proof := proof?
    | throwError "aim_order: the comparisons in the context do not join into a chain for this goal"
  unless ← isDefEq (← goal.getType) (← inferType proof) do
    throwError "aim_order: the chain found does not match the goal"
  goal.assign proof
  replaceMainGoal []

/-- Close an order chain of any length, in either direction, using the
local hypotheses. -/
macro "aim_order" : tactic =>
  `(tactic| (
    (try simp only [aim_comparison] at *) <;> first
    | assumption
    | aim_order_chain
    | solve_by_elim (maxDepth := 4) only [*, Eq.symm, Ne.symm]
        using $(Lean.mkIdent `aim_order_step)
    | fail "aim_order: the hypotheses do not give this comparison"))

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
      -- Expose neighbouring factors before product normalization rewrites division.
      (try simp (disch := aim_side_condition) only
        [aim_expand, aim_fraction, ← $(Lean.mkIdent `Aim.IsMulAssoc.mul_assoc)] at *) <;>
      (try simp (disch := aim_side_condition) only
        [aim_ring, aim_order_sum, aim_fraction, aim_product, cancelOpposites] at *) <;>
      first | assumption | rfl | ac_rfl | exact Eq.symm (by assumption)
            | exact Ne.symm (by assumption) | aim_sub_order | aim_order
    | aim_sub_order
    | fail "aim_algebra: not proved by clearing fractions, cancelling and expanding"))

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

open Lean Meta in
/-- Whether the file has any of the rules the moves use. The rule sets are
filled in the `Rules.lean` files, so in a file that imports none of them
no arithmetic move can succeed. -/
private def rulesInReach : MetaM Bool := do
  for ext in [aimRingExt, aimOrderCancelExt, aimAbsExt, aimProductExt,
      aimFactorCancelExt, aimCrossExt, aimFractionExt, aimExpandExt] do
    unless (← ext.getTheorems).lemmaNames.isEmpty do return true
  return false

private def noRulesMessage : String :=
  "help? has no arithmetic moves in this file: it imports none of the Rules.lean files that supply them."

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
      unless ← rulesInReach do
        logInfo noRulesMessage
        return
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
      -- The solvers (`aim_sub_order`, `aim_order`, `aim_algebra`) are not
      -- offered: a hint is one step, and a solver is the whole proof.
      unless ← rulesInReach do
        logInfo noRulesMessage
        return
      logInfo "No checked arithmetic hint found. Use help? at h to explore a move on a hypothesis."

/-- Preview a checked arithmetic step for the current goal. -/
elab "help?" : tactic => arithmeticHelp none

/-- Preview a checked arithmetic step on a named hypothesis. -/
elab "help?" " at " h:ident : tactic => arithmeticHelp (some h)

/-! ## Which laws a proof rests on

`#laws name` walks the proof of `name` down through the project's own
lemmas and instances and lists the laws it reaches. A law is a field of a
class that states a proposition, such as `IsAddComm.add_comm`. A move
tidies with `add_comm` and `add_assoc` without saying so; this shows them.

It also lists the open proofs it passed through: each lemma on the way
whose own proof contains `sorry`. -/

open Lean Meta in
/-- Is `c` a law: a field of a class that states a proposition, and not
the link from a class to one of its parents? -/
private def isLawField (env : Environment) (c : Name) : MetaM Bool := do
  unless env.isProjectionFn c do return false
  unless isClass env c.getPrefix do return false
  let some info := env.find? c | return false
  forallTelescope info.type fun _ body => do
    if let .const parent _ := body.getAppFn then
      if isClass env parent then return false
    return (← inferType body).isProp

open Lean in
/-- Is `c` declared in this project, or in the file being checked? -/
private def isProjectConstant (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some index => (env.header.moduleNames[index.toNat]!).getRoot == `Aim

/-- What `#laws` has found so far. -/
private structure LawSearch where
  seen : Lean.NameSet := {}
  laws : Lean.NameSet := {}
  openProofs : Lean.NameSet := {}

open Lean Meta in
/-- Collect the laws under `n`, and the open proofs passed on the way. -/
private partial def collectLaws (env : Environment) (n : Name) :
    StateT LawSearch MetaM Unit := do
  if (← get).seen.contains n then return
  modify fun search => { search with seen := search.seen.insert n }
  let some info := env.find? n | return
  let some value := info.value? (allowOpaque := true) | return
  for c in value.getUsedConstants do
    if c == ``sorryAx then
      modify fun search => { search with openProofs := search.openProofs.insert n }
    else if ← isLawField env c then
      modify fun search => { search with laws := search.laws.insert c }
    else if isProjectConstant env c then
      collectLaws env c

open Lean in
/-- A name as the user wrote it, without `Aim.` in front. -/
private def shortName (n : Name) : String :=
  let user := (privateToUserName? n).getD n
  (user.replacePrefix `Aim Name.anonymous).toString

open Lean Elab Command in
/-- `#laws name` lists the laws that the proof of `name` rests on, and the
open proofs under it. Several names may be given. -/
elab "#laws " names:ident+ : command => do
  let env ← getEnv
  for name in names do
    let n ← liftCoreM <| realizeGlobalConstNoOverload name
    let (_, search) ← liftTermElabM <| (collectLaws env n).run {}
    let laws := (search.laws.toList.map shortName).toArray.qsort (· < ·)
    let openProofs := (search.openProofs.toList.map shortName).toArray.qsort (· < ·)
    let lawLines := String.join (laws.toList.map fun law => s!"\n  {law}")
    let openLine :=
      if openProofs.isEmpty then "\nNo open proof under it."
      else s!"\nOpen proofs under it: {", ".intercalate openProofs.toList}"
    logInfoAt name m!"{shortName n} rests on {laws.size} laws:{lawLines}{openLine}"

end Aim
