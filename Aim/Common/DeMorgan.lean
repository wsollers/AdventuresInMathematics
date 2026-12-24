import Aim.Common.DeMorganRules

/-!
# De Morgan's laws

`DeMorgan` pushes negations, complements and set differences inwards.
Use `DeMorgan at h` on a hypothesis or `DeMorgan at *` throughout the context
and goal. Use `DeMorgan -classical` to restrict the rules to constructive laws.
Only rules available at the point of use are loaded. The rules do not affect
ordinary `simp`.
-/

namespace Aim
open Lean Meta Elab Tactic

private def deMorganContext (useClassical : Bool) : TacticM Simp.Context := do
  let env ← getEnv
  let current ← Term.getDeclName?
  let available := fun name => some name != current && env.contains name
  let names := deMorganConstructiveRules ++ (if useClassical then deMorganClassicalRules else [])
  let mut rules : SimpTheorems := {}
  for name in names do
    if available name then
      rules ← rules.addConst name (prio := deMorganRulePriority name)
  for (bridge, laws) in deMorganCollectionBridges do
    if available bridge && laws.any (fun law => names.contains law && !available law) then
      rules ← rules.addConst bridge
  Simp.mkContext { zeta := false, failIfUnchanged := false } #[rules] (← getSimpCongrTheorems)

-- The simplifier discards metavariables created while trying a rule. Record
-- missing premises so they can be created as goals outside that scope.
private def deMorganDischarge (outer : LocalContext) (missing : IO.Ref (Array Expr))
    (pending : Array Expr) : Simp.Discharge := fun type => do
  let type ← instantiateMVars type
  if let some h ← withDefault <| findLocalDeclWithType? type then
    return some (mkFVar h)
  for proof in pending do
    if ← isDefEq (← inferType proof) type then return some proof
  -- Do not let a bound variable escape into the caller's context.
  if !type.hasMVar && !type.hasAnyFVar (fun id => !outer.contains id) then
    missing.modify fun types => if types.contains type then types else types.push type
  return none

/-- Apply De Morgan's laws to the goal, at named hypotheses or at `*`.
Matching equalities and equivalences close by reflexivity. Any missing
nonemptiness assumption is left as a goal. -/
elab "DeMorgan" constructive:(" -classical")? loc:(Parser.Tactic.location)? : tactic => focus do
  let goal ← getMainGoal
  let outer := (← goal.getDecl).lctx
  let location := loc.map expandLocation |>.getD (.targets #[] true)
  let ctx ← deMorganContext constructive.isNone
  -- Collect only obligations that occur in the final proof, never those
  -- from a discarded rewrite. Keep the transformed goal first.
  let (_, fresh) ← collectFreshMVars do
    let saved ← saveState
    let missing ← IO.mkRef #[]
    let run := fun pending =>
      simpLocation ctx #[] (some (deMorganDischarge outer missing pending)) location
    let mut stats ← run #[]
    unless (← missing.get).isEmpty do
      saved.restore
      let pending ← goal.withContext do
        (← missing.get).mapM fun type => mkFreshExprSyntheticOpaqueMVar type
      stats ← run pending
    if stats.usedTheorems.size == 0 then
      throwError "DeMorgan found no applicable law at this location"
    return mkMVar goal
  let main ← getGoals
  unless (location matches .targets _ false) || main.isEmpty do
    evalTactic (← `(tactic| try rfl))
  appendGoals (fresh.toList.filter (!main.contains ·))

end Aim
