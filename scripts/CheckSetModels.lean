import Aim
import Lean

/-! Run `lake env lean scripts/CheckSetModels.lean` after `lake build`.

A missing model parameter can cause Lean to insert the typed default when
it checks a declaration. Check types and bodies, including generated fields
and proofs, across the project imported by Aim. MetaSet deliberately fixes
the metalanguage representation independently of the object theory.
-/

open Lean

private def mentionsTypedSet (e : Expr) : Bool :=
  (e.find? fun term =>
    match term with
    | .const name _ => (``Aim.TypedSet).isPrefixOf name
    | _ => false).isSome

run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[index.toNat]!
    if mod.getRoot != `Aim then continue
    if (`Aim.SetTheory.Constructions.TypedSet).isPrefixOf mod then continue
    if name == ``Aim.MetaSet then continue
    if mentionsTypedSet info.type ||
        (info.value? (allowOpaque := true)).any mentionsTypedSet then
      logError m!"{mod} declaration {name} uses TypedSet directly. Check its SetModel parameters."
