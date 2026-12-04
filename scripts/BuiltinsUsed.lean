/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim
import Lean

/-!
# Built-in declarations the project's proofs depend on

Run by `scripts/check_builtins.py` after a successful build:

    lake env lean scripts/BuiltinsUsed.lean

with the output path in the environment variable `AIM_BUILTINS_OUT`. It loads
the compiled project and writes one JSON object per line:

* `{"decl", "module", "from", "to", "uses"}` for each declaration of the
  project that has a place in a source file: the lines it occupies, and the
  declarations of Lean's core library (`Init`) that its statement and its
  compiled proof or definition refer to;
* `{"core", "kind", "sig"}` for each such core declaration: its kind and its
  statement as Lean prints it;
* `{"tactics"}` once: the words a tactic can begin with.

This file is a tool, not part of the mathematics. It imports `Lean` and it is
not imported by any file of the project.
-/

open Lean Meta

namespace AimBuiltins

/-- Last components of the helper declarations Lean generates beside an
inductive type or a definition. -/
def generated : List String :=
  ["noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType",
   "sizeOf_spec", "brecOn", "below", "binductionOn", "congr_simp", "induct_unfolding",
   "fun_cases_unfolding"]

def generatedComponent (component : String) : Bool :=
  generated.contains component || component.startsWith "match_" ||
    component.startsWith "proof_" || component.startsWith "congr_eq_" ||
    component.startsWith "_" || ((Name.mkSimple component).toString).startsWith "«"

/-- Names a user never writes. -/
def hidden (env : Environment) (name : Name) : Bool :=
  name.isInternalDetail || name.hasMacroScopes ||
    isNoConfusion env name || isMatcherCore env name || name.isInternal ||
    name.components.any fun c => generatedComponent (c.toString (escape := false))

def kindOf (env : Environment) (name : Name) (info : ConstantInfo) : String :=
  match info with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "primitive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ =>
    if isClass env name then "class"
    else if isStructure env name then "structure"
    else "inductive"
  | .defnInfo _ =>
    if isInstanceCore env name then "instance"
    else if env.isProjectionFn name then "structure field"
    else "def"

def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun index => env.header.moduleNames[index.toNat]!

def run (out : System.FilePath) : MetaM Unit := do
  let env ← getEnv
  let handle ← IO.FS.Handle.mk out .write
  let mut core : NameSet := {}
  for (name, info) in env.constants.map₁.toList do
    let some module := moduleOf env name | continue
    if module.getRoot != `Aim then continue
    if hidden env name then continue
    let some ranges ← findDeclarationRanges? name | continue
    let mut uses : Array String := #[]
    for used in info.getUsedConstantsAsSet do
      let some usedModule := moduleOf env used | continue
      if usedModule.getRoot != `Init || hidden env used then continue
      uses := uses.push used.toString
      core := core.insert used
    handle.putStrLn (Json.compress (Json.mkObj [
      ("decl", name.toString), ("module", module.toString),
      ("from", ranges.range.pos.line), ("to", ranges.range.endPos.line),
      ("uses", toJson uses)]))
  for name in core do
    let some info := env.find? name | continue
    let signature ← try
        pure ((← PrettyPrinter.ppSignature name).fmt.pretty 100)
      catch _ => pure name.toString
    handle.putStrLn (Json.compress (Json.mkObj [
      ("core", name.toString), ("kind", kindOf env name info), ("sig", signature)]))
  let categories := (Parser.parserExtension.getState env).categories
  let some tactic := categories.find? `tactic | throwError "no tactic category"
  let words := tactic.tables.leadingTable.foldl (fun acc token _ => acc.push token.toString) (#[] : Array String)
  handle.putStrLn (Json.compress (Json.mkObj [("tactics", toJson words)]))
  handle.flush

end AimBuiltins

set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let some out ← IO.getEnv "AIM_BUILTINS_OUT"
    | throwError "AIM_BUILTINS_OUT is not set"
  AimBuiltins.run out
