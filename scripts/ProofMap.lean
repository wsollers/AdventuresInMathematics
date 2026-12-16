/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim
import Lean

/-!
# The declarations of the project and what each one cites

Run by `scripts/proof_map.py` after a successful build:

    lake env lean scripts/ProofMap.lean

with the output path in the environment variable `AIM_PROOF_MAP_OUT`. It loads
the compiled project and writes one JSON object per line, one for each
declaration of the project that has a place in a source file:

    {"name", "module", "line", "kind", "open", "doc", "statement",
     "statementUses", "proofUses"}

* `kind`: `theorem`, `definition`, `instance`, `class`, `structure`,
  `inductive`, `field`, `axiom` or `opaque`.
* `open`: the declaration has a `sorry` of its own.
* `doc`: its documentation comment, shortened.
* `statement`: its type as Lean prints it, shortened.
* `statementUses`: the listed declarations its statement refers to.
* `proofUses`: the listed declarations its proof or definition refers to.

`scripts/proof_map.py` turns these lines into `site/proof-map/data.json`, the
data of the proof atlas page.

Which declarations are listed follows `scripts/SorryAudit.lean`: a declaration
Lean generates under a name the source does not write is not listed, and
neither is a function from a structure to one of its parents. Constructors and
recursors are not listed here either. A reference to a declaration that is not
listed is followed to the listed declarations behind it: a constructor or a
function to a parent stands for its structure, and a helper Lean generated
stands for what it refers to. A `sorry` in such a helper, such as the proof of
a field of an instance, counts as a `sorry` of the declaration that uses it.

An `example`, and so an `exercise` or a `counterexample`, leaves no declaration
behind and is not seen here.

This file is a tool, not part of the mathematics. It imports `Lean` and it is
not imported by any file of the project.
-/

open Lean Meta

namespace AimProofMap

/-- Last components of the helper declarations Lean generates beside an
inductive type or a definition. The list is that of `scripts/SorryAudit.lean`. -/
def generated : List String :=
  ["noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType",
   "sizeOf_spec", "brecOn", "below", "binductionOn", "congr_simp", "induct_unfolding",
   "fun_cases_unfolding"]

def generatedComponent (component : String) : Bool :=
  generated.contains component || component.startsWith "match_" ||
    component.startsWith "proof_" || component.startsWith "congr_eq_" ||
    component.startsWith "_"

/-- The name as it is written in the source: a private name without its prefix. -/
def written (name : Name) : Name :=
  (privateToUserName? name).getD name

/-- Names a user never writes. A private declaration is written by the user. -/
def hidden (env : Environment) (name : Name) : Bool :=
  let user := written name
  user.isInternalDetail || user.hasMacroScopes ||
    isNoConfusion env name || isMatcherCore env name || isAuxRecursor env name ||
    isRecCore env name ||
    user.components.any fun c => generatedComponent (c.toString (escape := false))

/-- The kind shown on the page, or `none` for a constructor or a recursor. -/
def kindOf? (env : Environment) (name : Name) (info : ConstantInfo) : Option String :=
  match info with
  | .thmInfo _ => some (if env.isProjectionFn name then "field" else "theorem")
  | .axiomInfo _ => some "axiom"
  | .opaqueInfo _ => some "opaque"
  | .quotInfo _ => none
  | .ctorInfo _ => none
  | .recInfo _ => none
  | .inductInfo _ =>
    some (if isClass env name then "class"
      else if isStructure env name then "structure"
      else "inductive")
  | .defnInfo _ =>
    some (if isInstanceCore env name then "instance"
      else if env.isProjectionFn name then "field"
      else "definition")

def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun index => env.header.moduleNames[index.toNat]!

def inProject (env : Environment) (name : Name) : Bool :=
  match moduleOf env name with
  | some module => module.getRoot == `Aim
  | none => false

/-- The functions Lean generates from `extends`: from a structure to each of
its parents, such as `Field.toZero`. -/
def parentProjections (env : Environment) (structure_ : Name) : Array Name :=
  match getStructureInfo? env structure_ with
  | some info => info.parentInfo.map (·.projFn)
  | none => #[]

def valueOf : ConstantInfo → Option Expr
  | .defnInfo value => some value.value
  | .thmInfo value => some value.value
  | .opaqueInfo value => some value.value
  | _ => none

def hasSorry (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ``sorryAx).isSome

/-- What following the references of one expression has found so far: the
constants already entered, the listed declarations reached, and whether a
helper on the way has a `sorry`. -/
structure Found where
  seen : NameSet := {}
  listed : NameSet := {}
  sorry_ : Bool := false

/-- Follow a reference to `name` to the listed declarations behind it. -/
partial def follow (env : Environment) (nodes : NameSet) (name : Name) : StateM Found Unit := do
  if (← get).seen.contains name then return
  modify fun found => { found with seen := found.seen.insert name }
  if nodes.contains name then
    modify fun found => { found with listed := found.listed.insert name }
    return
  if !inProject env name then return
  let some info := env.find? name | return
  -- A constructor stands for its type.
  if let .ctorInfo constructor := info then
    follow env nodes constructor.induct
    return
  -- A function from a structure to a parent stands for the structure.
  if let some projection := env.getProjectionFnInfo? name then
    if let some (.ctorInfo constructor) := env.find? projection.ctorName then
      follow env nodes constructor.induct
      return
  -- A helper Lean generated stands for what it refers to.
  for e in info.type :: (valueOf info).toList do
    if hasSorry e then
      modify fun found => { found with sorry_ := true }
    for used in e.getUsedConstantsAsSet do
      follow env nodes used

/-- The listed declarations `e` refers to, other than `self`, and whether a
helper it refers to has a `sorry`. -/
def uses (env : Environment) (nodes : NameSet) (self : Name) (e : Expr) : NameSet × Bool :=
  let start : Found := { seen := ({} : NameSet).insert self }
  let step : StateM Found Unit := do
    for used in e.getUsedConstantsAsSet do
      follow env nodes used
  let (_, found) := step.run start
  (found.listed, found.sorry_ || hasSorry e)

/-- One line of text, at most `limit` characters. -/
def shorten (limit : Nat) (text : String) : String :=
  -- Built in reverse: a run of white space becomes one space, none leads.
  let reversed := text.toList.foldl (init := ([] : List Char)) fun acc c =>
    if !c.isWhitespace then c :: acc
    else if acc.isEmpty || acc.head? == some ' ' then acc
    else ' ' :: acc
  let line := (match reversed with
    | ' ' :: rest => rest
    | other => other).reverse
  if line.length ≤ limit then String.ofList line
  else String.ofList (line.take (limit - 1)) ++ "…"

def run (out : System.FilePath) : MetaM Unit := do
  let env ← getEnv
  let constants := env.constants.map₁.toList.filter fun (name, _) => inProject env name
  let mut fromExtends : NameSet := {}
  for (name, info) in constants do
    if info.isInductive then
      fromExtends := (parentProjections env name).foldl (·.insert ·) fromExtends
  let mut nodes : NameSet := {}
  let mut declarations : Array (Name × ConstantInfo × Name × Nat × String) := #[]
  for (name, info) in constants do
    let some module := moduleOf env name | continue
    if hidden env name || fromExtends.contains name then continue
    let some kind := kindOf? env name info | continue
    let some ranges ← findDeclarationRanges? name | continue
    nodes := nodes.insert name
    declarations := declarations.push (name, info, module, ranges.range.pos.line, kind)
  let handle ← IO.FS.Handle.mk out .write
  for (name, info, module, line, kind) in declarations do
    let (statementUses, statementSorry) := uses env nodes name info.type
    let (proofUses, proofSorry) :=
      match valueOf info with
      | some value => uses env nodes name value
      | none => (({} : NameSet), false)
    let doc := ((← findDocString? env name).map (shorten 360)).getD ""
    let statement ←
      try
        pure (shorten 700 (← ppExpr info.type).pretty)
      catch _ =>
        pure ""
    let names (set : NameSet) : Array String := set.toList.toArray.map (·.toString)
    handle.putStrLn (Json.compress (Json.mkObj [
      ("name", (written name).toString), ("key", name.toString),
      ("module", module.toString), ("line", line), ("kind", kind),
      ("open", statementSorry || proofSorry),
      ("doc", doc), ("statement", statement),
      ("statementUses", toJson (names statementUses)),
      ("proofUses", toJson (names proofUses))]))
  handle.flush

end AimProofMap

set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let some out ← IO.getEnv "AIM_PROOF_MAP_OUT"
    | throwError "AIM_PROOF_MAP_OUT is not set"
  AimProofMap.run out
