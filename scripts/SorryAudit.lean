/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim
import Lean

/-!
# Which declarations rest on an open proof

Run by `scripts/sorry_audit.py` after a successful build:

    lake env lean scripts/SorryAudit.lean

with the output path in the environment variable `AIM_SORRY_OUT`. It loads the
compiled project and writes one JSON object per line, one for each declaration
of the project that has a place in a source file:

    {"decl", "module", "line", "kind", "proof", "data", "statement", "holes"}

* `proof`: the declaration has a `sorry` of its own standing for a proof.
* `data`: it has a `sorry` of its own standing for a value that is not a proof.
* `statement`: its statement contains a `sorry`.
* `holes`: the other declarations with a `sorry` of their own that it depends
  on, directly or through any chain of declarations.

A `sorry` of its own includes one in a helper declaration Lean generated for
it, such as the proof of a field of an instance. Declarations Lean generates
under a name the source does not write are not listed: helpers, and the
functions from a structure to its parents. What a declaration depends on
is every declaration its statement and its compiled proof or definition refer
to, which is what `#print axioms` follows. Lean's own library is taken to have
no `sorry`.

Whether a `sorry` stands for a proof is read from its universe level: Lean
records `sorry` as `sorryAx α` with `α : Sort u`, and `α` is a proposition when
`u` is `0`.

An `example`, and so an `exercise` or a `counterexample`, leaves no declaration
behind and is not seen here.

The idea of auditing axioms from the compiled declarations follows
`scripts/Axioms.lean` of github.com/google-deepmind/formal-papers; no code was
copied from it.

This file is a tool, not part of the mathematics. It imports `Lean` and it is
not imported by any file of the project.
-/

open Lean Meta

namespace AimSorryAudit

/-- Last components of the helper declarations Lean generates beside an
inductive type or a definition. -/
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

def kindOf (env : Environment) (name : Name) (info : ConstantInfo) : String :=
  match info with
  | .thmInfo _ => if env.isProjectionFn name then "structure field" else "theorem"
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

/-- Whether `e` contains a `sorry` standing for a proof (`true`) or for a
value that is not a proof (`false`). -/
def hasSorry (proof : Bool) (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isConstOf ``sorryAx &&
      (match sub.constLevels! with
       | [level] => level.normalize.isZero == proof
       | _ => !proof)).isSome

/-- What is known of one declaration of the project. `proof` and `data` say
whether it has a `sorry` of its own. `holes` are the declarations written in
the source that have a `sorry` of their own and that it reaches, itself
included when it is one. -/
structure Entry where
  proof : Bool := false
  data : Bool := false
  holes : NameSet := {}
  deriving Inhabited

partial def visit (env : Environment) (visible : NameSet) (name : Name) :
    StateM (NameMap Entry) Entry := do
  if let some entry := (← get).find? name then return entry
  let some info := env.find? name | return {}
  -- An inductive type and its constructors refer to each other. The type is
  -- entered first, and it enters its constructors.
  if let .ctorInfo constructor := info then
    if !(← get).contains constructor.induct then
      let _ ← visit env visible constructor.induct
      if let some entry := (← get).find? name then return entry
  -- A declaration is entered once; this also stops at a declaration that
  -- refers to itself.
  modify (·.insert name {})
  let exprs := info.type :: (valueOf info).toList
  let mut proof := exprs.any (hasSorry true)
  let mut data := exprs.any (hasSorry false)
  let mut holes : NameSet := {}
  let mut used := exprs.foldl (fun acc e => e.getUsedConstantsAsSet.foldl (·.insert ·) acc)
    ({} : NameSet)
  -- As `#print axioms` does, an inductive type depends on its constructors.
  if let .inductInfo inductive_ := info then
    used := inductive_.ctors.foldl (·.insert ·) used
  for dependency in used do
    if !inProject env dependency then continue
    let entry ← visit env visible dependency
    holes := entry.holes.foldl (·.insert ·) holes
    -- A helper Lean generated is part of the declaration that uses it.
    if !visible.contains dependency then
      proof := proof || entry.proof
      data := data || entry.data
  if visible.contains name && (proof || data) then
    holes := holes.insert name
  let entry : Entry := { proof, data, holes }
  modify (·.insert name entry)
  return entry

def run (out : System.FilePath) : MetaM Unit := do
  let env ← getEnv
  let constants := env.constants.map₁.toList.filter fun (name, _) => inProject env name
  let mut fromExtends : NameSet := {}
  for (name, info) in constants do
    if info.isInductive then
      fromExtends := (parentProjections env name).foldl (·.insert ·) fromExtends
  let mut visible : NameSet := {}
  let mut declarations : Array (Name × ConstantInfo × Name × Nat) := #[]
  for (name, info) in constants do
    let some module := moduleOf env name | continue
    if hidden env name || fromExtends.contains name then continue
    let some ranges ← findDeclarationRanges? name | continue
    visible := visible.insert name
    declarations := declarations.push (name, info, module, ranges.range.pos.line)
  let handle ← IO.FS.Handle.mk out .write
  let mut known : NameMap Entry := {}
  for (name, info, module, line) in declarations do
    let (entry, next) := (visit env visible name).run known
    known := next
    let holes := (entry.holes.erase name).toList.map fun hole => (written hole).toString
    handle.putStrLn (Json.compress (Json.mkObj [
      ("decl", (written name).toString), ("module", module.toString), ("line", line),
      ("kind", kindOf env name info),
      ("proof", entry.proof), ("data", entry.data),
      ("statement", hasSorry true info.type || hasSorry false info.type),
      ("holes", toJson holes.toArray)]))
  handle.flush

end AimSorryAudit

set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let some out ← IO.getEnv "AIM_SORRY_OUT"
    | throwError "AIM_SORRY_OUT is not set"
  AimSorryAudit.run out
