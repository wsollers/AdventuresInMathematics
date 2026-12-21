import Aim.ModelTheory.LanguageStructure

/-! Checks for `Language` and `Language.Structure`: that the examples of
Marker, p. 8, can be written with them. These check definitions, not learner
theorem exercises. -/

open Aim

-- ## Languages

/-- The language of pure sets: no symbols at all. -/
abbrev pureSetLanguage : Language where
  FunctionSymbol := Empty
  RelationSymbol := Empty
  ConstantSymbol := Empty
  functionArity := fun f => nomatch f
  relationArity := fun r => nomatch r
  functionArity_pos := fun f => nomatch f
  relationArity_pos := fun r => nomatch r

/-- The language of graphs: one relation symbol, of two places. -/
abbrev graphLanguage : Language where
  FunctionSymbol := Empty
  RelationSymbol := Unit
  ConstantSymbol := Empty
  functionArity := fun f => nomatch f
  relationArity := fun _ => 2
  functionArity_pos := fun f => nomatch f
  relationArity_pos := fun _ => by decide

/-- The language `{·, e}` that Marker uses for groups: one function symbol of
two variables and one constant symbol. -/
abbrev groupLanguage : Language where
  FunctionSymbol := Unit
  RelationSymbol := Empty
  ConstantSymbol := Unit
  functionArity := fun _ => 2
  relationArity := fun r => nomatch r
  functionArity_pos := fun _ => by decide
  relationArity_pos := fun r => nomatch r

-- ## Structures

/-- A structure for the language of pure sets is a nonempty universe and
nothing more. -/
def natAsPureSet : pureSetLanguage.Structure where
  Universe := Nat
  universe_nonempty := ⟨0⟩
  functionInterpretation := fun f => nomatch f
  relationInterpretation := fun r => nomatch r
  constantInterpretation := fun c => nomatch c

/-- A graph on the natural numbers: `m` is joined to `n` when `m < n`. -/
def natGraph : graphLanguage.Structure where
  Universe := Nat
  universe_nonempty := ⟨0⟩
  functionInterpretation := fun f => nomatch f
  relationInterpretation := fun _ => {t | t 0 < t 1}
  constantInterpretation := fun c => nomatch c

/-- Marker's `(ℕ, +, 0)`: a structure for the language of groups that is not a
group. -/
def natAddZero : groupLanguage.Structure where
  Universe := Nat
  universe_nonempty := ⟨0⟩
  functionInterpretation := fun _ t => t 0 + t 1
  relationInterpretation := fun r => nomatch r
  constantInterpretation := fun _ => 0

-- The interpretation of `·` in `(ℕ, +, 0)` sends the pair `2, 3` to `5`.
example : natAddZero.functionInterpretation () (fun i => if i = 0 then (2 : Nat) else (3 : Nat)) = (5 : Nat) := by
  rfl

-- The interpretation of `e` in `(ℕ, +, 0)` is `0`.
example : natAddZero.constantInterpretation () = (0 : Nat) := by
  rfl
