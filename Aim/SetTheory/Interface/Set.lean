import Aim.SetTheory.Constructions.TypedSet.TypedSet

/-!
# Sets

`Aim.Set X` is the project's set of elements of `X`. This is the file that
orders, number systems and analysis import.

A set is known through three primitives, supplied by the typed construction:
membership, extensionality (`Set.ext`), and set-builder (`{x | p x}`, with
`Set.mem_setOf_iff`). Every operation below is defined from membership by
set-builder, so nothing here depends on how a set is represented. The
membership lemma of each operation is in `Theorems/Membership.lean`.

All notation is scoped: it is available inside `namespace Aim` and after
`open scoped Aim`.
-/

namespace Aim

universe u v

namespace Set

/-- Every element of a subset belongs to its superset. -/
protected def Subset {X : Type u} (S T : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ S → x ∈ T

instance {X : Type u} : HasSubset (Set X) :=
  ⟨Set.Subset⟩

/-- The empty set contains no elements. -/
instance {X : Type u} : EmptyCollection (Set X) :=
  ⟨{_x | False}⟩

/-- The universal set contains every element of `X`. -/
def univ {X : Type u} : Set X :=
  {_x | True}

/-- Insert an element into a set. -/
protected def insert {X : Type u} (a : X) (S : Set X) : Set X :=
  {x | x = a ∨ x ∈ S}

instance {X : Type u} : Insert X (Set X) :=
  ⟨Set.insert⟩

/-- The singleton set containing `a`. -/
protected def singleton {X : Type u} (a : X) : Set X :=
  {x | x = a}

instance {X : Type u} : Singleton X (Set X) :=
  ⟨Set.singleton⟩

/-- The union contains the elements belonging to either set. -/
protected def union {X : Type u} (S T : Set X) : Set X :=
  {x | x ∈ S ∨ x ∈ T}

instance {X : Type u} : Union (Set X) :=
  ⟨Set.union⟩

/-- The intersection contains the elements belonging to both sets. -/
protected def inter {X : Type u} (S T : Set X) : Set X :=
  {x | x ∈ S ∧ x ∈ T}

instance {X : Type u} : Inter (Set X) :=
  ⟨Set.inter⟩

/-- Set difference contains the elements of `S` that do not belong to `T`. -/
protected def diff {X : Type u} (S T : Set X) : Set X :=
  {x | x ∈ S ∧ x ∉ T}

instance {X : Type u} : SDiff (Set X) :=
  ⟨Set.diff⟩

/-- The complement contains exactly the elements outside `S`. -/
protected def compl {X : Type u} (S : Set X) : Set X :=
  {x | x ∉ S}

/-- The union of an indexed family of sets. -/
def iUnion {I : Type v} {X : Type u} (S : I → Set X) : Set X :=
  {x | ∃ i, x ∈ S i}

/-- The intersection of an indexed family of sets. -/
def iInter {I : Type v} {X : Type u} (S : I → Set X) : Set X :=
  {x | ∀ i, x ∈ S i}

/-- The union of a set of sets. -/
def sUnion {X : Type u} (C : Set (Set X)) : Set X :=
  {x | ∃ S, S ∈ C ∧ x ∈ S}

/-- The intersection of a set of sets; the empty collection gives `univ`. -/
def sInter {X : Type u} (C : Set (Set X)) : Set X :=
  {x | ∀ S, S ∈ C → x ∈ S}

end Set

/-- Complement: `Sᶜ` is `Set.compl S`. -/
scoped postfix:max "ᶜ" => Set.compl

/-- Indexed union, `⋃ i, S i`, with an inferred index type. The body extends
as far to the right as it can, so write `(⋃ i, S i) ⊆ T`. -/
scoped syntax "⋃ " ident ", " term : term

/-- Indexed union with an explicit index type, `⋃ (i : I), S i`. -/
scoped syntax "⋃ " "(" ident " : " term ")" ", " term : term

/-- Indexed intersection, `⋂ i, S i`, with an inferred index type. The body
extends as far to the right as it can, so write `(⋂ i, S i) ⊆ T`. -/
scoped syntax "⋂ " ident ", " term : term

/-- Indexed intersection with an explicit index type, `⋂ (i : I), S i`. -/
scoped syntax "⋂ " "(" ident " : " term ")" ", " term : term

scoped macro_rules
  | `(⋃ $i:ident, $S:term) => `(Set.iUnion (fun $i:ident => $S))
  | `(⋃ ($i:ident : $I:term), $S:term) => `(Set.iUnion (fun ($i:ident : $I) => $S))
  | `(⋂ $i:ident, $S:term) => `(Set.iInter (fun $i:ident => $S))
  | `(⋂ ($i:ident : $I:term), $S:term) => `(Set.iInter (fun ($i:ident : $I) => $S))

/-- Display `Set.iUnion fun i => S i`, and `Set.iUnion S` for a named family
`S`, as `⋃ i, S i` in the InfoView. -/
@[app_unexpander Set.iUnion] def Set.iUnion.unexpander : Lean.PrettyPrinter.Unexpander
  | `($_ fun $i:ident => $S) => `(⋃ $i:ident, $S)
  | `($_ fun ($i:ident : $I) => $S) => `(⋃ ($i:ident : $I), $S)
  | `($_ $S:ident) =>
    let i := Lean.mkIdent (if S.getId == `i then `j else `i)
    `(⋃ $i:ident, $S:ident $i:ident)
  | _ => throw ()

/-- Display `Set.iInter fun i => S i`, and `Set.iInter S` for a named family
`S`, as `⋂ i, S i` in the InfoView. -/
@[app_unexpander Set.iInter] def Set.iInter.unexpander : Lean.PrettyPrinter.Unexpander
  | `($_ fun $i:ident => $S) => `(⋂ $i:ident, $S)
  | `($_ fun ($i:ident : $I) => $S) => `(⋂ ($i:ident : $I), $S)
  | `($_ $S:ident) =>
    let i := Lean.mkIdent (if S.getId == `i then `j else `i)
    `(⋂ $i:ident, $S:ident $i:ident)
  | _ => throw ()

/-- Union of a collection of sets: `⋃₀ C` is `Set.sUnion C`. -/
scoped prefix:110 "⋃₀ " => Set.sUnion

/-- Intersection of a collection of sets: `⋂₀ C` is `Set.sInter C`. -/
scoped prefix:110 "⋂₀ " => Set.sInter

end Aim
