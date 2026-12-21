import Aim.SetTheory.Constructions.TypedSet.Satisfies.SetInterface

/-!
# Sets

`Aim.Set X` is the project's set of elements of `X`. This is the file that
orders, number systems and analysis import.

A set is known through three primitives, supplied by the selected certificate:
membership, extensionality (`Set.ext`), and set-builder (`{x | p x}`, with
`Set.mem_setOf_iff`). Every operation below is defined from membership by
set-builder, so nothing here depends on how a set is represented. The
membership lemma of each operation is in `Theorems/Membership.lean`.

All notation is scoped: it is available inside `namespace Aim` and after
`open scoped Aim`.
-/

namespace Aim

universe u v

/-- The sets of elements of `X`. The default is the certified typed set. -/
def Set (X : Type u) [m : SetModel X] : Type u := m.carrier

variable {X : Type u} [m : SetModel X]

/-- Membership in the selected representation. -/
protected def Set.Mem (S : Set X) (x : X) : Prop :=
  m.membership.mem S x

instance Set.instMembership : Membership X (Set X) := ⟨Set.Mem⟩

instance : SetInterface X (Set X) := m.cert

/-- Comprehension in the selected representation. -/
def setOf (p : X → Prop) : Set X := SetInterface.ofPredicate p

/-- Set-builder notation: `{x | p x}` is the set of all `x` satisfying `p`.

The notation is scoped: it is available inside `namespace Aim` and after
`open scoped Aim`, so it does not collide with other libraries' set notation. -/
scoped syntax "{" ident " | " term "}" : term

/-- Set-builder notation with the type of the variable written out:
`{x : X | p x}`. -/
scoped syntax "{" ident " : " term " | " term "}" : term

/-- Separation: `{x ∈ A | p x}` is the set of all `x` in `A` satisfying `p`.
It abbreviates `{x | x ∈ A ∧ p x}`. -/
scoped syntax "{" ident " ∈ " term " | " term "}" : term

scoped macro_rules
  | `({ $x:ident | $p }) => `(setOf fun $x:ident => $p)
  | `({ $x:ident : $t | $p }) => `(setOf fun ($x:ident : $t) => $p)
  | `({ $x:ident ∈ $A | $p }) => `(setOf fun $x:ident => $x ∈ $A ∧ $p)

/-- Display `setOf fun x => p x` as `{x | p x}` in the InfoView, and
`setOf fun x => x ∈ A ∧ p x` as `{x ∈ A | p x}`. -/
@[app_unexpander setOf] def setOf.unexpander : Lean.PrettyPrinter.Unexpander
  | `($_ fun $x:ident => $y:ident ∈ $A ∧ $p) =>
    if x.getId == y.getId then `({ $x:ident ∈ $A | $p })
    else `({ $x:ident | $y:ident ∈ $A ∧ $p })
  | `($_ fun $x:ident => $p) => `({ $x:ident | $p })
  | `($_ fun ($x:ident : $t) => $p) => `({ $x:ident : $t | $p })
  | _ => throw ()

namespace Set

/-- Sets with the same members are equal. -/
theorem ext {S T : Set X} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  exact SetInterface.ext h

/-- The membership law of comprehension. -/
theorem mem_setOf_iff {x : X} {p : X → Prop} : x ∈ {y | p y} ↔ p x := by
  exact SetInterface.mem_ofPredicate p x

/-- Every element of a subset belongs to its superset. -/
protected def Subset (S T : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ S → x ∈ T

instance : HasSubset (Set X) :=
  ⟨Set.Subset⟩

/-- The empty set contains no elements. -/
instance : EmptyCollection (Set X) :=
  ⟨{_x | False}⟩

/-- The universal set contains every element of `X`. -/
def univ : Set X :=
  {_x | True}

/-- Insert an element into a set. -/
protected def insert (a : X) (S : Set X) : Set X :=
  {x | x = a ∨ x ∈ S}

instance : Insert X (Set X) :=
  ⟨Set.insert⟩

/-- The singleton set containing `a`. -/
protected def singleton (a : X) : Set X :=
  {x | x = a}

instance : Singleton X (Set X) :=
  ⟨Set.singleton⟩

/-- The union contains the elements belonging to either set. -/
protected def union (S T : Set X) : Set X :=
  {x | x ∈ S ∨ x ∈ T}

instance : Union (Set X) :=
  ⟨Set.union⟩

/-- The intersection contains the elements belonging to both sets. -/
protected def inter (S T : Set X) : Set X :=
  {x | x ∈ S ∧ x ∈ T}

instance : Inter (Set X) :=
  ⟨Set.inter⟩

/-- Set difference contains the elements of `S` that do not belong to `T`. -/
protected def diff (S T : Set X) : Set X :=
  {x | x ∈ S ∧ x ∉ T}

instance : SDiff (Set X) :=
  ⟨Set.diff⟩

/-- The symmetric difference contains the elements belonging to exactly one
of the two sets. -/
protected def symmDiff (S T : Set X) : Set X :=
  {x | (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)}

/-- The complement contains exactly the elements outside `S`. -/
protected def compl (S : Set X) : Set X :=
  {x | x ∉ S}

/-- The union of an indexed family of sets. -/
def iUnion {I : Type v} (S : I → Set X) : Set X :=
  {x | ∃ i, x ∈ S i}

/-- The intersection of an indexed family of sets. -/
def iInter {I : Type v} (S : I → Set X) : Set X :=
  {x | ∀ i, x ∈ S i}

/-- The union of the sets `S i` for `i` in the set of indices `J`. The `b` is
for bounded: the index is bounded by a set. -/
def biUnion {I : Type v} [SetModel I] (J : Set I) (S : I → Set X) : Set X :=
  {x | ∃ i, i ∈ J ∧ x ∈ S i}

/-- The intersection of the sets `S i` for `i` in the set of indices `J`; the
empty set of indices gives `univ`. -/
def biInter {I : Type v} [SetModel I] (J : Set I) (S : I → Set X) : Set X :=
  {x | ∀ i, i ∈ J → x ∈ S i}

/-- The union of a set of sets. -/
def sUnion [SetModel (Set X)] (C : Set (Set X)) : Set X :=
  {x | ∃ S, S ∈ C ∧ x ∈ S}

/-- The intersection of a set of sets; the empty collection gives `univ`. -/
def sInter [SetModel (Set X)] (C : Set (Set X)) : Set X :=
  {x | ∀ S, S ∈ C → x ∈ S}

end Set

/-- Complement: `Sᶜ` is `Set.compl S`. -/
scoped postfix:max "ᶜ" => Set.compl

/-- Symmetric difference: `S ∆ T` is `Set.symmDiff S T`. Enderton and Halmos
write it `A + B`. It binds as `∪` does, so `∩` binds tighter, as a product
binds tighter than a sum: `S ∩ T ∆ U` is `(S ∩ T) ∆ U`. -/
scoped infixl:65 " ∆ " => Set.symmDiff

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

/-- Union over a set of indices: `⋃ i ∈ J, S i` is `Set.biUnion J S`. The
index may itself be a set: `⋃ S ∈ C, Sᶜ`. The body extends as far to the
right as it can. -/
scoped syntax "⋃ " ident " ∈ " term ", " term : term

/-- Intersection over a set of indices: `⋂ i ∈ J, S i` is `Set.biInter J S`.
The body extends as far to the right as it can. -/
scoped syntax "⋂ " ident " ∈ " term ", " term : term

scoped macro_rules
  | `(⋃ $i:ident ∈ $J:term, $S:term) => `(Set.biUnion $J (fun $i:ident => $S))
  | `(⋂ $i:ident ∈ $J:term, $S:term) => `(Set.biInter $J (fun $i:ident => $S))

/-- Display `Set.biUnion J fun i => S i`, and `Set.biUnion J S` for a named
family `S`, as `⋃ i ∈ J, S i` in the InfoView. -/
@[app_unexpander Set.biUnion] def Set.biUnion.unexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $J fun $i:ident => $S) => `(⋃ $i:ident ∈ $J, $S)
  | `($_ $J fun ($i:ident : $_) => $S) => `(⋃ $i:ident ∈ $J, $S)
  | `($_ $J $S:ident) =>
    let i := Lean.mkIdent (if S.getId == `i then `j else `i)
    `(⋃ $i:ident ∈ $J, $S:ident $i:ident)
  | _ => throw ()

/-- Display `Set.biInter J fun i => S i`, and `Set.biInter J S` for a named
family `S`, as `⋂ i ∈ J, S i` in the InfoView. -/
@[app_unexpander Set.biInter] def Set.biInter.unexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $J fun $i:ident => $S) => `(⋂ $i:ident ∈ $J, $S)
  | `($_ $J fun ($i:ident : $_) => $S) => `(⋂ $i:ident ∈ $J, $S)
  | `($_ $J $S:ident) =>
    let i := Lean.mkIdent (if S.getId == `i then `j else `i)
    `(⋂ $i:ident ∈ $J, $S:ident $i:ident)
  | _ => throw ()

/-- Union of a collection of sets: `⋃₀ C` is `Set.sUnion C`. -/
scoped prefix:110 "⋃₀ " => Set.sUnion

/-- Intersection of a collection of sets: `⋂₀ C` is `Set.sInter C`. -/
scoped prefix:110 "⋂₀ " => Set.sInter

end Aim
