/-!
# The typed set

The construction behind `Aim.Set`: a set of elements of `X` is a predicate on
`X`. This file supplies the three primitives of the set interface and nothing
else:

* membership, `x ∈ S`;
* extensionality, `Set.ext`;
* comprehension, the set-builder `{x | p x}`, with its one law
  `Set.mem_setOf_iff`.

This is the only file that may use the fact that a set is a predicate. Every
operation in `Aim/SetTheory/Set.lean` is defined by set-builder, and
every later proof cites the membership lemmas. Other files import that
interface, never this construction.

The certificate that these primitives meet the `SetInterface` contract is in
`Satisfies/SetInterface.lean`.
-/

namespace Aim

universe u

/-- A set of elements of `X` is a predicate on `X`. -/
def Set (X : Type u) : Type u :=
  X → Prop

/-- Turn a predicate into a set. -/
def setOf {X : Type u} (predicate : X → Prop) : Set X :=
  predicate

namespace Set

/-- Membership in a set. -/
protected def Mem {X : Type u} (S : Set X) (x : X) : Prop :=
  S x

instance {X : Type u} : Membership X (Set X) :=
  ⟨Set.Mem⟩

/-- Two sets are equal when they have exactly the same elements. -/
theorem ext {X : Type u} {S T : Set X}
    (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  funext x
  exact propext (h x)

end Set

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

/-
`mem_setOf_iff`

Let `p` be a property of elements of `X`. An element `x` belongs to the set
of all elements satisfying `p` if and only if `x` satisfies `p`.

  ∀ p : X → Prop, ∀ x : X,  x ∈ { y | p y } ↔ p x

This is the law of comprehension. With `Set.ext` it is all that the rest of
the library knows about how a set is represented.
-/
theorem mem_setOf_iff {X : Type u}
  {x : X} {p : X → Prop} : -- Everything before the : is implicitly for all
  x ∈ { y | p y } ↔ p x := by
  constructor
  . -- (⇒) membership in { y | p y } is p x
    intro hx
    --show p x
    exact hx
  . -- (⇐) p x is membership in { y | p y }
    intro hpx
    show p x
    exact hpx

end Set

end Aim
