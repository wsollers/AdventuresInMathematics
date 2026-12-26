/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.Translation

/-!
# Actions and laws of action

Bourbaki, *Algebra I*, I, §3, no. 1, Definition 1, p. 24: an action of `Ω` on
`E` is a mapping of `Ω` into the set of mappings of `E` into itself. No law
on `Ω` is assumed. The elements of `Ω` are often called operators.

Each action has two mappings on pairs. The law of left action sends `(α, x)`
to `f α x`. The law of right action sends `(x, α)` to `f α x`. Bourbaki's
footnote gives the older name, external law of composition.

A monoid operating on a set satisfies two further conditions (§5, no. 1).
They are not part of this definition.
-/

namespace Aim

universe u v

/-- An action of `Ω` on `X` gives a function from `X` to `X` for each
operator. -/
abbrev Action (Ω : Type u) (X : Type v) : Type (max u v) := Ω → X → X

namespace Action

/-- The law of left action sends `(α, x)` to `f α x`. -/
def lawOfLeftAction {Ω : Type u} {X : Type v} [SetModel X] [SetModel (Ω × X)]
    [SetModel ((Ω × X) × X)] (f : Action Ω X) :
    Mapping (Set.univ : Set (Ω × X)) (Set.univ : Set X) :=
    Mapping.ofLean fun p => f p.1 p.2

/-- The law of right action sends `(x, α)` to `f α x`. -/
def lawOfRightAction {Ω : Type u} {X : Type v} [SetModel X] [SetModel (X × Ω)]
    [SetModel ((X × Ω) × X)] (f : Action Ω X) :
    Mapping (Set.univ : Set (X × Ω)) (Set.univ : Set X) :=
    Mapping.ofLean fun p => f p.2 p.1

/-- The action whose law of left action is `g`. -/
def ofLawOfLeftAction {Ω : Type u} {X : Type v} [SetModel X] [SetModel (Ω × X)]
    [SetModel ((Ω × X) × X)] (g : Mapping (Set.univ : Set (Ω × X)) (Set.univ : Set X)) :
    Action Ω X :=
    fun α x => g.toLean (α, x)

/-- The action whose law of right action is `g`. -/
def ofLawOfRightAction {Ω : Type u} {X : Type v} [SetModel X] [SetModel (X × Ω)]
    [SetModel ((X × Ω) × X)] (g : Mapping (Set.univ : Set (X × Ω)) (Set.univ : Set X)) :
    Action Ω X :=
    fun α x => g.toLean (x, α)

end Action

namespace BinaryOperation

/-- The left action of `X` on itself derived from a law: `a` acts by left
translation (Example 7, p. 25). -/
def leftAction {X : Type u} (op : BinaryOperation X) : Action X X :=
    op.leftTranslation

/-- The right action of `X` on itself derived from a law: `a` acts by right
translation. -/
def rightAction {X : Type u} (op : BinaryOperation X) : Action X X :=
    op.rightTranslation

end BinaryOperation

end Aim
