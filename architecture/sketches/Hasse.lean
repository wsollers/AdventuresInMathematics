/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Sketch: a Hasse diagram written with inductive types

This file is a sketch kept for the backlog item ORD-006 in `TODO.md`. It is
not part of the library: nothing imports it, it is not under `Aim/`, and it
imports nothing, so it uses core Lean only. It records what was compiled on
16 December 2026.

To check it:

    lake env lean architecture/sketches/Hasse.lean

The diamond:        top
                   /   \
                  l     r
                   \   /
                    bot

What it shows:

1. The vertices are an inductive type, one constructor each.
2. The arrows are an inductive relation, one constructor per arrow.
3. "Reached by following arrows" is an inductive relation for any arrows:
   the reflexive and transitive closure. The order a diagram draws is it.
4. With arrows as data, a run of arrows is a value and has a length.
5. What does not fit: a node that holds its children. An inductive value
   is a tree, and a diagram shares vertices.
6. A diagram as a list of arrows, to compute with.
-/

namespace HasseSketch

-- 1. The vertices: an inductive type with one constructor each.
inductive V where
  | bot | l | r | top
  deriving DecidableEq, Repr

-- 2. The arrows of the diagram: an inductive relation, one constructor per
--    arrow. `Arrow a b` is a statement; a constructor is its proof.
inductive Arrow : V → V → Prop where
  | bot_l : Arrow .bot .l
  | bot_r : Arrow .bot .r
  | l_top : Arrow .l .top
  | r_top : Arrow .r .top

-- 3. Following arrows: an inductive relation again, for any arrows `E`.
--    This is the reflexive and transitive closure of `E`.
inductive Reaches {X : Type} (E : X → X → Prop) : X → X → Prop where
  | refl (a : X) : Reaches E a a
  | step {a b c : X} : Reaches E a b → E b c → Reaches E a c

-- The order the diagram draws: `a ≤ b` is "b is reached from a".
def le (a b : V) : Prop := Reaches Arrow a b

example : le .bot .top := by
  exact Reaches.step (Reaches.step (Reaches.refl V.bot) Arrow.bot_l) Arrow.l_top

-- Joining two runs: transitivity, by induction on the second run.
theorem Reaches.trans {X : Type} {E : X → X → Prop} {a b c : X}
    (hab : Reaches E a b) (hbc : Reaches E b c) : Reaches E a c := by
  induction hbc with
  | refl => exact hab
  | step _ hbd ih => exact Reaches.step ih hbd

-- Nothing reaches below itself in this diagram: no arrow enters `bot`.
example : ¬ Arrow .top .bot := by
  intro h
  cases h

-- 4. The same with data: a run is a value, so it has a length.
inductive Run {X : Type} (E : X → X → Type) : X → X → Type where
  | refl (a : X) : Run E a a
  | step {a b c : X} : Run E a b → E b c → Run E a c

def Run.length {X : Type} {E : X → X → Type} {a b : X} : Run E a b → Nat
  | .refl _ => 0
  | .step r _ => r.length + 1

inductive ArrowT : V → V → Type where
  | bot_l : ArrowT .bot .l
  | bot_r : ArrowT .bot .r
  | l_top : ArrowT .l .top
  | r_top : ArrowT .r .top

def leftRun : Run ArrowT .bot .top :=
  Run.step (Run.step (Run.refl V.bot) ArrowT.bot_l) ArrowT.l_top

example : leftRun.length = 2 := by
  rfl

-- 5. The form that does NOT fit: a node that holds its children. An
--    inductive value is a tree. The diamond is not: `top` is shared.
inductive Tree where
  | node (name : String) (above : List Tree) : Tree

def diamondAsTree : Tree :=
  .node "bot" [.node "l" [.node "top" []], .node "r" [.node "top" []]]
-- `top` is written twice. Nothing says the two are one vertex.

-- 6. A diagram as plain data, to compute with: a list of arrows.
def arrows : List (V × V) := [(.bot, .l), (.bot, .r), (.l, .top), (.r, .top)]

def upperNeighbours (a : V) : List V :=
  (arrows.filter (fun e => e.1 == a)).map (fun e => e.2)

#eval upperNeighbours .bot
#eval upperNeighbours .top

end HasseSketch
