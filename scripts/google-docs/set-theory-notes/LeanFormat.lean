/-! Every Lean line shown in the "Lean Format" part of the Google Doc
"Set Theory Notes". Check:  lake env lean output/docs/set-theory-notes/LeanFormat.lean -/
namespace ByKeyword

axiom Coin : Type

axiom heavier : Coin → Coin → Prop

axiom heavier_irrefl : ∀ a : Coin, ¬ heavier a a

axiom heavier_trans :
  ∀ a b c : Coin, heavier a b → heavier b c → heavier a c

def IsHeaviest (a : Coin) : Prop :=
  ∀ b : Coin, ¬ heavier b a

theorem heavier_asymm (a b : Coin) (h : heavier a b) :
    ¬ heavier b a := by
  intro h'
  exact heavier_irrefl a (heavier_trans a b a h h')

example (a : Coin) (ha : IsHeaviest a) (b : Coin) : ¬ heavier b a := by
  unfold IsHeaviest at ha
  exact ha b

end ByKeyword

namespace ByClass

class Weighing (C : Type) where
  heavier : C → C → Prop
  irrefl : ∀ a : C, ¬ heavier a a
  trans : ∀ a b c : C, heavier a b → heavier b c → heavier a c

theorem asymm {C : Type} [Weighing C] (a b : C)
    (h : Weighing.heavier a b) : ¬ Weighing.heavier b a := by
  intro h'
  exact Weighing.irrefl a (Weighing.trans a b a h h')

end ByClass
