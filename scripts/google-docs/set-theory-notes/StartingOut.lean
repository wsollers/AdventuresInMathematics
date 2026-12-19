/-! Every Lean line shown in the part "Starting Out" of the Google Doc
"Set Theory Notes". Check:  lake env lean output/docs/set-theory-notes/StartingOut.lean
The instance has the collection first, `fun A x => Mem x A`. -/
namespace Aim

-- everything in the project goes between these two lines

axiom ZFCSet : Type

namespace ZFCSet

  axiom Mem (x A : Aim.ZFCSet) : Prop

  instance : Membership Aim.ZFCSet Aim.ZFCSet where
    mem := fun A x => Mem x A

  example (a A : Aim.ZFCSet) (h : a ∈ A) : a ∈ A := by
    exact h

  -- not shown in the document: ∈ lands on Mem the right way round
  example (a A : Aim.ZFCSet) : (a ∈ A) = Mem a A := rfl

end ZFCSet

end Aim

-- facts quoted in the Lean notes
#check (Nat : Type)
#check (Type : Type 1)
#check @Aim.ZFCSet
#check @Aim.ZFCSet.Mem
example (a A : Aim.ZFCSet) : (a ∈ A) = Membership.mem A a := rfl
