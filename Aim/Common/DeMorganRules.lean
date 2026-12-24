import Lean

/-!
# Rules for `DeMorgan`

Use a single backtick and the fully qualified name of each law. This file
can compile before the subjects it lists. The tactic resolves names in the
environment of each proof, so no mathematical imports are needed here.
-/

namespace Aim
open Lean

def deMorganConstructiveRules : List Name := [
  `not_or, `not_exists, `Aim.Set.not_exists_mem_iff,
  `Aim.Set.compl_union, `Aim.Set.sdiff_union,
  `Aim.Set.compl_iUnion, `Aim.Set.sdiff_iUnion,
  `Aim.Set.compl_biUnion, `Aim.Set.sdiff_biUnion,
  `Aim.Set.compl_sUnion, `Aim.Set.sdiff_sUnion
]

def deMorganClassicalRules : List Name := [
  `Classical.not_and_iff_not_or_not, `Classical.not_forall,
  `Classical.not_imp, `Classical.not_not,
  `Aim.Set.compl_compl,
  `Aim.Set.compl_inter, `Aim.Set.sdiff_inter,
  `Aim.Set.compl_iInter, `Aim.Set.sdiff_iInter,
  `Aim.Set.compl_biInter, `Aim.Set.sdiff_biInter,
  `Aim.Set.compl_sInter, `Aim.Set.sdiff_sInter
]

-- Keep bounded quantifiers in the form used by the membership lemmas.
-- In particular, an implication is also a forall over a proof.
def deMorganRulePriority (name : Name) : Nat :=
  if name == `Aim.Set.not_exists_mem_iff || name == `Classical.not_imp then
    eval_prio high
  else
    eval_prio default

-- Until a collection law is available, express the collection as a bounded
-- family and use the corresponding indexed law. Once the direct laws are
-- available, leave ordinary collection expressions alone.
def deMorganCollectionBridges : List (Name × List Name) := [
  (`Aim.Set.sUnion_eq_biUnion, [`Aim.Set.compl_sUnion, `Aim.Set.sdiff_sUnion]),
  (`Aim.Set.sInter_eq_biInter, [`Aim.Set.compl_sInter, `Aim.Set.sdiff_sInter])
]

end Aim
