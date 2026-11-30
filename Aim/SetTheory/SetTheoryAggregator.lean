import Aim.SetTheory.Interface.SetInterface
import Aim.SetTheory.Constructions.TypedSet.TypedSet
import Aim.SetTheory.Constructions.TypedSet.Satisfies.SetInterface
import Aim.SetTheory.Constructions.ZFCSet.ZFCSet
import Aim.SetTheory.Constructions.ZFCSet.Satisfies.SetInterface
import Aim.SetTheory.Interface.Set
import Aim.SetTheory.Interface.Predicates
import Aim.SetTheory.Interface.Class
import Aim.SetTheory.Interface.Collection
import Aim.SetTheory.Interface.Family
import Aim.SetTheory.Interface.Powerset
import Aim.SetTheory.Theorems.Membership
import Aim.SetTheory.Theorems.Predicates
import Aim.SetTheory.Theorems.Subset
import Aim.SetTheory.Theorems.Algebra
import Aim.SetTheory.Theorems.Complement
import Aim.SetTheory.Theorems.Difference
import Aim.SetTheory.Theorems.SymmetricDifference
import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Theorems.IndexSets
import Aim.SetTheory.Theorems.Powerset

/-!
# Set Theory Module Aggregator

Exports the set contract, the typed construction and its certificate, the
scaffold of the ZFC construction and its certificate (no declarations yet),
the set interface that other subjects import (sets, predicates on sets, classes,
collections, families, power sets), and the membership, inclusion, set
algebra, complement, difference, symmetric-difference, indexed-operation,
index-set and power-set lemmas.
-/
