import Aim.SetTheory.SetInterface
import Aim.SetTheory.SetModel
import Aim.SetTheory.Constructions.TypedSet.TypedSet
import Aim.SetTheory.Constructions.TypedSet.Satisfies.SetInterface
import Aim.SetTheory.Constructions.ZFCSet.ZFCSet
import Aim.SetTheory.Constructions.ZFCSet.Satisfies.OrderedPairInterface
import Aim.SetTheory.Constructions.ZFCSet.Satisfies.SetInterface
import Aim.SetTheory.Constructions.NBGSet.NBGSet
import Aim.SetTheory.Constructions.NBGSet.Satisfies.SetInterface
import Aim.SetTheory.Constructions.TGSet.TGSet
import Aim.SetTheory.Constructions.TGSet.Satisfies.SetInterface
import Aim.SetTheory.OrderedPairInterface
import Aim.SetTheory.Constructions.LeanPair.LeanPair
import Aim.SetTheory.Constructions.LeanPair.Satisfies.OrderedPairInterface
import Aim.SetTheory.Constructions.KuratowskiPair.KuratowskiPair
import Aim.SetTheory.Constructions.KuratowskiPair.Satisfies.OrderedPairInterface
import Aim.SetTheory.Set
import Aim.SetTheory.Predicates
import Aim.SetTheory.Class
import Aim.SetTheory.Collection
import Aim.SetTheory.Family
import Aim.SetTheory.Cover
import Aim.SetTheory.Powerset
import Aim.SetTheory.Pair
import Aim.SetTheory.Product
import Aim.SetTheory.Finite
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
import Aim.SetTheory.Theorems.Pair
import Aim.SetTheory.Theorems.Product
import Aim.SetTheory.Theorems.Cover
import Aim.SetTheory.Theorems.Finite

/-!
# Set Theory Module Aggregator

Exports the public set operations and laws, the two contracts, the typed
default, the bounded ZFC model and the NBG and TG scaffolds. Use
`open scoped Aim.ZFCSet` to select ZFC subsets for encoded spaces.
Ordinary consumers can import individual interface files instead.
-/
