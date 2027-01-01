import Aim.Relations.Graph.Theorems.Graph.GraphAggregator
import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Theorems.SymmetricDifference

/-!
# Set operations under image and preimage

Fix an arbitrary graph `G`. Both operations preserve unions. For
intersections, the two memberships on the right can have different
witnesses. The inclusions below can therefore be strict.

The indexed statements include finite families and the empty family.
For an empty family the intersection is universal. Its image is the
range of `G` and its preimage is the domain of `G`.
-/

namespace Aim
namespace Graph

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × Y)] [SetModel X] [SetModel Y]
variable (G : Graph X Y)

-- Inclusion and the empty set

/-- Enlarging the input set can only enlarge its image. -/
theorem image_mono {A A' : Set X} (h : A ⊆ A') :
    G.image A ⊆ G.image A' := by
    sorry

/-- Enlarging the output set can only enlarge its preimage. -/
theorem preimage_mono {B B' : Set Y} (h : B ⊆ B') :
    G.preimage B ⊆ G.preimage B' := by
    sorry

/-- The image of the empty set is empty. -/
theorem image_empty : G.image ∅ = ∅ := by
    sorry

/-- The preimage of the empty set is empty. -/
theorem preimage_empty : G.preimage ∅ = ∅ := by
    sorry

-- Binary operations

/-- The image of a union is the union of the images. -/
theorem image_union (A A' : Set X) :
    G.image (A ∪ A') = G.image A ∪ G.image A' := by
    sorry

/-- The preimage of a union is the union of the preimages. -/
theorem preimage_union (B B' : Set Y) :
    G.preimage (B ∪ B') = G.preimage B ∪ G.preimage B' := by
    sorry

/-- The image of an intersection lies in the intersection of the images. -/
theorem image_inter_subset (A A' : Set X) :
    G.image (A ∩ A') ⊆ G.image A ∩ G.image A' := by
    sorry

/-- The preimage of an intersection lies in the intersection of the preimages. -/
theorem preimage_inter_subset (B B' : Set Y) :
    G.preimage (B ∩ B') ⊆ G.preimage B ∩ G.preimage B' := by
    sorry

/-- The difference of the images lies in the image of the difference. -/
theorem subset_image_sdiff (A A' : Set X) :
    G.image A \ G.image A' ⊆ G.image (A \ A') := by
    sorry

/-- The difference of the preimages lies in the preimage of the difference. -/
theorem subset_preimage_sdiff (B B' : Set Y) :
    G.preimage B \ G.preimage B' ⊆ G.preimage (B \ B') := by
    sorry

/-- The symmetric difference of the images lies in the image of the
symmetric difference. -/
theorem subset_image_symmDiff (A A' : Set X) :
    G.image A ∆ G.image A' ⊆ G.image (A ∆ A') := by
    sorry

/-- The symmetric difference of the preimages lies in the preimage of the
symmetric difference. -/
theorem subset_preimage_symmDiff (B B' : Set Y) :
    G.preimage B ∆ G.preimage B' ⊆ G.preimage (B ∆ B') := by
    sorry

/-- An output in the range but outside the image of `A` lies in the
image of the complement of `A`. -/
theorem range_sdiff_image_subset_image_compl (A : Set X) :
    G.range \ G.image A ⊆ G.image (Aᶜ) := by
    sorry

/-- An input in the domain but outside the preimage of `B` lies in the
preimage of the complement of `B`. -/
theorem domain_sdiff_preimage_subset_preimage_compl (B : Set Y) :
    G.domain \ G.preimage B ⊆ G.preimage (Bᶜ) := by
    sorry

-- Indexed families, including finite families indexed by Fin n

variable {I : Type w}

/-- Image preserves arbitrary indexed unions. -/
theorem image_iUnion (F : Family I X) :
    G.image (⋃ i, F i) = (⋃ i, G.image (F i)) := by
    sorry

/-- Preimage preserves arbitrary indexed unions. -/
theorem preimage_iUnion (F : Family I Y) :
    G.preimage (⋃ i, F i) = (⋃ i, G.preimage (F i)) := by
    sorry

/-- The image of an indexed intersection lies in every individual image. -/
theorem image_iInter_subset (F : Family I X) :
    G.image (⋂ i, F i) ⊆ (⋂ i, G.image (F i)) := by
    sorry

/-- The preimage of an indexed intersection lies in every individual preimage. -/
theorem preimage_iInter_subset (F : Family I Y) :
    G.preimage (⋂ i, F i) ⊆ (⋂ i, G.preimage (F i)) := by
    sorry

-- Families restricted to a set of indices

/-- Image preserves unions over a set of indices. -/
theorem image_biUnion [SetModel I] (J : Set I) (F : Family I X) :
    G.image (⋃ i ∈ J, F i) = (⋃ i ∈ J, G.image (F i)) := by
    sorry

/-- Preimage preserves unions over a set of indices. -/
theorem preimage_biUnion [SetModel I] (J : Set I) (F : Family I Y) :
    G.preimage (⋃ i ∈ J, F i) = (⋃ i ∈ J, G.preimage (F i)) := by
    sorry

/-- The image of an intersection over `J` lies in the intersection of the images. -/
theorem image_biInter_subset [SetModel I] (J : Set I) (F : Family I X) :
    G.image (⋂ i ∈ J, F i) ⊆ (⋂ i ∈ J, G.image (F i)) := by
    sorry

/-- The preimage of an intersection over `J` lies in the intersection of the preimages. -/
theorem preimage_biInter_subset [SetModel I] (J : Set I) (F : Family I Y) :
    G.preimage (⋂ i ∈ J, F i) ⊆ (⋂ i ∈ J, G.preimage (F i)) := by
    sorry

/-- An image is the union of the sections at the chosen inputs. -/
theorem image_eq_biUnion_sectionAt (A : Set X) :
    G.image A = (⋃ x ∈ A, G.sectionAt x) := by
    sorry

/-- A preimage is the union of the fibers over the chosen outputs. -/
theorem preimage_eq_biUnion_fiber (B : Set Y) :
    G.preimage B = (⋃ y ∈ B, G.fiber y) := by
    sorry

end Graph
end Aim
