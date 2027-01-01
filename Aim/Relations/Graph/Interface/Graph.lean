import Aim.SetTheory.Product
import Aim.Relations.Product.Product

namespace Aim

universe u v w

/-- A binary graph on types `X` and `Y` is a set of ordered pairs `(x, y)`
with `x : X` and `y : Y`. A first coordinate may have no second coordinate,
one, or several.

For a binary operation on `X`, the input is itself a pair. Its graph has
type `Graph (X × X) X` and consists of pairs `((x, y), z)`. -/
abbrev Graph (X : Type u) (Y : Type v) [SetModel (X × Y)] :=
    Set (X × Y)

namespace Graph

/-- The diagonal of `A` pairs every element of `A` with itself. -/
def diagonal {X : Type u} [SetModel X] [SetModel (X × X)] (A : Set X) : Graph X X :=
    {p | p.1 ∈ A ∧ p.1 = p.2}

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The graph of a predicate on ordered pairs consists of the pairs
that satisfy the predicate. -/
abbrev ofPredicate (P : X × Y → Prop) : Graph X Y :=
    setOf P

/-- Read membership in a graph as a predicate on ordered pairs. -/
abbrev toPredicate (G : Graph X Y) : X × Y → Prop :=
    fun p => p ∈ G

/-- The domain of `G` consists of the first coordinates of its pairs. It is
the first projection of the graph, written `π₁ G`. -/
def domain [SetModel X] (G : Graph X Y) : Set X :=
    {x | ∃ y : Y, (x, y) ∈ G}

/-- The range of `G` consists of the second coordinates of its pairs. It is
the second projection of the graph, written `π₂ G`. -/
def range [SetModel Y] (G : Graph X Y) : Set Y :=
    {y | ∃ x : X, (x, y) ∈ G}

/-- The inverse of `G` contains `(y, x)` precisely when `G` contains `(x, y)`.
The symmetry of the product takes pairs of the inverse back into `G`.

Bourbaki, *Theory of Sets*, II, §3, no. 2, Definition 5, p. 78. Every graph
has an inverse, which need not be single-valued. Givant and Tarski call it
the converse of a relation. The inverse of a correspondence and the inverse
of a function are built from it. -/
def inverse [SetModel (Y × X)] (G : Graph X Y) : Graph Y X :=
    {p | productSymmetry p ∈ G}

/-- The image of `A` consists of the second coordinates of pairs in `G`
whose first coordinate belongs to `A`. -/
def image [SetModel X] [SetModel Y] (G : Graph X Y) (A : Set X) : Set Y :=
    {y | ∃ x : X, x ∈ A ∧ (x, y) ∈ G}

/-- The preimage of `B` consists of the first coordinates of pairs in `G`
whose second coordinate belongs to `B`. -/
def preimage [SetModel X] [SetModel Y] (G : Graph X Y) (B : Set Y) : Set X :=
    {x | ∃ y : Y, y ∈ B ∧ (x, y) ∈ G}

/-- The section of `G` at `x` collects all outputs paired with `x`. -/
def sectionAt [SetModel Y] (G : Graph X Y) (x : X) : Set Y :=
    {y | (x, y) ∈ G}

/-- The fiber of `G` over `y` collects all inputs paired with `y`. -/
def fiber [SetModel X] (G : Graph X Y) (y : Y) : Set X :=
    {x | (x, y) ∈ G}

-- Alternative constructions. The direct definitions above need only the
-- models for the sets they use. Each alternative unfolds to the expression
-- on the right of its comparison theorem in Theorems/Graph/Image.lean.

/-- Take the image under the inverse to obtain the preimage of `B`. -/
abbrev preimageViaInverse [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) (B : Set Y) : Set X :=
    G.inverse.image B

/-- Take the image of the singleton `{x}` to obtain the section at `x`. -/
abbrev sectionAtViaImage [SetModel X] [SetModel Y] (G : Graph X Y) (x : X) : Set Y :=
    G.image {x}

/-- Take the preimage of the singleton `{y}` to obtain the fiber over `y`. -/
abbrev fiberViaPreimage [SetModel X] [SetModel Y] (G : Graph X Y) (y : Y) : Set X :=
    G.preimage {y}

/-- Take the section of the inverse at `y` to obtain the fiber over `y`. -/
abbrev fiberViaInverse [SetModel X] [SetModel (Y × X)] (G : Graph X Y) (y : Y) : Set X :=
    G.inverse.sectionAt y

/-- Restrict the first coordinate to `A`, then project onto the second. -/
abbrev imageViaProjection [SetModel X] [SetModel Y] (G : Graph X Y) (A : Set X) : Set Y :=
    (G ∩ (A ×ˢ Set.univ)).range

/-- Restrict the second coordinate to `B`, then project onto the first. -/
abbrev preimageViaProjection [SetModel X] [SetModel Y] (G : Graph X Y) (B : Set Y) : Set X :=
    (G ∩ (Set.univ ×ˢ B)).domain

/-- The composite `H.comp G` follows `G` first and `H` second. A pair
`(x, z)` belongs to it when some `y` joins `(x, y) ∈ G` to `(y, z) ∈ H`. -/
def comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    (H : Graph Y Z) (G : Graph X Y) : Graph X Z :=
    {p | ∃ y : Y, (p.1, y) ∈ G ∧ (y, p.2) ∈ H}

/-- Restrict the first coordinate to A. The output set is unchanged. -/
def restrict [SetModel X] (G : Graph X Y) (A : Set X) : Graph X Y :=
    {p | p ∈ G ∧ p.1 ∈ A}

/-- Two inputs are related when they share an output. This need not
be transitive for a general graph. -/
def kernel [SetModel (Y × X)] [SetModel (X × X)] (G : Graph X Y) : Graph X X :=
    G.inverse.comp G

end Graph

/-- `π₁ G` is `G.domain`, the first projection of the graph `G`. -/
scoped prefix:110 "π₁ " => Graph.domain

/-- `π₂ G` is `G.range`, the second projection of the graph `G`. -/
scoped prefix:110 "π₂ " => Graph.range

end Aim
