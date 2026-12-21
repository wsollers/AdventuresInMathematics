import Aim.SetTheory.Theorems.Product
import Aim.SetTheory.Theorems.Membership
import Aim.Relations.Interface.Relation

/-!
# Domain, range, converse, image and preimage of a relation

Statements are exercises for the learner, ordered by dependency.

Throughout, `X` and `Y` are types, `R` is a relation between elements of `X`
and elements of `Y`, `A` is a set of elements of `X`, `B` is a set of
elements of `Y`, `x` is an element of `X` and `y` is an element of `Y`.

Sources: Feferman, *The Number Systems*, §2.3, p. 40, for the domain and the
range; Suppes, *Axiomatic Set Theory*, p. 60, for the domain against union,
intersection and difference; Givant, *Introduction to Relation Algebras*,
§1.2, p. 6, for the converse; Suppes, Definition 9 and Theorem 34, p. 65,
for the image.
-/

namespace Aim
namespace Relation

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- An element `x` belongs to the domain of `R` exactly when `(x, y) ∈ R`
for some `y`. Feferman (2:3-15). -/
theorem mem_domain_iff [SetModel X] {R : Relation X Y} {x : X} :
    x ∈ R.domain ↔ ∃ y : Y, (x, y) ∈ R := by
  unfold domain
  exact Set.mem_setOf_iff


/-- An element `y` belongs to the range of `R` exactly when `(x, y) ∈ R`
for some `x`. Feferman (2:3-16). -/
theorem mem_range_iff [SetModel Y] {R : Relation X Y} {y : Y} :
    y ∈ R.range ↔ ∃ x : X, (x, y) ∈ R := by
  unfold range
  exact Set.mem_setOf_iff

/-- A relation is contained in the product of its domain and its range.
Feferman (2:3-17). -/
theorem subset_domain_prod_range [SetModel X] [SetModel Y] (R : Relation X Y) :
    R ⊆ R.domain ×ˢ R.range := by
  rw [Set.subset_def]
  intro ⟨x, y⟩ hxy
  rw [Set.mem_prod_iff, mem_domain_iff, mem_range_iff]
  exact ⟨⟨y, hxy⟩, ⟨x, hxy⟩⟩

/-- `R` is a relation between elements of `A` and elements of `B` exactly
when its domain lies in `A` and its range lies in `B`. The domain and the
range are therefore the smallest sets that `R` holds between.

The forward direction is Feferman (2:3-18). The converse follows from
(2:3-17) and (2:3-14). -/
theorem subset_prod_iff [SetModel X] [SetModel Y] {R : Relation X Y}
    {A : Set X} {B : Set Y} :
    R ⊆ A ×ˢ B ↔ R.domain ⊆ A ∧ R.range ⊆ B := by
  rw [Set.subset_def]
  constructor
  . -- (⇒) the domain is inside A and the range is inside B
    intro hsub
    constructor
    . -- domain R ⊆ A
      rw [Set.subset_def]
      intro x
      intro hx
      rw [mem_domain_iff] at hx
      obtain ⟨y, hxy⟩ := hx
      have hprod := hsub _ hxy
      rw [Set.mem_prod_iff] at hprod
      exact hprod.1
    . -- range R ⊆ B
      rw [Set.subset_def]
      intro y
      intro hy
      rw [mem_range_iff] at hy
      obtain ⟨x, hxy⟩ := hy
      have hprod := hsub _ hxy
      rw [Set.mem_prod_iff] at hprod
      exact hprod.2
  . -- (⇐) R is inside domain R ×ˢ range R, which is inside A ×ˢ B
    intro hboth
    have hRsub := subset_domain_prod_range R
    have hProd : R.domain ×ˢ R.range ⊆ A ×ˢ B := by
      have hmono := Set.prod_mono hboth.1 hboth.2
      exact hmono
    rw [← Set.subset_def]
    exact Set.subset_trans hRsub hProd

-- ## The domain against union, intersection and difference
--
-- Suppes, *Axiomatic Set Theory*, Theorems 5 to 7, p. 60. `R` and `S` are
-- relations between elements of `X` and elements of `Y`. Suppes proves
-- Theorem 5 and states 6 and 7 without proof.

/-- The domain of a union is the union of the domains. Suppes, Theorem 5. -/
theorem domain_union [SetModel X] (R S : Relation X Y) :
    (R ∪ S).domain = R.domain ∪ S.domain := by
  apply Set.ext
  intro x
  rw [mem_domain_iff, Set.mem_union_iff, mem_domain_iff, mem_domain_iff]
  simp only [Set.mem_union_iff]
  exact exists_or

/-- The domain of an intersection lies in the intersection of the domains.
Suppes, Theorem 6.

Equality fails: take `R = {(1, 3)}` and `S = {(1, 4)}`. Then `R ∩ S` is
empty, and `1` is in both domains. -/
theorem domain_inter_subset [SetModel X] (R S : Relation X Y) :
    (R ∩ S).domain ⊆ R.domain ∩ S.domain := by
  rw [Set.subset_def]
  intro x hx
  rw [mem_domain_iff] at hx
  obtain ⟨y, hxy⟩ := hx
  rw [Set.mem_inter_iff] at hxy
  rw [Set.mem_inter_iff]
  constructor
  . -- x ∈ domain R
    rw [mem_domain_iff]
    exact ⟨y, hxy.1⟩
  . -- x ∈ domain S
    rw [mem_domain_iff]
    exact ⟨y, hxy.2⟩

/-- The difference of the domains lies in the domain of the difference.
Suppes, Theorem 7.

Equality fails: take `R = {(1, 3), (1, 4)}` and `S = {(1, 4)}`. Then `1`
is in the domain of `R \ S` and also in the domain of `S`. -/
theorem subset_domain_sdiff [SetModel X] (R S : Relation X Y) :
    R.domain \ S.domain ⊆ (R \ S).domain := by
  rw [Set.subset_def]
  intro x hx
  rw [Set.mem_sdiff_iff] at hx
  rcases hx with ⟨hxRDomain, hxNotSDomain⟩
  rw [mem_domain_iff] at hxRDomain
  obtain ⟨y, hxyR⟩ := hxRDomain
  rw [mem_domain_iff]
  exact ⟨y, by
    rw [Set.mem_sdiff_iff]
    constructor
    . exact hxyR
    . intro hxyS
      apply hxNotSDomain
      rw [mem_domain_iff]
      exact ⟨y, hxyS⟩⟩

-- ## The range against union

/-- The range of a union is the union of the ranges. The range form of
`domain_union`. -/
theorem range_union [SetModel Y] (R S : Relation X Y) :
    (R ∪ S).range = R.range ∪ S.range := by
  apply Set.ext
  intro y
  constructor
  . -- (⇒) a witness for the union is a witness for R or for S
    intro hy
    rw [mem_range_iff] at hy
    obtain ⟨x, hxy⟩ := hy
    rw [Set.mem_union_iff] at hxy
    rw [Set.mem_union_iff]
    rw [mem_range_iff, mem_range_iff]
    rcases hxy with hxyR|hxyS
    . -- case (x, y) ∈ R
      left
      exact ⟨x, hxyR⟩
    . -- case (x, y) ∈ S
      right
      exact ⟨x, hxyS⟩
  . -- (⇐) a witness for either is a witness for the union
    intro hy
    rw [Set.mem_union_iff] at hy
    rw [mem_range_iff, mem_range_iff] at hy
    rw [mem_range_iff]
    rcases hy with ⟨x, hxyR⟩ | ⟨x, hxyS⟩
    . -- case y ∈ range R
      refine ⟨x, ?_⟩
      rw [Set.mem_union_iff]
      left
      exact hxyR
    . -- case y ∈ range S
      refine ⟨x, ?_⟩
      rw [Set.mem_union_iff]
      right
      exact hxyS

-- ## The converse

/-- The pair `(y, x)` belongs to the converse of `R` exactly when `(x, y)`
belongs to `R`.

For a pair `p` that is not written out, use `y := p.1` and `x := p.2`. -/
theorem mem_converse_iff [SetModel (Y × X)] {R : Relation X Y} {x : X} {y : Y} :
    (y, x) ∈ R.converse ↔ (x, y) ∈ R := by
  unfold converse
  exact Set.mem_setOf_iff

/-- The converse of the converse of `R` is `R`. -/
theorem converse_converse [SetModel (Y × X)] (R : Relation X Y) :
    R.converse.converse = R := by
  apply Set.ext
  intro ⟨x, y⟩
  rw [mem_converse_iff]
  rw [mem_converse_iff]

-- ## The converse against domain, range and union

/-- The domain of the converse of `R` is the range of `R`. -/
theorem domain_converse [SetModel Y] [SetModel (Y × X)] (R : Relation X Y) :
    R.converse.domain = R.range := by
  apply Set.ext
  intro y
  rw [mem_domain_iff, mem_range_iff]
  simp only [mem_converse_iff]

/-- The converse of a union is the union of the converses. -/
theorem converse_union [SetModel (Y × X)] (R S : Relation X Y) :
    (R ∪ S).converse = R.converse ∪ S.converse := by
  apply Set.ext
  intro p
  constructor
  . -- (⇒) the converse of the union is inside the union of the converses
    intro hp
    rw [mem_converse_iff] at hp
    rw [Set.mem_union_iff]
    rw [mem_converse_iff]
    rw [mem_converse_iff]
    rw [Set.mem_union_iff] at hp
    exact hp
  . -- (⇐) each converse is inside the converse of the union
    --rw [Set.mem_union_iff]
    --rw [mem_converse_iff]
    --rw [mem_converse_iff]
    --rw [mem_converse_iff]
    intro hp
    rw [Set.mem_union_iff] at hp
    rcases hp with hpR | hpS
    . -- case p ∈ converse R
      rw [mem_converse_iff]
      rw [Set.mem_union_iff]
      rw [mem_converse_iff] at hpR
      left
      exact hpR
    . -- case p ∈ converse S
      rw [mem_converse_iff]
      rw [Set.mem_union_iff]
      rw [mem_converse_iff] at hpS
      right
      exact hpS

-- ## The image and the preimage of a set
--
-- Suppes, *Axiomatic Set Theory*, Definition 9 and Theorem 34, p. 65. The
-- two membership lemmas come first: every later statement about an image
-- or a preimage cites them.

/-- An element `y` belongs to the image of `A` under `R` exactly when
`(x, y) ∈ R` for some `x ∈ A`. Suppes, Theorem 34. -/
theorem mem_image_iff [SetModel X] [SetModel Y] {R : Relation X Y} {A : Set X} {y : Y} :
    y ∈ R.image A ↔ ∃ x : X, x ∈ A ∧ (x, y) ∈ R := by
  unfold image
  exact Set.mem_setOf_iff

/-- An element `x` belongs to the preimage of `B` under `R` exactly when
`(x, y) ∈ R` for some `y ∈ B`. -/
theorem mem_preimage_iff [SetModel X] [SetModel Y] {R : Relation X Y} {B : Set Y} {x : X} :
    x ∈ R.preimage B ↔ ∃ y : Y, y ∈ B ∧ (x, y) ∈ R := by
  unfold preimage
  exact Set.mem_setOf_iff

/-- The range of `R` is the image of the whole of `X`. -/
theorem range_eq_image_univ [SetModel X] [SetModel Y] (R : Relation X Y) :
    R.range = R.image Set.univ := by
  apply Set.ext
  intro y
  rw [mem_range_iff, mem_image_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Set.mem_univ, ha⟩
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩

/-- The domain of `R` is the preimage of the whole of `Y`. -/
theorem domain_eq_preimage_univ [SetModel X] [SetModel Y] (R : Relation X Y) :
    R.domain = R.preimage Set.univ := by
  apply Set.ext
  intro x
  rw [mem_domain_iff, mem_preimage_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Set.mem_univ, ha⟩
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩

/-- The preimage of `B` under `R` is the image of `B` under the converse of
`R`. A preimage is therefore not a new idea: each theorem about images
gives one about preimages. -/
theorem preimage_eq_image_converse [SetModel X] [SetModel Y] [SetModel (Y × X)] (R : Relation X Y) (B : Set Y) :
    R.preimage B = R.converse.image B := by
  apply Set.ext
  intro x
  rw [mem_preimage_iff, mem_image_iff]
  simp only [mem_converse_iff]

theorem mem_relation [SetModel X] [SetModel Y] [SetModel (Y × X)] (R : Relation X Y) :
    (∀ x : X, x ∈ R.domain ↔ ∃ y : Y, (x, y) ∈ R) ∧
    (∀ y : Y, y ∈ R.range ↔ ∃ x : X, (x, y) ∈ R) ∧
    (∀ (x : X) (y : Y), (y, x) ∈ R.converse ↔ (x, y) ∈ R) ∧
    (∀ (A : Set X) (y : Y), y ∈ R.image A ↔ ∃ x : X, x ∈ A ∧ (x, y) ∈ R) ∧
    (∀ (B : Set Y) (x : X), x ∈ R.preimage B ↔ ∃ y : Y, y ∈ B ∧ (x, y) ∈ R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  . -- the domain
    intro x
    exact mem_domain_iff
  . -- the range
    intro y
    exact mem_range_iff
  . -- the converse
    intro x y
    exact mem_converse_iff
  . -- the image
    intro A y
    exact mem_image_iff
  . -- the preimage
    intro B x

    exact mem_preimage_iff

end Relation
end Aim
