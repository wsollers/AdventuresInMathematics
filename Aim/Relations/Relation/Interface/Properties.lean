import Aim.Relations.Relation.Interface.Relation

/-!
# Properties of a binary relation on one set

A law asserting the presence of pairs takes a set A. Other elementary laws
test the whole graph. Each combined structure on A includes the bound
`R ⊆ A ×ˢ A`. See Tarski, *Introduction to Logic*, §§29–31, and Givant,
*Introduction to Relation Algebras*, §1.4.
-/

namespace Aim
namespace Relation

universe u

variable {X : Type u} [SetModel (X × X)] (R : Relation X X)

def ReflexiveOn [SetModel X] (A : Set X) : Prop :=
    ∀ x, x ∈ A → (x, x) ∈ R

def Irreflexive : Prop :=
    ∀ x, (x, x) ∉ R

/-- Whenever `x` is related to `y`, also `y` is related to `x`. Bourbaki's
definition is the equation `R⁻¹ = R` (*Theory of Sets*, II, §3, no. 2,
p. 78); the two agree by `symmetric_iff_inverse_eq`. -/
def Symmetric : Prop :=
    ∀ x y, (x, y) ∈ R → (y, x) ∈ R

def Asymmetric : Prop :=
    ∀ x y, (x, y) ∈ R → (y, x) ∉ R

def Antisymmetric : Prop :=
    ∀ x y, (x, y) ∈ R → (y, x) ∈ R → x = y

def Transitive : Prop :=
    ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R

/-- Two outputs of the same input are related. -/
def RightEuclidean : Prop :=
    ∀ x y z, (x, y) ∈ R → (x, z) ∈ R → (y, z) ∈ R

/-- Two inputs with a common output are related. -/
def LeftEuclidean : Prop :=
    ∀ x y z, (y, x) ∈ R → (z, x) ∈ R → (y, z) ∈ R

/-- Adjoin the reversals of all pairs in R. -/
def symmetricClosure : Relation X X :=
    R ∪ R.inverse

variable [SetModel X]

/-- All elements occurring in either coordinate of a pair in R. -/
abbrev field : Set X :=
    R.domain ∪ R.range

/-- Tarski's connectedness compares distinct elements of A. -/
def ConnectedOn (A : Set X) : Prop :=
    ∀ x y, x ∈ A → y ∈ A → x ≠ y → (x, y) ∈ R ∨ (y, x) ∈ R

/-- Connexity also compares each element of A with itself. -/
def ConnexOn (A : Set X) : Prop :=
    ∀ x y, x ∈ A → y ∈ A → (x, y) ∈ R ∨ (y, x) ∈ R

abbrev StronglyConnectedOn (A : Set X) : Prop :=
    R.ConnexOn A

def IsToleranceOn (A : Set X) : Prop :=
    R ⊆ A ×ˢ A ∧ R.ReflexiveOn A ∧ R.Symmetric

def IsPartialEquivalenceOn (A : Set X) : Prop :=
    R ⊆ A ×ˢ A ∧ R.Symmetric ∧ R.Transitive

def IsEquivalenceOn (A : Set X) : Prop :=
    R ⊆ A ×ˢ A ∧ R.ReflexiveOn A ∧ R.Symmetric ∧ R.Transitive

def IsPreorderOn (A : Set X) : Prop :=
    R ⊆ A ×ˢ A ∧ R.ReflexiveOn A ∧ R.Transitive

def IsPartialOrderOn (A : Set X) : Prop :=
    R.IsPreorderOn A ∧ R.Antisymmetric

def IsStrictPartialOrderOn (A : Set X) : Prop :=
    R ⊆ A ×ˢ A ∧ R.Irreflexive ∧ R.Transitive

def IsTotalPreorderOn (A : Set X) : Prop :=
    R.IsPreorderOn A ∧ R.ConnexOn A

def IsTotalOrderOn (A : Set X) : Prop :=
    R.IsPartialOrderOn A ∧ R.ConnexOn A

def IsStrictTotalOrderOn (A : Set X) : Prop :=
    R.IsStrictPartialOrderOn A ∧ R.ConnectedOn A

end Relation
end Aim
