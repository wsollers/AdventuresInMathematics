import Parked.FormalConceptAnalysis.FormalConceptAnalysis
import Aim.OrderTheory.Inclusion
import Aim.SetTheory.Finite
import Aim.PeanoSystem.Interface.PeanoSystem

/-!
# Context and concept lattice

Ganter and Wille, §1.2 (pp. 23–35). Object and attribute quantifiers range
over the designated carriers. The two sorts may have different universes.
-/

namespace Aim

universe u v w z

namespace FormalContext

variable {Obj : Type u} {Attr : Type v} (K : FormalContext Obj Attr)

/-- The rectangles of the formal concepts recover incidence (p. 23). -/
theorem incidence_iff_exists_concept (g : Obj) (m : Attr) :
    (g, m) ∈ K.I ↔ ∃ c : K.FormalConcept, g ∈ c.extent ∧ m ∈ c.intent := by
  sorry

/-- Definition 23. Distinct objects have distinct rows and distinct attributes have distinct columns. -/
def IsClarified : Prop :=
  (∀ g ∈ K.G, ∀ h ∈ K.G, K.objDeriv {g} = K.objDeriv {h} → g = h) ∧
  (∀ m ∈ K.M, ∀ n ∈ K.M, K.attrDeriv {m} = K.attrDeriv {n} → m = n)

/-- Definition 24. Every object of the clarified context labels a join-irreducible. -/
def IsRowReduced : Prop :=
  K.IsClarified ∧ ∀ g (hg : g ∈ K.G), CompleteLattice.IsJoinIrreducible (K.objectConcept g hg)

/-- Definition 24, dual condition for columns. -/
def IsColumnReduced : Prop :=
  K.IsClarified ∧ ∀ m (hm : m ∈ K.M), CompleteLattice.IsMeetIrreducible (K.attributeConcept m hm)

def IsReduced : Prop := K.IsRowReduced ∧ K.IsColumnReduced

/-- Between two contexts, bijections of each carrier preserve and reflect incidence. -/
def IsIsomorphicTo {P : Type w} {Q : Type z} (H : FormalContext P Q) : Prop :=
  ∃ (f : {g // g ∈ K.G} → {h // h ∈ H.G}) (k : {m // m ∈ K.M} → {n // n ∈ H.M}),
    (∀ h, ∃ g, f g = h ∧ ∀ g', f g' = h → g' = g) ∧
    (∀ n, ∃ m, k m = n ∧ ∀ m', k m' = n → m' = m) ∧
    ∀ g m, (g.val, m.val) ∈ K.I ↔ ((f g).val, (k m).val) ∈ H.I

/-- The order context of Theorem 3. -/
def ofOrder (L : Type w) [PartialOrder L] : FormalContext L L where
  G := Set.univ
  M := Set.univ
  I := {p | p.1 ≤ p.2}
  incidence_subset := by sorry

/-- Proposition 12. The order restricted to the two sets of irreducibles. -/
def standard (L : Type w) [CompleteLattice L] : FormalContext L L where
  G := {x | CompleteLattice.IsJoinIrreducible x}
  M := {x | CompleteLattice.IsMeetIrreducible x}
  I := {p | CompleteLattice.IsJoinIrreducible p.1 ∧ CompleteLattice.IsMeetIrreducible p.2 ∧ p.1 ≤ p.2}
  incidence_subset := by sorry

theorem orderIsomorphic_ofOrder (L : Type w) [CompleteLattice L] :
    OrderIsomorphic L (ofOrder L).FormalConcept := by
  sorry

theorem standard_represents (L : Type w) [CompleteLattice L] (hL : (Set.univ : Set L).Finite) :
    (standard L).IsReduced ∧ OrderIsomorphic L (standard L).FormalConcept := by
  sorry

theorem reduced_isomorphic_standard (L : Type w) [CompleteLattice L]
    (hL : (Set.univ : Set L).Finite) (hK : K.IsReduced) (h : OrderIsomorphic L K.FormalConcept) :
    K.IsIsomorphicTo (standard L) := by
  sorry

/-- Definition 25. A maximal object intent among rows omitting the attribute. -/
def DownArrow (g : Obj) (m : Attr) : Prop :=
  g ∈ K.G ∧ m ∈ K.M ∧ (g, m) ∉ K.I ∧
    ∀ h ∈ K.G, K.objDeriv {g} < K.objDeriv {h} → (h, m) ∈ K.I

/-- Definition 25. A maximal attribute extent among columns omitting the object. -/
def UpArrow (g : Obj) (m : Attr) : Prop :=
  g ∈ K.G ∧ m ∈ K.M ∧ (g, m) ∉ K.I ∧
    ∀ n ∈ K.M, K.attrDeriv {m} < K.attrDeriv {n} → (g, n) ∈ K.I

def DoubleArrow (g : Obj) (m : Attr) : Prop := K.DownArrow g m ∧ K.UpArrow g m

/-- Proposition 13(a,b). -/
theorem joinIrreducible_iff_downArrow (g : Obj) (hg : g ∈ K.G) :
    CompleteLattice.IsJoinIrreducible (K.objectConcept g hg) ↔ ∃ m, K.DownArrow g m := by
  sorry

theorem meetIrreducible_iff_upArrow (m : Attr) (hm : m ∈ K.M) :
    CompleteLattice.IsMeetIrreducible (K.attributeConcept m hm) ↔ ∃ g, K.UpArrow g m := by
  sorry

/-- Definition 26. Extend each nonincidence in both directions, preserving the stated inclusions. -/
def IsDoublyFounded : Prop :=
  ∀ g ∈ K.G, ∀ m ∈ K.M, (g, m) ∉ K.I →
    (∃ n, K.UpArrow g n ∧ K.attrDeriv {m} ⊆ K.attrDeriv {n}) ∧
    (∃ h, K.DownArrow h m ∧ K.objDeriv {g} ⊆ K.objDeriv {h})

/-- Proposition 14(a). -/
theorem doublyFounded_of_finite (hG : K.G.Finite) (hM : K.M.Finite) : K.IsDoublyFounded := by
  sorry

/-- Proposition 14(b). Exclude infinite strictly increasing rows and columns. -/
theorem doublyFounded_of_no_increasing_chains {N : Type w} [PeanoSystem N]
    (hG : ¬ ∃ f : N → {g // g ∈ K.G}, ∀ i,
      K.objDeriv {(f i).val} < K.objDeriv {(f (PeanoSystem.succ i)).val})
    (hM : ¬ ∃ f : N → {m // m ∈ K.M}, ∀ i,
      K.attrDeriv {(f i).val} < K.attrDeriv {(f (PeanoSystem.succ i)).val}) :
    K.IsDoublyFounded := by
  sorry

/-- Proposition 14(c). The irreducibles generate in their respective orders. -/
theorem irreducibles_dense (hK : K.IsDoublyFounded) :
    CompleteLattice.IsSupremumDense {c : K.FormalConcept | CompleteLattice.IsJoinIrreducible c} ∧
    CompleteLattice.IsInfimumDense {c : K.FormalConcept | CompleteLattice.IsMeetIrreducible c} := by
  sorry

/-- Proposition 14(d). The double arrow retains the object in the first case
and the attribute in the second. -/
theorem doubleArrow_of_downArrow (hK : K.IsDoublyFounded) {g : Obj} {m : Attr}
    (h : K.DownArrow g m) : ∃ n, K.DoubleArrow g n := by
  sorry

theorem doubleArrow_of_upArrow (hK : K.IsDoublyFounded) {g : Obj} {m : Attr}
    (h : K.UpArrow g m) : ∃ h, K.DoubleArrow h m := by
  sorry

/-- Proposition 13(c,d), with the weaker hypothesis supplied by Proposition 14. -/
theorem joinIrreducible_iff_doubleArrow (hK : K.IsDoublyFounded) (g : Obj) (hg : g ∈ K.G) :
    CompleteLattice.IsJoinIrreducible (K.objectConcept g hg) ↔ ∃ m, K.DoubleArrow g m := by
  sorry

theorem meetIrreducible_iff_doubleArrow (hK : K.IsDoublyFounded) (m : Attr) (hm : m ∈ K.M) :
    CompleteLattice.IsMeetIrreducible (K.attributeConcept m hm) ↔ ∃ g, K.DoubleArrow g m := by
  sorry

/-- Proposition 15. Lattice double foundedness passes to any presenting context. -/
theorem doublyFounded_of_conceptLattice
    (h : CompleteLattice.IsDoublyFounded K.FormalConcept) : K.IsDoublyFounded := by
  sorry

/-- Proposition 15, second assertion in contrapositive form. -/
theorem doublyFounded_of_orderContext (L : Type w) [CompleteLattice L]
    (h : (ofOrder L).IsDoublyFounded) : CompleteLattice.IsDoublyFounded L := by
  sorry

/-- Restrict a context to selected objects and attributes. -/
def restrict (A : Set Obj) (B : Set Attr) : FormalContext Obj Attr where
  G := K.G ∩ A
  M := K.M ∩ B
  I := K.I ∩ (A ×ˢ B)
  incidence_subset := by sorry

/-- Keeping representatives of all rows and columns preserves the lattice (p. 24). -/
theorem orderIsomorphic_restrict_of_representatives (A : Set Obj) (B : Set Attr)
    (hA : A ⊆ K.G) (hB : B ⊆ K.M)
    (hr : ∀ g ∈ K.G, ∃ h ∈ A, K.objDeriv {h} = K.objDeriv {g})
    (hc : ∀ m ∈ K.M, ∃ n ∈ B, K.attrDeriv {n} = K.attrDeriv {m}) :
    OrderIsomorphic K.FormalConcept (K.restrict A B).FormalConcept := by
  sorry

/-- Keep the irreducible rows and columns of the clarified context (p. 27). -/
def reduction : FormalContext Obj Attr :=
  K.restrict {g | ∃ hg : g ∈ K.G, CompleteLattice.IsJoinIrreducible (K.objectConcept g hg)}
    {m | ∃ hm : m ∈ K.M, CompleteLattice.IsMeetIrreducible (K.attributeConcept m hm)}

theorem reduced_representation (hc : K.IsClarified) (hf : K.IsDoublyFounded) :
    K.reduction.IsReduced ∧ OrderIsomorphic K.FormalConcept K.reduction.FormalConcept := by
  sorry

/-- Proposition 14(c), extension of the standard-context representation on p. 32. -/
theorem standard_of_doublyFounded (hf : K.IsDoublyFounded) :
    (standard K.FormalConcept).IsReduced ∧
      OrderIsomorphic K.FormalConcept (standard K.FormalConcept).FormalConcept := by
  sorry

theorem reduced_isomorphic_standard_of_doublyFounded (hf : K.IsDoublyFounded)
    (hr : K.IsReduced) : K.IsIsomorphicTo (standard K.FormalConcept) := by
  sorry

/-- The finitary closure condition on extents at the end of §1.2 (pp. 33–34). -/
def IsAlgebraic : Prop :=
  ∀ A : Set Obj, A ⊆ K.G →
    (∀ E : Set Obj, E.Finite → E ⊆ A → K.attrDeriv (K.objDeriv E) ⊆ A) →
    K.attrDeriv (K.objDeriv A) = A

/-- The dual finitary condition on intents. -/
def IsCoalgebraic : Prop := K.transpose.IsAlgebraic

end FormalContext

end Aim
