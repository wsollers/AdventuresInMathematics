import Aim.SetTheory.Theorems.Membership
import Aim.Relations.Graph.Interface.FunctionGraph
import Aim.Relations.Relation.Interface.Relation
import Aim.Relations.Functions.Interface.Function

/-!
# The graph of a function

Statements are exercises for the learner, ordered by dependency.

The file answers one question: which relations are graphs of functions? The
answer is the relations that are total and single-valued, and each of them
is the graph of exactly one function.

* `mem_graph_iff`: membership.
* `graph_singleValued`, `graph_total`: a graph has both properties.
* `graph_injective`: uniqueness. Two functions with the same graph are
  equal.
* `Relation.exists_graph_eq`: existence. A total single-valued relation is
  the graph of a function.
* `Relation.total_and_singleValued_iff`: the two directions together.

The use: to define a function by its pairs, build the set of pairs `R`,
prove `R.Total` and `R.SingleValued`, and take the function that
`Relation.exists_graph_eq` gives. The iteration theorem for a Peano system
is proved this way, with `R` a generated set.

Throughout, `X` and `Y` are types, `f` and `g` are functions from `X` to
`Y`, `R` is a relation between elements of `X` and elements of `Y`, `x` is
an element of `X` and `y` is an element of `Y`.

Sources: Feferman, *The Number Systems*, §2.3, (2:3-32) and (2:3-33),
p. 47; Enderton, *Elements of Set Theory*, chapter 3, p. 42.
-/

namespace Aim

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- A pair `(x, y)` belongs to the graph of `f` exactly when `y = f x`.

For a pair `p` that is not written out, use `x := p.1` and `y := p.2`. -/
theorem mem_graph_iff {f : X → Y} {x : X} {y : Y} :
    (x, y) ∈ graph f ↔ y = f x := by
    unfold graph
    exact Set.mem_setOf_iff

/-- The graph of a function is single-valued. -/
theorem graph_singleValued (f : X → Y) :
    (graph f).SingleValued := by
    intro x y₁ y₂ h₁ h₂
    rw [mem_graph_iff] at h₁ h₂
    exact h₁.trans h₂.symm

/-- The graph of a function is total. -/
theorem graph_total (f : X → Y) :
    (graph f).Total := by
    intro x
    exact ⟨f x, mem_graph_iff.mpr rfl⟩

/-- **Uniqueness.** Two functions with the same graph are equal. -/
theorem graph_injective {f g : X → Y}
    (h : graph f = graph g) :
    f = g := by
    funext x
    have hx : (x, f x) ∈ graph f := mem_graph_iff.mpr rfl
    rw [h] at hx
    exact mem_graph_iff.mp hx

namespace Relation

/-- A relation is total and single-valued exactly when it is the graph of a
function. -/
theorem total_and_singleValued_iff {R : Relation X Y} :
    R.Total ∧ R.SingleValued ↔ ∃ f : X → Y, graph f = R := by
    --rw [Total, SingleValued]
    constructor
    . -- (⇒) a total single-valued relation is the graph of a function
        intro hboth
        sorry
    · -- (⇐) the graph of a function is total and single-valued
        intro hF
        obtain ⟨f, hf⟩ := hF
        rw [← hf]
        constructor
        · exact graph_total f
        · exact graph_singleValued f

/-- **Existence.** A total single-valued relation is the graph of a
function.

The function sends `x` to the one `y` with `(x, y) ∈ R`. This is unique
choice: a value is produced from a proof that exactly one exists, and no
selection among alternatives is made. In Lean, `Classical.choose h` is a
witness of `h : ∃ y, p y`, and `Classical.choose_spec h` is the proof that
the witness satisfies `p`. -/
theorem exists_graph_eq {R : Relation X Y}
    (hT : R.Total) (hS : R.SingleValued) :
    ∃ f : X → Y, graph f = R := by
    have f := total_and_singleValued_iff.mp (And.intro hT hS)
    exact f

end Relation

theorem graph_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    (g : Y → Z) (f : X → Y) :
    graph (g ∘ f) = (graph g).comp (graph f) := by
    sorry

theorem graph_injective_iff (f : X → Y) :
    (graph f).Injective ↔ ∀ a b, f a = f b → a = b := by
    sorry

theorem graph_surjectiveOn_univ_iff [SetModel Y] (f : X → Y) :
    (graph f).SurjectiveOn Set.univ ↔ ∀ y, ∃ x, f x = y := by
    sorry

theorem mem_kernel_iff [SetModel (Y × X)] [SetModel (X × X)] (f : X → Y) (a b : X) :
    (a, b) ∈ kernel f ↔ f a = f b := by
    sorry

end Aim
