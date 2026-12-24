# Book 2 — Set Theory

## Reading notes

- Herbert B. Enderton, *Elements of Set Theory* (`EndertonElementsSetTheory`).
  Use Chapter 1 for the informal introduction and Chapter 2 as the starting
  point for the axioms. Enderton is the primary reading.
- Paul R. Halmos, *Naive Set Theory* (`HalmosNaiveSetTheory`).
  Read alongside Enderton. Compare how each motivates an axiom and how soon
  the reader gets to use it.

The keys are from the [project bibliography](../../../all-repos.bib).
Check the edition and page when citing a passage. The
[Lean reading guide](../../../Aim/SetTheory/READINGS.MD) maps the readings to files.

## Chapter plan

[Chapter 1 — Preliminaries](chapter-01/index.tex) opens with
[Mathematical Sets](chapter-01/sets.tex). The logic paragraph introduces
first-order logic with equality. Russell's paradox motivates
Separation. The letters in *banana* illustrate membership, listing elements
and reading set-builder notation. Comparing the letters of *banana* and
*ban* raises the question of equality.

[Chapter 2 — Axiom of Extensionality](chapter-02/index.tex) takes up the
question of equality. [Leibniz's law and Extensionality](chapter-02/axiom.tex)
explain the two directions in the [membership diagram](chapter-02/figure-extensionality.tex) adapted
from the previous series under the [BSD licence](../../common/LICENSE.md).
The [laws of equality](chapter-02/equality.tex) form one theorem in three
parts. The [identity theorems](../../../Aim/IdentityAndEquality/Theorems/Identity.lean)
are the Lean counterparts. In the book, reflexivity is a logical axiom
and substitution is a first-order schema.
The [consequences](chapter-02/consequences.tex) introduce inclusion and
prove its transitivity and the criterion of equality by mutual inclusion. The
[generic Lean statements](../../../Aim/SetTheory/Theorems/Subset.lean) give the proof order.

Add [notation and glossary entries](../../README.md#notation-and-glossary)
at first use. Both reference sections follow the chapters.

Give each axiom or axiom schema its own chapter. Open with the question
it answers. State the axiom and identify what becomes possible. For an
operation, establish existence and uniqueness where appropriate, introduce
the notation, and give the membership law. For Extensionality, the payoff
is a method for proving equality. Use remarks to identify the principles
needed in each direction. Close with an example and a question that
illustrates what the current assumptions leave open.

Follow with the generic results that can now be proved. Write the arguments
in prose against their Lean declarations. Name earlier assumptions each
argument needs. If a result needs a later axiom, introduce it when that last
prerequisite is available. Keep further variants in the companion.

### Chapter 2 theorem plan

The chapter concerns **given sets**. Its central distinction is between
uniqueness and existence. The Lean statements precede the exposition.
The new declarations below retain learner proof holes.

1. **Equality by membership.** Bring the two directions in the diagram
   together in one display, $A=B\iff\forall x\,(x\in A\leftrightarrow x\in B)$.
   The forward implication is substitution. The reverse implication is
   [ZFC Extensionality](../../../Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean)
   or, generically, [Aim.Set.ext](../../../Aim/SetTheory/Set.lean).
   The combined statement is [Aim.Set.ext_iff](../../../Aim/SetTheory/Theorems/Membership.lean).
2. **Properties of equality.** Keep reflexivity, symmetry and transitivity
   as parts i), ii) and iii) of [one theorem](chapter-02/equality.tex).
   These are consequences of the logical principles of equality.
3. **Using inclusion.** After [the definition](chapter-02/consequences.tex),
   state once that $x\in A$ and $A\subseteq B$ imply $x\in B$. This is how
   [subset_def](../../../Aim/SetTheory/Theorems/Membership.lean) is applied.
   In [Subset.lean](../../../Aim/SetTheory/Theorems/Subset.lean),
   `mem_of_mem_of_subset` and `mem_of_subset_of_mem` differ only in the
   order of their hypotheses. Both have open learner proofs.
4. **Properties of inclusion.** Keep reflexivity in prose and the transitivity
   theorem. Name the implication from mutual inclusion to equality
   **antisymmetry**. The [inclusion order](../../../Aim/OrderTheory/Inclusion.lean)
   uses `subset_refl`, `subset_trans` and `subset_antisymm` together.
   Of these three properties only antisymmetry requires Extensionality.
5. **Equality by mutual inclusion.** Retain the existing biconditional.
   The Lean proof of `eq_iff_subset_and_subset` invokes `subset_antisymm`
   in the reverse direction. One proof in the text suffices for both results.
6. **Uniqueness from a membership condition.** The
   [corollary and examples](chapter-02/uniqueness.tex) treat enumeration
   and the empty set conditionally. The closing questions motivate the
   empty set and Pairing.

#### Proof style

State the goal, introduce the hypotheses, and identify the inference that
establishes the conclusion. For a biconditional, mark the forward and
reverse implications with $\Longrightarrow$ and $\Longleftarrow$.
When proving a particular set equality by mutual inclusion, establish
$A\subseteq B$ and $B\subseteq A$ separately. Conclude by antisymmetry.

#### Uniqueness corollary

Fix a formula $P(x)$ with parameters independent of the candidate sets.
For any sets $A$ and $B$,

$$
\bigl[\forall x\,(x\in A\leftrightarrow P(x))\bigr]\land
\bigl[\forall x\,(x\in B\leftrightarrow P(x))\bigr]\implies A=B.
$$

This is a schema in the first-order language.
[Aim.Set.eq_of_same_mem_spec](../../../Aim/SetTheory/Theorems/Membership.lean)
takes the two membership specifications as hypotheses. No existence
assumption about a set-builder operation is needed. The corollary supplies the uniqueness step
for the empty set, unordered pairs, unions, power sets and Separation.

#### Associated Theorems

The [companion statement](associated-theorems/chapter-02/counterexamples.tex)
combines `Aim.Set.not_subset_iff_exists_mem_notMem` and
`Aim.Set.ne_iff_exists_distinguishing_element` from
[Subset.lean](../../../Aim/SetTheory/Theorems/Subset.lean). Move the
relevant part into the main text if a later argument depends on it.

1. $\neg(A\subseteq B)$ if and only if some $x$ belongs to $A$ and not to $B$.
2. $A\ne B$ if and only if some $x$ belongs to exactly one of $A$ and $B$.

Extracting a witness in these formulations uses classical logic. In the
second part, passing from inequality to a disagreement in membership
also uses Extensionality. A single witness refutes equality by substitution
alone.

#### Scope and evidence

The compiled [proof map](../../../scripts/ProofMap.lean) for this survey
showed 84 theorem bodies directly citing `Aim.Set.ext` across 14 modules.
The two membership rules together had ten direct uses. These are direct
references in named declarations, including those with open dependencies.
The [bounded ZFC model](../../../Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean)
uses Separation for comprehension and Extensionality for equality.

Keep the pair example conditional until Pairing supplies existence.
Leave proper inclusion and the partial-order formulation for Book 3.
Reserve the laws of individual set operations for the chapters that
introduce them.

### Example for the Pairing chapter

The [axiomatic construction](../../../Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean)
has `Aim.ZFCSet.Pairing`, `Aim.ZFCSet.pair` and `Aim.ZFCSet.mem_pair`.
Pairing supplies existence. Extensionality gives uniqueness.

The [generic pair theorems](../../../Aim/SetTheory/Theorems/Pair.lean)
give the corresponding membership law (`Aim.Set.mem_pair_iff`) and the
result that order makes no difference (`Aim.Set.pair_comm`). The latter
uses extensionality and the membership law. That is the argument to explain
once the chapter has both ingredients.

Keep the two settings explicit. The [generic interface](../../../Aim/SetTheory/SetInterface.lean)
provides comprehension over a fixed type. A proof using that interface
does not by itself establish which ZFC axioms suffice.
