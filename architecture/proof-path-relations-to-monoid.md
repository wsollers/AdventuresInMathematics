# Theorems to prove, from relations to the multiplicative monoid

Made 26 December 2026 from the compiled project, at commit `167378a`. It has
the 350 open theorems from [Aim/Relations](../Aim/Relations/RelationsAggregator.lean)
to the monoid `(N, 1, ·)`, each listed once.

- **The main path** has 116 theorems, numbered in the order to prove them.
- **Extra practice** has the other 234, for when a topic needs more work.

Go down the numbers and tick a box when its `sorry` is gone. "Can use" names
earlier theorems on the path that are likely to help.

**What is exact.** Lean gave the list of open theorems. A script checked that
each is here once, that "can use" never points forward, and that the file of
each theorem can see the ones it can use. **What is a reading.** Which theorems
are on the main path, and what each can use, were chosen by Claude from the
statements. The main path is meant to stand without the extra practice, but no
proof was written to test that.

**The two monoids can be done at any time.** The laws of `+` and `*` on N are
already proved, so numbers 103 and 116 need nothing from parts 1 to 7. The
parts before them explain what the statements say.

**Before part 1.** Membership in a union, a product and so on is already
proved, in [Membership](../Aim/SetTheory/Theorems/Membership.lean) and
[Product](../Aim/SetTheory/Theorems/Product.lean). Six short set lemmas make
a good warm-up:

- [x] `Set.ext_iff`, in Membership (26 December 2026)
- [x] `Set.eq_of_same_mem_spec`, in Membership (26 December 2026)
- [x] `Set.mem_of_mem_of_subset`, in [Subset](../Aim/SetTheory/Theorems/Subset.lean) (26 December 2026)
- [x] `Set.mem_of_subset_of_mem`, in Subset (26 December 2026)
- [x] `Set.not_subset_iff_exists_mem_notMem`, in Subset (26 December 2026)
- [x] `Set.ne_iff_exists_distinguishing_element`, in Subset (26 December 2026)

Not counted: the unnamed examples left open in
[BareSet](../Aim/Algebra/Structures/BareSet.lean) and
[PointedSet](../Aim/Algebra/Structures/PointedSet.lean). The order for the rest
of the project is in [proof-order.md](proof-order.md).

| Part | Main path | Extra practice |
|---|---:|---:|
| 1. Pairs and graphs | 1 to 14 | 61 |
| 2. Composition, and the first monoid | 15 to 21 | 11 |
| 3. Relations and equivalence relations | 22 to 35 | 49 |
| 4. Graphs that are functions | 36 to 51 | 37 |
| 5. Correspondences, functions and mappings | 52 to 71 | 31 |
| 6. Laws of composition | 72 to 88 | 21 |
| 7. Special elements | 89 to 100 | 15 |
| 8. The two monoids on N | 101 to 116 | 9 |

## 1. Pairs and graphs

A graph is a set of pairs. These say what it means to belong to each thing built from one.

In [Product](../Aim/Relations/Product/Theorems/Product.lean):

- [x] **1.** `productSymmetry_twice`: swapping a pair twice gives it back.
- [x] **2.** `productSymmetry_eq_self_iff`: a pair equals its swap exactly when its coordinates are equal.

In [Theorems/Graph/](../Aim/Relations/Graph/Theorems/Graph/GraphAggregator.lean). All of numbers 3 to 14 were
proved by 1 January 2027, and the file Graph.lean was split that day into
[Predicate](../Aim/Relations/Graph/Theorems/Graph/Predicate.lean) (3),
[DomainRange](../Aim/Relations/Graph/Theorems/Graph/DomainRange.lean) (4, 5),
[Inverse](../Aim/Relations/Graph/Theorems/Graph/Inverse.lean) (6, 7),
[Image](../Aim/Relations/Graph/Theorems/Graph/Image.lean) (8 to 10),
[Comp](../Aim/Relations/Graph/Theorems/Graph/Comp.lean) (11, 12),
[Restrict](../Aim/Relations/Graph/Theorems/Graph/Restrict.lean) (13) and
[Kernel](../Aim/Relations/Graph/Theorems/Graph/Kernel.lean) (14):

- [x] **3.** `Graph.mem_ofPredicate_iff`: membership in the graph of a predicate.
- [x] **4.** `Graph.mem_domain_iff`: `x` is in the domain when it has an output.
- [x] **5.** `Graph.mem_range_iff`: `y` is in the range when it has an input.
- [x] **6.** `Graph.mem_inverse_iff`: `(y, x)` is in the inverse exactly when `(x, y)` is in the graph.
- [x] **7.** `Graph.inverse_inverse`: the inverse of the inverse is the graph. Can use 6.
- [x] **8.** `Graph.mem_image_iff`: membership in an image.
- [x] **9.** `Graph.mem_sectionAt_iff`: membership in a section.
- [x] **10.** `Graph.mem_fiber_iff`: membership in a fiber.
- [x] **11.** `Graph.mem_comp_iff`: `(x, z)` is in the composite when some `y` joins them.
- [x] **12.** `Graph.image_comp`: the image under a composite is the image of the image. Can use 8, 11.
- [x] **13.** `Graph.mem_restrict_iff`: membership in a restriction.
- [x] **14.** `Graph.mem_kernel_iff`: two inputs are in the kernel when they share an output. Can use 6, 11.

**Extra practice**, in file order:

- [Theorems/Graph/](../Aim/Relations/Graph/Theorems/Graph/GraphAggregator.lean) (37, all proved by 1 January 2027): `Graph.toPredicate_ofPredicate`, `Graph.ofPredicate_toPredicate`, `Graph.subset_domain_prod_range`, `Graph.subset_prod_iff`, `Graph.domain_union`, `Graph.range_union`, `Graph.domain_inter_subset`, `Graph.range_inter_subset`, `Graph.subset_domain_sdiff`, `Graph.subset_range_sdiff`, `Graph.productSymmetry_mem_inverse_iff`, `Graph.domain_inverse`, `Graph.range_inverse`, `Graph.inverse_prod`, `Graph.inverse_subset_inverse_iff`, `Graph.inverse_order_isomorphism`, `Graph.inverse_union`, `Graph.inverse_inter`, `Graph.inverse_sdiff`, `Graph.mem_preimage_iff`, `Graph.sectionAt_eq_image_singleton`, `Graph.fiber_eq_preimage_singleton`, `Graph.preimage_eq_image_inverse`, `Graph.preimage_fun_eq_image_inverse`, `Graph.preimage_inverse_eq_image`, `Graph.fiber_eq_sectionAt_inverse`, `Graph.range_eq_image_univ`, `Graph.domain_eq_preimage_univ`, `Graph.image_eq_range_inter_prod`, `Graph.preimage_eq_domain_inter_prod`, `Graph.subset_preimage_image`, `Graph.preimage_comp`, `Graph.domain_comp`, `Graph.range_comp`, `Graph.domain_restrict`, `Graph.range_restrict`, `Graph.domain_kernel`
- [ImageSetOperations](../Aim/Relations/Graph/Theorems/ImageSetOperations.lean) (24): `Graph.image_mono`, `Graph.preimage_mono`, `Graph.image_empty`, `Graph.preimage_empty`, `Graph.image_union`, `Graph.preimage_union`, `Graph.image_inter_subset`, `Graph.preimage_inter_subset`, `Graph.subset_image_sdiff`, `Graph.subset_preimage_sdiff`, `Graph.subset_image_symmDiff`, `Graph.subset_preimage_symmDiff`, `Graph.range_sdiff_image_subset_image_compl`, `Graph.domain_sdiff_preimage_subset_preimage_compl`, `Graph.image_iUnion`, `Graph.preimage_iUnion`, `Graph.image_iInter_subset`, `Graph.preimage_iInter_subset`, `Graph.image_biUnion`, `Graph.preimage_biUnion`, `Graph.image_biInter_subset`, `Graph.preimage_biInter_subset`, `Graph.image_eq_biUnion_sectionAt`, `Graph.preimage_eq_biUnion_fiber`

## 2. Composition, and the first monoid

Composition is associative and the diagonal is its identity. So the relations on a set form a monoid, which is the pattern the two monoids on N repeat.

In [Composition](../Aim/Relations/Graph/Theorems/Composition.lean):

- [ ] **15.** `Graph.inverse_comp`: the inverse of a composite is the composite of the inverses, in the other order. Can use 6, 11.
- [ ] **16.** `Graph.comp_assoc`: composition is associative. Can use 11.
- [ ] **17.** `Graph.comp_diagonal`: composing with the diagonal on the right changes nothing, if the domain is covered. Can use 4, 11.
- [ ] **18.** `Graph.diagonal_comp`: the same on the left, if the range is covered. Can use 5, 11.
- [ ] **19.** `Graph.comp_diagonal_univ`: the full diagonal is a right identity. Can use 17.
- [ ] **20.** `Graph.diagonal_univ_comp`: the full diagonal is a left identity. Can use 18.

In [RelationAlgebra](../Aim/Relations/Relation/Theorems/RelationAlgebra.lean):

- [ ] **21.** `Relation.composition_monoid`: composition is associative and has an identity. Can use 16, 19, 20.

**Extra practice**, in file order:

- [Composition](../Aim/Relations/Graph/Theorems/Composition.lean) (7): `Graph.domain_diagonal`, `Graph.range_diagonal`, `Graph.inverse_diagonal`, `Graph.diagonal_subset_prod`, `Graph.inverse_subset_prod`, `Graph.comp_subset_prod`, `Graph.comp_mono`
- [RelationAlgebra](../Aim/Relations/Relation/Theorems/RelationAlgebra.lean) (4): `Relation.booleanAlgebraLaws`, `Relation.inverse_involutive_antiAutomorphism`, `Relation.comp_distributiveOver_union`, `Relation.tarski_law`

## 3. Relations and equivalence relations

A relation is a graph read as a statement about two elements. The properties of a relation become inclusions between graphs.

In [Relation](../Aim/Relations/Relation/Theorems/Relation.lean):

- [ ] **22.** `Relation.mem_ofPredicate_iff`: `(x, y)` is in the relation of `P` exactly when `P x y`.
- [ ] **23.** `Relation.ext`: two relations with the same pairs are equal.
- [ ] **24.** `Relation.toPredicate_ofPredicate`: predicate to relation and back. Can use 22.
- [ ] **25.** `Relation.ofPredicate_toPredicate`: relation to predicate and back. Can use 22, 23.

In [Properties](../Aim/Relations/Relation/Theorems/Properties.lean):

- [ ] **26.** `Relation.symmetric_iff_inverse_subset`: symmetric means the inverse is contained in the relation. Can use 6.
- [ ] **27.** `Relation.symmetric_iff_inverse_eq`: symmetric means the inverse is the relation. Can use 6, 26.
- [ ] **28.** `Relation.transitive_iff_comp_subset`: transitive means the composite with itself is contained in the relation. Can use 11.
- [ ] **29.** `Relation.reflexiveOn_iff_id_subset`: reflexive on `A` means the diagonal of `A` is contained in the relation.
- [ ] **30.** `Relation.kernel_symmetric`: a kernel is symmetric. Can use 14.
- [ ] **31.** `Relation.kernel_reflexiveOn_domain`: a kernel is reflexive on the domain. Can use 4, 14.
- [ ] **32.** `Relation.kernel_isEquivalenceOn_domain`: the kernel of a single-valued graph is an equivalence relation. Can use 14, 30, 31.

In [Equivalence](../Aim/Relations/Equivalence/Equivalence.lean):

- [ ] **33.** `Relation.mem_classes_iff`: membership in the set of classes.
- [ ] **34.** `Relation.canonicalMap_eq_iff`: two elements have the same class exactly when they are related.
- [ ] **35.** `Relation.canonicalMap_surjective`: every class is the class of some element. Can use 33.

**Extra practice**, in file order:

- [Relation](../Aim/Relations/Relation/Theorems/Relation.lean) (5): `Relation.ofPredicate_eq_graph_ofPredicate_uncurry`, `Relation.toPredicate_eq_curry_graph_toPredicate`, `Relation.subset_iff_toPredicate`, `Relation.toPredicate_union`, `Relation.toPredicate_inter`
- [Properties](../Aim/Relations/Relation/Theorems/Properties.lean) (34): `Relation.asymmetric_iff_inter_inverse_eq_empty`, `Relation.rightEuclidean_iff_comp_inverse_subset`, `Relation.leftEuclidean_iff_inverse_comp_subset`, `Relation.symmetric_prod_iff`, `Relation.irreflexive_iff_inter_id_eq_empty`, `Relation.antisymmetric_iff_inter_inverse_subset_id`, `Relation.connectedOn_iff_off_diagonal_subset`, `Relation.connexOn_iff_prod_subset`, `Relation.isToleranceOn_iff_union_subset`, `Relation.isPartialEquivalenceOn_iff_union_subset`, `Relation.symmetric_and_transitive_iff_inverse_comp_eq`, `Relation.isEquivalenceOn_iff_union_subset`, `Relation.isEquivalenceOn_iff_id_union_inverse_comp_eq`, `Relation.isPreorderOn_iff_union_subset`, `Relation.isPartialOrderOn_iff_union_diff_eq_empty`, `Relation.isStrictPartialOrderOn_iff_algebraic`, `Relation.isTotalPreorderOn_iff_algebraic`, `Relation.isTotalOrderOn_iff_algebraic`, `Relation.isStrictTotalOrderOn_iff_algebraic`, `Relation.asymmetric_iff_irreflexive_and_antisymmetric`, `Relation.asymmetric_of_irreflexive_of_transitive`, `Relation.inverse_rightEuclidean_iff`, `Relation.inverse_leftEuclidean_iff`, `Relation.id_subset_of_isEquivalenceOn`, `Relation.connexOn_iff_reflexiveOn_and_connectedOn`, `Relation.reflexiveOn_field_of_symmetric_of_transitive`, `Relation.isEquivalenceOn_field_of_symmetric_of_transitive`, `Relation.isEquivalenceOn_iff_reflexiveOn_and_rightEuclidean`, `Relation.isEquivalenceOn_iff_reflexiveOn_and_leftEuclidean`, `Relation.isStrictTotalOrderOn_iff_asymmetric_transitive_connectedOn`, `Relation.subset_symmetricClosure`, `Relation.symmetricClosure_symmetric`, `Relation.symmetricClosure_least`, `Relation.kernel_isToleranceOn_domain`
- [RelationsOnRelations](../Aim/Relations/Relation/Theorems/RelationsOnRelations.lean) (10): `Relation.mem_between_iff`, `Relation.between_univ_univ`, `Relation.mem_inclusion_iff`, `Relation.mem_sameDomain_iff`, `Relation.mem_sameRange_iff`, `Relation.inclusion_isPartialOrderOn`, `Relation.sameDomain_isEquivalenceOn`, `Relation.sameRange_isEquivalenceOn`, `Relation.mem_sameSymmetricClosure_iff`, `Relation.sameSymmetricClosure_isEquivalenceOn`

## 4. Graphs that are functions

Total means at least one output, single-valued means at most one. Together they say that a graph is a function.

In [FunctionGraph](../Aim/Relations/Graph/Theorems/FunctionGraph.lean):

- [ ] **36.** `Graph.total_iff_inverse_surjective`: total means the inverse is surjective. Can use 6.
- [ ] **37.** `Graph.surjective_iff_inverse_total`: surjective means the inverse is total. Can use 6.
- [ ] **38.** `Graph.singleValued_iff_inverse_injective`: single-valued means the inverse is injective. Can use 6.
- [ ] **39.** `Graph.injective_iff_inverse_singleValued`: injective means the inverse is single-valued. Can use 6.
- [ ] **40.** `Graph.totalOn_univ_iff`: total on every element is total.
- [ ] **41.** `Graph.Total.comp`: a composite of total graphs is total. Can use 11.
- [ ] **42.** `Graph.SingleValued.comp`: a composite of single-valued graphs is single-valued. Can use 11.
- [ ] **43.** `Graph.Surjective.comp`: a composite of surjective graphs is surjective. Can use 11.
- [ ] **44.** `Graph.Injective.comp`: a composite of injective graphs is injective. Can use 11.
- [ ] **45.** `Graph.isFunctionGraph_univ_iff`: on whole types a function graph is a total, single-valued graph. Can use 40.
- [ ] **46.** `Graph.IsFunctionGraph.inverse_iff`: when the inverse of a function graph is a function graph. Can use 6.
- [ ] **47.** `Graph.bijectiveOn_iff_function_graphs`: a bijection is a function graph whose inverse is one too. Can use 46.

In [Graph](../Aim/Relations/Functions/Theorems/Graph.lean):

- [ ] **48.** `Relation.total_and_singleValued_iff`: a total, single-valued relation is the graph of a Lean function.
- [ ] **49.** `graph_comp`: the graph of a composite is the composite of the graphs.
- [ ] **50.** `graph_injective_iff`: the graph is injective exactly when the function is.
- [ ] **51.** `graph_surjectiveOn_univ_iff`: the graph is surjective exactly when the function is.

**Extra practice**, in file order:

- [FunctionGraph](../Aim/Relations/Graph/Theorems/FunctionGraph.lean) (30): `Graph.bijective_iff_inverse_bijective`, `Graph.totalOn_iff_inverse_surjectiveOn`, `Graph.surjectiveOn_iff_inverse_totalOn`, `Graph.bijective_iff_total_singleValued_both_ways`, `Graph.totalOn_iff_subset_domain`, `Graph.surjectiveOn_iff_subset_range`, `Graph.surjectiveOn_univ_iff`, `Graph.total_iff_domain_eq_univ`, `Graph.surjective_iff_range_eq_univ`, `Graph.total_iff_sections_nonempty`, `Graph.surjective_iff_fibers_nonempty`, `Graph.singleValued_iff_sections_atMostOne`, `Graph.injective_iff_fibers_atMostOne`, `Graph.bijective_iff_sections_fibers_singleton`, `Graph.total_iff_diagonal_subset_inverse_comp`, `Graph.injective_iff_inverse_comp_subset_diagonal`, `Graph.surjective_iff_diagonal_subset_comp_inverse`, `Graph.singleValued_iff_comp_inverse_subset_diagonal`, `Graph.bijective_iff_composites_eq_diagonals`, `Graph.Bijective.comp`, `Graph.total_and_singleValued_iff_existsUnique`, `Graph.isFunctionGraph_iff`, `Graph.isFunctionGraph_iff_domain_range_singleValued`, `Graph.bijectiveOn_univ_iff`, `Graph.bijectiveOn_iff_inverse_bijectiveOn`, `Graph.BijectiveOn.preimage_image`, `Graph.BijectiveOn.image_preimage`, `Graph.Bijective.preimage_image`, `Graph.Bijective.image_preimage`, `Graph.Bijective.image_preimage_inverse`
- [Graph](../Aim/Relations/Functions/Theorems/Graph.lean) (1): `mem_kernel_iff`
- [Image](../Aim/Relations/Functions/Theorems/Image.lean) (6): `mem_range_iff`, `mem_image_iff`, `mem_preimage_iff`, `range_eq_image_univ`, `mem_fiber_iff`, `mapsTo_iff_image_subset`

## 5. Correspondences, functions and mappings

A graph together with its source and target. This is the form in which Bourbaki defines a law of composition.

In [Correspondence](../Aim/Relations/Correspondence/Theorems/Correspondence.lean):

- [ ] **52.** `Correspondence.eq_iff`: equal means the same graph, source and target.
- [ ] **53.** `Correspondence.ext`: the same, as a way to prove two of them equal. Can use 52.
- [ ] **54.** `Correspondence.isFunction_iff`: a function is a total, single-valued correspondence.
- [ ] **55.** `Correspondence.graph_inverse`: the graph of the inverse is the inverse of the graph.
- [ ] **56.** `Correspondence.inverse_inverse`: the inverse of the inverse. Can use 7, 53.
- [ ] **57.** `Correspondence.bijective_iff`: bijective means that it and its inverse are functions. Can use 47.

In [Function](../Aim/Relations/Functions/Theorems/Function.lean):

- [ ] **58.** `Function.mem_graph_iff`: `(x, y)` is in the graph exactly when `f x = y`.
- [ ] **59.** `Function.eq_iff_graph_eq`: functions with the same graph are equal. Can use 58.
- [ ] **60.** `Function.ext`: functions with the same values are equal. Can use 59.
- [ ] **61.** `Function.toLean_ofLean`: Lean function to function and back.
- [ ] **62.** `Function.ofLean_toLean`: function to Lean function and back. Can use 60.
- [ ] **63.** `Function.graph_id`: the graph of the identity is the diagonal.
- [ ] **64.** `Function.graph_comp`: the graph of a composite is the composite of the graphs.
- [ ] **65.** `Function.bijective_iff_inverse_isFunctionGraph`: bijective means that the inverse graph is a function graph.
- [ ] **66.** `Function.graph_inverse`: the graph of the inverse function is the inverse graph.
- [ ] **67.** `Function.inverse_comp`: the inverse after the function is the identity. Can use 60, 66.
- [ ] **68.** `Function.comp_inverse`: the function after the inverse is the identity. Can use 60, 66.

In [Mapping](../Aim/Relations/Mappings/Theorems/Mapping.lean):

- [ ] **69.** `Mapping.ofLean_id`: the mapping of the identity.
- [ ] **70.** `Mapping.ofLean_comp`: the mapping of a composite.
- [ ] **71.** `Mapping.ofLean_bijective_iff`: the mapping is bijective exactly when the Lean function is.

**Extra practice**, in file order:

- [Correspondence](../Aim/Relations/Correspondence/Theorems/Correspondence.lean) (15): `Correspondence.domain_subset_source`, `Correspondence.range_subset_target`, `Correspondence.total_iff_domain_eq_source`, `Correspondence.surjective_iff_range_eq_target`, `Correspondence.surjective_iff_image_source_eq_target`, `Correspondence.preimage_eq_image_inverse`, `Correspondence.inverse_total_iff`, `Correspondence.inverse_singleValued_iff`, `Correspondence.graph_id`, `Correspondence.inverse_id`, `Correspondence.comp_id`, `Correspondence.id_comp`, `Correspondence.graph_comp`, `Correspondence.image_comp`, `Correspondence.inverse_comp`
- [Function](../Aim/Relations/Functions/Theorems/Function.lean) (16): `Function.toSubtype_ofSubtype`, `Function.ofSubtype_toSubtype`, `Function.toTuple_ofTuple`, `Function.toCorrespondence_isFunction`, `Function.ofTuple_toTuple`, `Function.toCorrespondence_ofCorrespondence`, `Function.graph_ofLean`, `Function.graph_ofMapsTo`, `Function.graph_restrict`, `Function.domain_eq_source`, `Function.range_subset_target`, `Function.mem_fiber_iff`, `Function.inverse_bijective`, `Function.mem_kernel_iff`, `Function.kernel_isEquivalenceOn`, `Function.injective_iff_kernel_eq_diagonal`

## 6. Laws of composition

A law of composition is a mapping of `X × X` into `X`. Fixing one argument gives a translation.

In [LawOfComposition](../Aim/Algebra/Operations/Theorems/LawOfComposition.lean):

- [ ] **72.** `BinaryOperation.mem_toRelation_iff`: the relation of a law pairs `(a, b)` with `op a b`.
- [ ] **73.** `BinaryOperation.graph_toMapping`: the graph of the mapping is that relation.
- [ ] **74.** `BinaryOperation.ofMapping_toMapping`: law to mapping and back.
- [ ] **75.** `BinaryOperation.toMapping_ofMapping`: mapping to law and back.

In [OppositeLaw](../Aim/Algebra/Operations/Theorems/OppositeLaw.lean):

- [ ] **76.** `BinaryOperation.opposite_opposite`: the opposite of the opposite.
- [ ] **77.** `BinaryOperation.Associative.opposite`: the opposite of an associative law is associative.
- [ ] **78.** `BinaryOperation.commutative_iff_opposite_eq`: commutative means equal to the opposite.
- [ ] **79.** `BinaryOperation.isRightIdentity_opposite_iff`: a right identity of the opposite is a left identity of the law.

In [Translation](../Aim/Algebra/Operations/Theorems/Translation.lean):

- [ ] **80.** `BinaryOperation.leftTranslation_opposite`: left translation for the opposite is right translation.
- [ ] **81.** `BinaryOperation.rightTranslation_opposite`: right translation for the opposite is left translation.
- [ ] **82.** `BinaryOperation.Associative.leftTranslation_op`: translating by `op a b` is translating by `b`, then by `a`.
- [ ] **83.** `BinaryOperation.Associative.rightTranslation_op`: the same for right translation, in the other order.
- [ ] **84.** `BinaryOperation.associative_iff_leftTranslation_op`: associative means exactly that. Can use 82.
- [ ] **85.** `BinaryOperation.isLeftIdentity_iff_leftTranslation_eq`: a left identity translates by the identity function.
- [ ] **86.** `BinaryOperation.isRightIdentity_iff_rightTranslation_eq`: the same on the right.

In [InducedLaw](../Aim/Algebra/Operations/Theorems/InducedLaw.lean):

- [ ] **87.** `BinaryOperation.Associative.inducedLaw`: a law induced on a stable subset stays associative.
- [ ] **88.** `BinaryOperation.Commutative.inducedLaw`: and stays commutative.

**Extra practice**, in file order:

- [LawOfComposition](../Aim/Algebra/Operations/Theorems/LawOfComposition.lean) (4): `BinaryOperation.ofMappingOn_toMappingOn`, `BinaryOperation.toMappingOn_ofMappingOn`, `BinaryOperation.mem_onSubsets_iff`, `BinaryOperation.onSubsets_eq_image`
- [Translation](../Aim/Algebra/Operations/Theorems/Translation.lean) (2): `BinaryOperation.onSubsets_singleton_left`, `BinaryOperation.onSubsets_singleton_right`
- [InducedLaw](../Aim/Algebra/Operations/Theorems/InducedLaw.lean) (3): `BinaryOperation.isStable_iff_onSubsets_subset`, `BinaryOperation.isStable_sInter`, `BinaryOperation.graph_inducedLaw`
- [QuotientLaw](../Aim/Algebra/Operations/Theorems/QuotientLaw.lean) (3): `BinaryOperation.quotientLaw_canonicalMap`, `BinaryOperation.Associative.quotientLaw`, `BinaryOperation.Commutative.quotientLaw`
- [LawOfAction](../Aim/Algebra/Operations/Theorems/LawOfAction.lean) (9): `Action.lawOfLeftAction_ofLawOfLeftAction`, `Action.ofLawOfLeftAction_lawOfLeftAction`, `Action.lawOfRightAction_ofLawOfRightAction`, `Action.ofLawOfRightAction_lawOfRightAction`, `BinaryOperation.lawOfLeftAction_leftAction`, `BinaryOperation.lawOfRightAction_leftAction`, `BinaryOperation.lawOfRightAction_rightAction`, `BinaryOperation.lawOfLeftAction_rightAction`, `BinaryOperation.Commutative.leftAction_eq_rightAction`

## 7. Special elements

What an element can do under one law.

In [CancellableElement](../Aim/Algebra/Elements/Theorems/CancellableElement.lean):

- [ ] **89.** `BinaryOperation.IsIdentity.isCancellable`: an identity is cancellable.
- [ ] **90.** `BinaryOperation.isLeftCancellable_iff_injective`: left cancellable means left translation is injective.
- [ ] **91.** `BinaryOperation.isRightCancellable_iff_injective`: the same on the right.
- [ ] **92.** `BinaryOperation.IsLeftAbsorbing.eq_of_isLeftCancellable`: an absorbing element that is cancellable leaves room for one element only.
- [ ] **93.** `isCancellable_iff`: addition has cancellation exactly when every element is cancellable. It is in [Addition/Properties](../Aim/Algebra/Arithmetic/Addition/Properties.lean).

In [IdempotentElement](../Aim/Algebra/Elements/Theorems/IdempotentElement.lean):

- [ ] **94.** `BinaryOperation.IsLeftIdentity.isIdempotent`: a left identity is idempotent.
- [ ] **95.** `BinaryOperation.IsLeftAbsorbing.isIdempotent`: a left absorbing element is idempotent.

In [InvertibleElement](../Aim/Algebra/Elements/Theorems/InvertibleElement.lean):

- [ ] **96.** `BinaryOperation.IsIdentity.isInverse_self`: an identity is its own inverse.
- [ ] **97.** `BinaryOperation.IsInverse.symm`: if `b` is an inverse of `a`, then `a` is an inverse of `b`.
- [ ] **98.** `BinaryOperation.IsLeftInverse.eq_of_isRightInverse`: in a monoid a left inverse equals a right inverse.
- [ ] **99.** `BinaryOperation.IsInverse.unique`: in a monoid an inverse is unique. Can use 98.
- [ ] **100.** `BinaryOperation.IsInverse.op`: the inverse of `op a b` composes the inverses in the other order.

**Extra practice**, in file order:

- [CancellableElement](../Aim/Algebra/Elements/Theorems/CancellableElement.lean) (3): `BinaryOperation.Associative.isStable_leftCancellable`, `BinaryOperation.Associative.isStable_rightCancellable`, `BinaryOperation.Associative.isStable_cancellable`
- [IdempotentElement](../Aim/Algebra/Elements/Theorems/IdempotentElement.lean) (2): `BinaryOperation.isIdempotent_iff_isStable_singleton`, `BinaryOperation.IsIdempotent.eq_identity_of_isLeftCancellable`
- [InvertibleElement](../Aim/Algebra/Elements/Theorems/InvertibleElement.lean) (10): `BinaryOperation.IsLeftInverse.isInverse_of_commutative`, `BinaryOperation.isLeftInvertible_iff_rightTranslation_surjective`, `BinaryOperation.isRightInvertible_iff_leftTranslation_surjective`, `BinaryOperation.isInvertible_iff_left_and_right`, `BinaryOperation.IsLeftInvertible.isLeftCancellable`, `BinaryOperation.IsRightInvertible.isRightCancellable`, `BinaryOperation.isInvertible_iff_leftTranslation_bijective`, `BinaryOperation.isInvertible_iff_rightTranslation_bijective`, `BinaryOperation.Associative.isStable_invertible`, `BinaryOperation.IsInverse.commutes`

## 8. The two monoids on N

The laws of `+` and `*` are already proved. Most of this part says them again of the operation and of the tuple. Cancelling a nonzero factor, numbers 104 and 105, is the one new piece of mathematics.

In [PointedMagmaData](../Aim/Algebra/Structures/PointedMagmaData.lean):

- [ ] **101.** `PointedMagmaData.toTuple_ofTuple`: tuple to structure and back.
- [ ] **102.** `PointedMagmaData.ofTuple_toTuple`: structure to tuple and back.

In [AddCancelCommMonoid](../Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean):

- [ ] **103.** `naturalAdditiveMonoid_isMonoid`: **`(N, 0, +)` is a monoid**.

In [Multiplication](../Aim/NumberSystems/NaturalNumbers/Theorems/Multiplication.lean):

- [ ] **104.** `NaturalNumbers.mul_left_cancel₀`: a nonzero factor on the left can be cancelled.
- [ ] **105.** `NaturalNumbers.mul_right_cancel₀`: a nonzero factor on the right can be cancelled. Can use 104.

In [NaturalNumberMultiplication](../Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberMultiplication.lean):

- [ ] **106.** `NaturalNumbers.multiplication_associative`: multiplication is associative.
- [ ] **107.** `NaturalNumbers.multiplication_commutative`: multiplication is commutative.
- [ ] **108.** `NaturalNumbers.multiplication_isLeftIdentity_one`: `1` is a left identity.
- [ ] **109.** `NaturalNumbers.multiplication_isRightIdentity_one`: `1` is a right identity.
- [ ] **110.** `NaturalNumbers.multiplication_isIdentity_one`: `1` is the identity. Can use 108, 109.
- [ ] **111.** `NaturalNumbers.multiplication_hasIdentity`: multiplication has an identity. Can use 110.
- [ ] **112.** `NaturalNumbers.multiplication_isAbsorbing_zero`: `0` is absorbing.
- [ ] **113.** `NaturalNumbers.multiplication_isCancellable_iff`: `a` is cancellable exactly when `a ≠ 0`. Can use 104, 105.
- [ ] **114.** `NaturalNumbers.multiplication_toRelation_total`: every pair has a product.
- [ ] **115.** `NaturalNumbers.multiplication_toRelation_singleValued`: a pair has only one product.

In [CommMonoid](../Aim/NumberSystems/NaturalNumbers/Satisfies/CommMonoid.lean):

- [ ] **116.** `naturalMultiplicativeMonoid_isMonoid`: **`(N, 1, ·)` is a monoid**.

**Extra practice**, in file order:

- [PointedSet](../Aim/Algebra/Structures/PointedSet.lean) (9): `PointedSet.distinguishedElement_mem`, `PointedSet.distinguishedElement_mem_id`, `PointedSet.carrier_nonempty`, `PointedSet.elements_nonempty`, `PointedSet.nonempty`, `PointedSet.carrier_ne_empty`, `PointedSet.ext`, `PointedSet.ext_iff`, `PointedSet.exists_iff`
