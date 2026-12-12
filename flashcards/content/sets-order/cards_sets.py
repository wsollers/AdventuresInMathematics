"""Set theory cards: Aim/SetTheory."""
S = 'Aim/SetTheory/'
T = S + 'Theorems/'


def build(group, rows):
    group('sets', 'sets-basics', 'Sets, membership and inclusion')
    rows(r'''
c:three-primitives | In this project, through what is a set of elements of $X$ known? | Three primitives: membership $x\in S$, extensionality, and set-builder $\{x\mid p(x)\}$. Every operation is defined from them by set-builder. | Set | Only the typed construction may use the fact that a set is a predicate.
ext | State extensionality for sets. | If $\forall x,\ x\in S\iff x\in T$, then $S=T$. | Set.ext
setof | When does $a$ belong to $\{x\mid p(x)\}$? | Exactly when $p(a)$ holds: $a\in\{x\mid p(x)\}\iff p(a)$. | Set.mem_setOf_iff
''', S + 'Constructions/TypedSet/TypedSet.lean')
    rows(r'''
subset | Define $S\subseteq T$. | $\forall x,\ x\in S\Rightarrow x\in T$. | Set.Subset | A proof rewrites with subset_def.
empty | Define the empty set $\varnothing$ by set-builder. | $\varnothing=\{x\mid\mathrm{False}\}$. No element belongs to it. | - | Membership lemma: notMem_empty.
univ | Define the universal set $\mathrm{univ}$ of a type $X$. | $\mathrm{univ}=\{x\mid\mathrm{True}\}$. Every element of $X$ belongs to it. | Set.univ | Membership lemma: mem_univ.
singleton | Define the singleton $\{a\}$. | $\{a\}=\{x\mid x=a\}$, so $x\in\{a\}\iff x=a$. | Set.singleton | Membership lemma: mem_singleton_iff.
insert | Define $\mathrm{insert}\ a\ S$. | $\{x\mid x=a\lor x\in S\}$: the set $S$ with $a$ added. The set $\{a,b\}$ is $\mathrm{insert}\ a\ \{b\}$. | Set.insert | Membership lemma: mem_insert_iff.
''', S + 'Set.lean')
    rows(r'''
subset-refl | Is $S\subseteq S$? | Yes. Every set is a subset of itself. | Set.subset_refl
subset-trans | State transitivity of inclusion. | If $S\subseteq T$ and $T\subseteq U$ then $S\subseteq U$. | Set.subset_trans
subset-antisymm | What follows from $S\subseteq T$ and $T\subseteq S$? | $S=T$. | Set.subset_antisymm
eq-iff-subsets | State equality of sets in terms of inclusion. | $S=T\iff S\subseteq T\land T\subseteq S$. | Set.eq_iff_subset_and_subset
empty-subset | How does $\varnothing$ compare with an arbitrary set $S$? | $\varnothing\subseteq S$. | Set.empty_subset
subset-univ | How does an arbitrary set $S$ compare with $\mathrm{univ}$? | $S\subseteq\mathrm{univ}$. | Set.subset_univ
subset-union | How do $S$ and $T$ compare with $S\cup T$? | $S\subseteq S\cup T$ and $T\subseteq S\cup T$. | Set.subset_union_left | The second half is subset_union_right.
union-subset-iff | When is $S\cup T\subseteq U$? | Exactly when $S\subseteq U$ and $T\subseteq U$. | Set.union_subset_iff
inter-subset | How does $S\cap T$ compare with $S$ and with $T$? | $S\cap T\subseteq S$ and $S\cap T\subseteq T$. | Set.inter_subset_left | The second half is inter_subset_right.
subset-inter-iff | When is $S\subseteq T\cap U$? | Exactly when $S\subseteq T$ and $S\subseteq U$. | Set.subset_inter_iff
union-mono | State monotonicity of union. | If $S\subseteq U$ and $T\subseteq V$ then $S\cup T\subseteq U\cup V$. | Set.union_mono
inter-mono | State monotonicity of intersection. | If $S\subseteq U$ and $T\subseteq V$ then $S\cap T\subseteq U\cap V$. | Set.inter_mono
c:prove-subset | How does a proof of $S\subseteq T$ begin? | Take an arbitrary $x$ with $x\in S$, and show $x\in T$.
c:prove-equal | Name two ways to prove $S=T$. | Extensionality: for an arbitrary $x$, show $x\in S\iff x\in T$. Mutual inclusion: show $S\subseteq T$ and $T\subseteq S$.
''', T + 'Subset.lean')

    group('sets', 'sets-operations', 'Union, intersection, difference and complement')
    rows(r'''
union | Define $S\cup T$. | $\{x\mid x\in S\lor x\in T\}$. | Set.union
inter | Define $S\cap T$. | $\{x\mid x\in S\land x\in T\}$. | Set.inter
sdiff | Define the difference $S\setminus T$. | $\{x\mid x\in S\land x\notin T\}$. | Set.diff
compl | Define the complement $S^{c}$. | $\{x\mid x\notin S\}$, taken in the ambient type $X$. | Set.compl
symmdiff | Define the symmetric difference $S\mathbin{\triangle}T$. | $\{x\mid(x\in S\land x\notin T)\lor(x\in T\land x\notin S)\}$: the elements that belong to exactly one of the two sets. | Set.symmDiff
n:compl-lean | How is the complement of S written in the Lean sources? | Sᶜ, a postfix, which is Set.compl S. | - | The notation is scoped: it is available inside namespace Aim and after open scoped Aim.
n:symmdiff-lean | How is the symmetric difference written in the Lean sources, and how does it bind against ∩? | S ∆ T, which is Set.symmDiff S T. It binds as ∪ does, so ∩ binds tighter: S ∩ T ∆ U is (S ∩ T) ∆ U. | - | Enderton and Halmos write it A + B.
c:by-setbuilder | How is every set operation of the project defined, and how does a proof use one? | By set-builder from membership. A proof cites the membership lemma of the operation and never unfolds the representation of a set.
''', S + 'Set.lean')
    rows(r'''
name-subset | Name the Lean lemma: $S\subseteq T\iff\forall x,\ x\in S\Rightarrow x\in T$. | subset_def | Set.subset_def
name-empty | Name the Lean lemma: $x\notin\varnothing$. | notMem_empty | Set.notMem_empty
name-univ | Name the Lean lemma: $x\in\mathrm{univ}$. | mem_univ | Set.mem_univ
name-singleton | Name the Lean lemma: $x\in\{a\}\iff x=a$. | mem_singleton_iff | Set.mem_singleton_iff
name-insert | Name the Lean lemma: $x\in\mathrm{insert}\ a\ S\iff x=a\lor x\in S$. | mem_insert_iff | Set.mem_insert_iff
name-union | Name the Lean lemma: $x\in S\cup T\iff x\in S\lor x\in T$. | mem_union_iff | Set.mem_union_iff
name-inter | Name the Lean lemma: $x\in S\cap T\iff x\in S\land x\in T$. | mem_inter_iff | Set.mem_inter_iff
name-sdiff | Name the Lean lemma: $x\in S\setminus T\iff x\in S\land x\notin T$. | mem_sdiff_iff | Set.mem_sdiff_iff
name-symmdiff | Name the Lean lemma: $x\in S\mathbin{\triangle}T\iff(x\in S\land x\notin T)\lor(x\in T\land x\notin S)$. | mem_symmDiff_iff | Set.mem_symmDiff_iff
name-compl | Name the Lean lemma: $x\in S^{c}\iff x\notin S$. | mem_compl_iff | Set.mem_compl_iff
name-iunion | Name the Lean lemma: $x\in\bigcup_i S_i\iff\exists i,\ x\in S_i$. | mem_iUnion_iff | Set.mem_iUnion_iff
name-iinter | Name the Lean lemma: $x\in\bigcap_i S_i\iff\forall i,\ x\in S_i$. | mem_iInter_iff | Set.mem_iInter_iff
name-biunion | Name the Lean lemma: $x\in\bigcup_{i\in J}S_i\iff\exists i,\ i\in J\land x\in S_i$. | mem_biUnion_iff | Set.mem_biUnion_iff
name-biinter | Name the Lean lemma: $x\in\bigcap_{i\in J}S_i\iff\forall i,\ i\in J\Rightarrow x\in S_i$. | mem_biInter_iff | Set.mem_biInter_iff
name-sunion | Name the Lean lemma: $x\in\bigcup C\iff\exists S,\ S\in C\land x\in S$. | mem_sUnion_iff | Set.mem_sUnion_iff
name-sinter | Name the Lean lemma: $x\in\bigcap C\iff\forall S,\ S\in C\Rightarrow x\in S$. | mem_sInter_iff | Set.mem_sInter_iff
c:name-rule | By what rule is a membership lemma named? | mem, then the operation, then iff: mem_union_iff, mem_inter_iff, mem_sdiff_iff, mem_compl_iff. The one for $\varnothing$ is a negation, so it is notMem_empty.
''', T + 'Membership.lean')

    group('sets', 'sets-algebra', 'Laws of set algebra')
    rows(r'''
union-comm | State commutativity of union. | $S\cup T=T\cup S$. | Set.union_comm
union-assoc | State associativity of union. | $(S\cup T)\cup U=S\cup(T\cup U)$. | Set.union_assoc
union-self | Simplify $S\cup S$. | $S$. Union is idempotent. | Set.union_self
inter-comm | State commutativity of intersection. | $S\cap T=T\cap S$. | Set.inter_comm
inter-assoc | State associativity of intersection. | $(S\cap T)\cap U=S\cap(T\cap U)$. | Set.inter_assoc
inter-self | Simplify $S\cap S$. | $S$. Intersection is idempotent. | Set.inter_self
union-empty | Simplify $S\cup\varnothing$. | $S$. The empty set is the identity for union. | Set.union_empty | The left form is empty_union.
inter-univ | Simplify $S\cap\mathrm{univ}$. | $S$. The universal set is the identity for intersection. | Set.inter_univ | The left form is univ_inter.
union-univ | Simplify $S\cup\mathrm{univ}$. | $\mathrm{univ}$. | Set.union_univ | The left form is univ_union.
inter-empty | Simplify $S\cap\varnothing$. | $\varnothing$. | Set.inter_empty | The left form is empty_inter.
absorb-union | Simplify $S\cup(S\cap T)$. | $S$. Union absorbs intersection. | Set.union_inter_self
absorb-inter | Simplify $S\cap(S\cup T)$. | $S$. Intersection absorbs union. | Set.inter_union_self
distrib-inter-union | Distribute $S\cap(T\cup U)$. | $(S\cap T)\cup(S\cap U)$. | Set.inter_union_distrib_left | The right form, for $(S\cup T)\cap U$, is inter_union_distrib_right.
distrib-union-inter | Distribute $S\cup(T\cap U)$. | $(S\cup T)\cap(S\cup U)$. | Set.union_inter_distrib_left | The right form, for $(S\cap T)\cup U$, is union_inter_distrib_right.
''', T + 'Algebra.lean')
    rows(r'''
compl-empty | What is $\varnothing^{c}$? | $\mathrm{univ}$. | Set.compl_empty
compl-univ | What is $\mathrm{univ}^{c}$? | $\varnothing$. | Set.compl_univ
compl-compl | Simplify $(S^{c})^{c}$. | $S$. Complement is an involution. | Set.compl_compl | Classical: the proof uses the law of the excluded middle.
de-morgan-union | State De Morgan's law for $(S\cup T)^{c}$. | $(S\cup T)^{c}=S^{c}\cap T^{c}$. | Set.compl_union
de-morgan-inter | State De Morgan's law for $(S\cap T)^{c}$. | $(S\cap T)^{c}=S^{c}\cup T^{c}$. | Set.compl_inter | Classical.
compl-reverses | If $S\subseteq T$, how do the complements compare? | $T^{c}\subseteq S^{c}$. Complement reverses inclusion. | Set.compl_subset_compl
compl-subset-iff | State inclusion in terms of complements. | $S\subseteq T\iff T^{c}\subseteq S^{c}$. | Set.subset_iff_compl_subset_compl | Classical.
compl-injective | When is $S^{c}=T^{c}$? | Exactly when $S=T$. | Set.compl_eq_compl_iff | Classical.
inter-compl | Simplify $S\cap S^{c}$. | $\varnothing$. | Set.inter_compl_self
union-compl | Simplify $S\cup S^{c}$. | $\mathrm{univ}$. | Set.union_compl_self | Classical.
h:compl-classical | Which complement laws are marked classical in the Lean sources? | $(S^{c})^{c}=S$, $(S\cap T)^{c}=S^{c}\cup T^{c}$, $S\cup S^{c}=\mathrm{univ}$, $S\subseteq T\iff T^{c}\subseteq S^{c}$ and $S^{c}=T^{c}\iff S=T$. Not classical: $(S\cup T)^{c}=S^{c}\cap T^{c}$, $S\cap S^{c}=\varnothing$, and $S\subseteq T\Rightarrow T^{c}\subseteq S^{c}$. | - | Each classical one must get a membership out of a double negation or out of a case split.
''', T + 'Complement.lean')
    rows(r'''
sdiff-as-inter | Write $S\setminus T$ with intersection and complement. | $S\setminus T=S\cap T^{c}$. | Set.sdiff_eq_inter_compl
sdiff-self | Simplify $S\setminus S$. | $\varnothing$. | Set.sdiff_self
sdiff-empty | Simplify $S\setminus\varnothing$. | $S$. | Set.sdiff_empty
empty-sdiff | Simplify $\varnothing\setminus S$. | $\varnothing$. | Set.empty_sdiff
sdiff-univ | Simplify $S\setminus\mathrm{univ}$. | $\varnothing$. | Set.sdiff_univ
univ-sdiff | Simplify $\mathrm{univ}\setminus S$. | $S^{c}$. | Set.univ_sdiff
sdiff-subset | How does $S\setminus T$ compare with $S$? | $S\setminus T\subseteq S$. | Set.sdiff_subset
sdiff-mono | If $S\subseteq U$ and $V\subseteq T$, compare $S\setminus T$ with $U\setminus V$. | $S\setminus T\subseteq U\setminus V$. Difference preserves inclusion in its first set and reverses it in the second. | Set.sdiff_mono
''', T + 'Difference.lean')

    group('sets', 'sets-symmetric-difference', 'Symmetric difference')
    rows(r'''
as-differences | Write $S\mathbin{\triangle}T$ as a union of two differences. | $(S\setminus T)\cup(T\setminus S)$. | Set.symmDiff_eq_sdiff_union_sdiff
as-union-minus-inter | Write $S\mathbin{\triangle}T$ with the union and the intersection. | $(S\cup T)\setminus(S\cap T)$. | Set.symmDiff_eq_union_sdiff_inter
subset-union | How does $S\mathbin{\triangle}T$ compare with $S\cup T$? | $S\mathbin{\triangle}T\subseteq S\cup T$. | Set.symmDiff_subset_union
comm | State commutativity of symmetric difference. | $S\mathbin{\triangle}T=T\mathbin{\triangle}S$. | Set.symmDiff_comm
assoc | State associativity of symmetric difference. | $(S\mathbin{\triangle}T)\mathbin{\triangle}U=S\mathbin{\triangle}(T\mathbin{\triangle}U)$. | Set.symmDiff_assoc | Classical.
empty | Simplify $S\mathbin{\triangle}\varnothing$. | $S$. The empty set is the identity. | Set.symmDiff_empty | The left form is empty_symmDiff.
self | Simplify $S\mathbin{\triangle}S$. | $\varnothing$. Every set is its own inverse. | Set.symmDiff_self
univ | Simplify $S\mathbin{\triangle}\mathrm{univ}$. | $S^{c}$. | Set.symmDiff_univ | The left form is univ_symmDiff.
compl-self | Simplify $S\mathbin{\triangle}S^{c}$. | $\mathrm{univ}$. | Set.symmDiff_compl_self | Classical.
compl-both | Simplify $S^{c}\mathbin{\triangle}T^{c}$. | $S\mathbin{\triangle}T$. | Set.compl_symmDiff_compl | Classical.
inter-distrib | Distribute $S\cap(T\mathbin{\triangle}U)$. | $(S\cap T)\mathbin{\triangle}(S\cap U)$. | Set.inter_symmDiff_distrib_left | The right form is inter_symmDiff_distrib_right.
eq-empty-iff | When is $S\mathbin{\triangle}T=\varnothing$? | Exactly when $S=T$. | Set.symmDiff_eq_empty_iff | Classical.
cancel | Simplify $S\mathbin{\triangle}(S\mathbin{\triangle}T)$. | $T$. | Set.symmDiff_symmDiff_cancel_left | Classical.
triangle | State the triangle inclusion for symmetric difference. | $S\mathbin{\triangle}U\subseteq(S\mathbin{\triangle}T)\cup(T\mathbin{\triangle}U)$. | Set.symmDiff_subset_symmDiff_union_symmDiff | Classical. A difference between $S$ and $U$ shows up between $S$ and $T$ or between $T$ and $U$.
c:boolean-ring | What do the laws of $\triangle$ and $\cap$ make of the sets of elements of $X$? | A commutative ring in which $\triangle$ is the addition, $\varnothing$ is zero, every set is its own negative, $\cap$ is the multiplication and $\mathrm{univ}$ is one. | - | The laws are symmDiff_comm, symmDiff_assoc, symmDiff_empty, symmDiff_self and inter_symmDiff_distrib_left.
''', T + 'SymmetricDifference.lean')

    group('sets', 'sets-collections', 'Collections, families and classes')
    rows(r'''
collection | Define a collection on $X$. | A set of subsets of $X$: $\mathrm{Collection}\ X=\mathrm{Set}\,(\mathrm{Set}\ X)$. | Collection | An abbreviation and not a new type, so every set theorem applies to a collection as stated.
''', S + 'Collection.lean')
    rows(r'''
family | Define an $I$-indexed family of subsets of $X$. | A function $F:I\to\mathrm{Set}\ X$; its member at the index $i$ is $F_i$. | Family
family-range | Define the range of a family $F:I\to\mathrm{Set}\ X$. | The collection $\{S\mid\exists i,\ F_i=S\}$: the sets that occur in the family, with the indices forgotten. | Family.range
family-ext | When are two families $F,G:I\to\mathrm{Set}\ X$ equal? | When $F_i=G_i$ for every index $i$. | Family.ext
family-pointwise | How are $F\subseteq G$, $F\cup G$ and $F\cap G$ defined for families with the same index type? | Pointwise: $F_i\subseteq G_i$ for every $i$, and $(F\cup G)_i=F_i\cup G_i$, $(F\cap G)_i=F_i\cap G_i$. | Family.Subset
c:family-vs-collection | How does a family differ from a collection? | A family is indexed, so it can list one set at several indices. A collection is a set of sets: no index and no repetition. Taking the range of a family gives a collection.
''', S + 'Family.lean')
    rows(r'''
class | Define a class of objects of $X$ in this project. | The things satisfying a predicate on $X$. In the typed construction every class is a set, so $\mathrm{Class}\ X$ is $\mathrm{Set}\ X$. | Class
proper-class | Define a proper class. | A class that is not the extension $\{x\mid x\in a\}$ of any object $a$ of the universe. | Class.IsProper | This needs a universe whose objects have members of their own, as in ZFC.
''', S + 'Class.lean')
    rows(r'''
iunion | Define the indexed union $\bigcup_i S_i$. | $\{x\mid\exists i,\ x\in S_i\}$. | Set.iUnion
iinter | Define the indexed intersection $\bigcap_i S_i$. | $\{x\mid\forall i,\ x\in S_i\}$. | Set.iInter
biunion | Define $\bigcup_{i\in J}S_i$ for a set of indices $J$. | $\{x\mid\exists i,\ i\in J\land x\in S_i\}$. | Set.biUnion | The b is for bounded: the index is bounded by a set.
biinter | Define $\bigcap_{i\in J}S_i$ for a set of indices $J$. | $\{x\mid\forall i,\ i\in J\Rightarrow x\in S_i\}$. | Set.biInter
sunion | Define the union $\bigcup C$ of a collection $C$. | $\{x\mid\exists S,\ S\in C\land x\in S\}$. | Set.sUnion | Lean writes ⋃₀ C; the readable name is Collection.unionAll.
sinter | Define the intersection $\bigcap C$ of a collection $C$. | $\{x\mid\forall S,\ S\in C\Rightarrow x\in S\}$. | Set.sInter | Lean writes ⋂₀ C; the readable name is Collection.interAll.
n:three-unions | Which three unions does the project write, and over what does each run? | ⋃ i, S i runs over every index of the index type. ⋃ i ∈ J, S i runs over the indices in a set J. ⋃₀ C runs over the members of a collection C.
n:binder-scope | How far does the body of ⋃ i, S i extend in Lean, and what follows for writing an inclusion? | As far to the right as it can. So write (⋃ i, S i) ⊆ T with parentheses.
''', S + 'Set.lean')

    group('sets', 'sets-indexed', 'Indexed unions and intersections')
    rows(r'''
subset-iunion | How does a member $F_i$ compare with $\bigcup_j F_j$? | $F_i\subseteq\bigcup_j F_j$. | Set.subset_iUnion
iunion-subset-iff | When is $\bigcup_i F_i\subseteq T$? | Exactly when $F_i\subseteq T$ for every $i$. | Set.iUnion_subset_iff
iinter-subset | How does $\bigcap_j F_j$ compare with a member $F_i$? | $\bigcap_j F_j\subseteq F_i$. | Set.iInter_subset
subset-iinter-iff | When is $S\subseteq\bigcap_i F_i$? | Exactly when $S\subseteq F_i$ for every $i$. | Set.subset_iInter_iff
iunion-mono | If $F_i\subseteq G_i$ for every $i$, compare the unions and the intersections. | $\bigcup_i F_i\subseteq\bigcup_i G_i$ and $\bigcap_i F_i\subseteq\bigcap_i G_i$. | Set.iUnion_mono | The second half is iInter_mono.
empty-index-union | What is a union over an empty index type? | $\varnothing$. | Set.iUnion_eq_empty_of_isEmpty
empty-index-inter | What is an intersection over an empty index type? | $\mathrm{univ}$. | Set.iInter_eq_univ_of_isEmpty
inter-iunion | Distribute $S\cap\bigcup_i F_i$. | $\bigcup_i(S\cap F_i)$. | Set.inter_iUnion
union-iinter | Distribute $S\cup\bigcap_i F_i$. | $\bigcap_i(S\cup F_i)$. | Set.union_iInter | Classical.
compl-iunion | State De Morgan's law for $\bigl(\bigcup_i F_i\bigr)^{c}$. | $\bigcap_i F_i^{c}$. | Set.compl_iUnion
compl-iinter | State De Morgan's law for $\bigl(\bigcap_i F_i\bigr)^{c}$. | $\bigcup_i F_i^{c}$. | Set.compl_iInter | Classical.
subset-sunion | If $S\in C$, how does $S$ compare with $\bigcup C$? | $S\subseteq\bigcup C$. | Set.subset_sUnion
sunion-subset-iff | When is $\bigcup C\subseteq T$? | Exactly when $S\subseteq T$ for every $S\in C$. | Set.sUnion_subset_iff
sinter-subset | If $S\in C$, how does $\bigcap C$ compare with $S$? | $\bigcap C\subseteq S$. | Set.sInter_subset
subset-sinter-iff | When is $S\subseteq\bigcap C$? | Exactly when $S\subseteq T$ for every $T\in C$. | Set.subset_sInter_iff
sunion-mono | If $C\subseteq D$, compare $\bigcup C$ with $\bigcup D$. | $\bigcup C\subseteq\bigcup D$. More sets enlarge the union. | Set.sUnion_mono
sinter-anti | If $C\subseteq D$, compare $\bigcap C$ with $\bigcap D$. | $\bigcap D\subseteq\bigcap C$. More sets shrink the intersection. | Set.sInter_anti
sunion-empty | What is the union of the empty collection? | $\varnothing$. | Set.sUnion_empty
sinter-empty | What is the intersection of the empty collection? | $\mathrm{univ}$. | Set.sInter_empty | In ZFC this intersection is not a set. Here the ambient type bounds it.
sinter-pair | What is $\bigcap\{S,T\}$? | $S\cap T$. | Set.sInter_pair
sunion-range | For a family $F$, what is the union of its range? | $\bigcup_i F_i$. Forgetting the indices keeps the union. | Set.sUnion_range | The same holds for the intersection: sInter_range.
sunion-union | What is $\bigcup(C\cup D)$ for two collections? | $\bigcup C\cup\bigcup D$. | Set.sUnion_union | Enderton, chapter 2, exercise 21.
sinter-union | What is $\bigcap(C\cup D)$ for two collections? | $\bigcap C\cap\bigcap D$. | Set.sInter_union | Enderton, chapter 2, exercise 22.
iunion-comm | Can two indexed unions be exchanged? Two indexed intersections? | Yes: $\bigcup_i\bigcup_j F_{ij}=\bigcup_j\bigcup_i F_{ij}$ and $\bigcap_i\bigcap_j F_{ij}=\bigcap_j\bigcap_i F_{ij}$. | Set.iUnion_comm | The second is iInter_comm.
union-of-inters | Compare $\bigcup_i\bigcap_j F_{ij}$ with $\bigcap_j\bigcup_i F_{ij}$. | $\bigcup_i\bigcap_j F_{ij}\subseteq\bigcap_j\bigcup_i F_{ij}$. The reverse inclusion fails in general. | Set.iUnion_iInter_subset | It is $\exists i\,\forall j\Rightarrow\forall j\,\exists i$, which does not reverse.
''', T + 'Indexed.lean')
    rows(r'''
biunion-empty | What is $\bigcup_{i\in\varnothing}F_i$? And $\bigcap_{i\in\varnothing}F_i$? | $\varnothing$ and $\mathrm{univ}$. | Set.biUnion_empty | The second is biInter_empty.
biunion-univ | What is $\bigcup_{i\in\mathrm{univ}}F_i$? | The indexed union $\bigcup_i F_i$. | Set.biUnion_univ
biunion-singleton | What is $\bigcup_{j\in\{i\}}F_j$? | $F_i$. The same holds for the intersection. | Set.biUnion_singleton
biunion-union | Split $\bigcup_{i\in J\cup K}F_i$. | $\bigl(\bigcup_{i\in J}F_i\bigr)\cup\bigl(\bigcup_{i\in K}F_i\bigr)$. | Set.biUnion_union
biinter-union | Split $\bigcap_{i\in J\cup K}F_i$. | $\bigl(\bigcap_{i\in J}F_i\bigr)\cap\bigl(\bigcap_{i\in K}F_i\bigr)$. | Set.biInter_union
more-indices | If $J\subseteq K$, compare the unions over $J$ and $K$, and the intersections. | $\bigcup_{i\in J}F_i\subseteq\bigcup_{i\in K}F_i$ and $\bigcap_{i\in K}F_i\subseteq\bigcap_{i\in J}F_i$. | Set.biUnion_subset_biUnion_of_subset | The second is biInter_subset_biInter_of_subset.
sdiff-biunion | State De Morgan's law for $S\setminus\bigcup_{i\in J}F_i$, with its hypothesis. | If $J$ is nonempty, $S\setminus\bigcup_{i\in J}F_i=\bigcap_{i\in J}(S\setminus F_i)$. | Set.sdiff_biUnion
h:sdiff-biunion-nonempty | Why must $J$ be nonempty in $S\setminus\bigcup_{i\in J}F_i=\bigcap_{i\in J}(S\setminus F_i)$? | With no indices the left side is $S$ and the right side is $\mathrm{univ}$. | Set.sdiff_biUnion
sdiff-biinter | State De Morgan's law for $S\setminus\bigcap_{i\in J}F_i$. | $\bigcup_{i\in J}(S\setminus F_i)$, with no hypothesis on $J$. | Set.sdiff_biInter | Classical.
sunion-as-biunion | Write $\bigcup C$ as a union over a set of indices. | $\bigcup_{S\in C}S$: the index is itself a set. | Set.sUnion_eq_biUnion
compl-sunion | State De Morgan's law for $\bigl(\bigcup C\bigr)^{c}$. | $\bigcap_{S\in C}S^{c}$. | Set.compl_sUnion
compl-sinter | State De Morgan's law for $\bigl(\bigcap C\bigr)^{c}$. | $\bigcup_{S\in C}S^{c}$. | Set.compl_sInter | Classical.
inter-sunion | Distribute $S\cap\bigcup C$. | $\bigcup_{T\in C}(S\cap T)$. | Set.inter_sUnion
union-sinter | Distribute $S\cup\bigcap C$. | $\bigcap_{T\in C}(S\cup T)$. | Set.union_sInter | Classical.
''', T + 'IndexSets.lean')

    group('sets', 'sets-powerset', 'Power sets')
    rows(r'''
powerset | Define the power set $\mathcal{P}(S)$. | The collection of all subsets of $S$: $\{T\mid T\subseteq S\}$. | Set.powerset | Lean writes 𝒫 S. It binds as ⋃₀ and ⋂₀ do, so ⋃₀ 𝒫 S needs no parentheses.
''', S + 'Powerset.lean')
    rows(r'''
mem | When is $S\in\mathcal{P}(T)$? | Exactly when $S\subseteq T$. | Set.mem_powerset_iff
always-members | Name two sets that belong to $\mathcal{P}(S)$ for every $S$. | $\varnothing$ and $S$ itself. | Set.empty_mem_powerset | The second is mem_powerset_self.
subset-iff | When is $\mathcal{P}(S)\subseteq\mathcal{P}(T)$? | Exactly when $S\subseteq T$. Power set preserves and reflects inclusion. | Set.powerset_subset_powerset_iff
inter | What is $\mathcal{P}(S\cap T)$? | $\mathcal{P}(S)\cap\mathcal{P}(T)$. | Set.powerset_inter
union | Compare $\mathcal{P}(S)\cup\mathcal{P}(T)$ with $\mathcal{P}(S\cup T)$. | $\mathcal{P}(S)\cup\mathcal{P}(T)\subseteq\mathcal{P}(S\cup T)$. | Set.union_powerset_subset
cx:union-strict | Why can $\mathcal{P}(S)\cup\mathcal{P}(T)$ be smaller than $\mathcal{P}(S\cup T)$? | $S\cup T$ belongs to $\mathcal{P}(S\cup T)$, and it is a subset of $S$ or of $T$ only when one of the two contains the other. Take $S=\{1\}$, $T=\{2\}$: the set $\{1,2\}$ is missing from the left side.
sdiff | Is $\mathcal{P}(S\setminus T)=\mathcal{P}(S)\setminus\mathcal{P}(T)$? | Never. The empty set belongs to $\mathcal{P}(S\setminus T)$ and not to $\mathcal{P}(S)\setminus\mathcal{P}(T)$. | Set.powerset_sdiff_ne
empty | What is $\mathcal{P}(\varnothing)$? | $\{\varnothing\}$: one member, the empty set. | Set.powerset_empty
univ | What is $\mathcal{P}(\mathrm{univ})$? | The collection of all sets of elements of $X$, which is $\mathrm{univ}$ at the type $\mathrm{Set}\ X$. | Set.powerset_univ
singleton | What is $\mathcal{P}(\{a\})$? | $\{\varnothing,\{a\}\}$. | Set.powerset_singleton | Classical.
sunion | What is $\bigcup\mathcal{P}(S)$? | $S$. | Set.sUnion_powerset
sinter | What is $\bigcap\mathcal{P}(S)$? | $\varnothing$, because $\varnothing\in\mathcal{P}(S)$. | Set.sInter_powerset
collection-in-powerset | In which power set does every collection $C$ lie? | $C\subseteq\mathcal{P}\bigl(\bigcup C\bigr)$. | Set.subset_powerset_sUnion
subsets-of-iff | When is $C\subseteq\mathcal{P}(S)$? | Exactly when $\bigcup C\subseteq S$: the collection consists of subsets of $S$. | Set.subset_powerset_iff_sUnion_subset
iinter | What is $\mathcal{P}\bigl(\bigcap_i F_i\bigr)$? | $\bigcap_i\mathcal{P}(F_i)$. | Set.powerset_iInter
iunion | Compare $\bigcup_i\mathcal{P}(F_i)$ with $\mathcal{P}\bigl(\bigcup_i F_i\bigr)$. | $\bigcup_i\mathcal{P}(F_i)\subseteq\mathcal{P}\bigl(\bigcup_i F_i\bigr)$. | Set.iUnion_powerset_subset
''', T + 'Powerset.lean')

    group('sets', 'sets-pairs-products', 'Pairs, ordered pairs and products')
    rows(r'''
pair | Define the pair of $a$ and $b$. | The set $\{a,b\}$. It has no order, and when $a=b$ it has one element. | Set.pair
''', S + 'Pair.lean')
    rows(r'''
mem-pair | When is $x\in\{a,b\}$? | Exactly when $x=a$ or $x=b$. | Set.mem_pair_iff
pair-comm | Does the order matter in $\{a,b\}$? | No: $\{a,b\}=\{b,a\}$. | Set.pair_comm
pair-eq-iff | When is $\{a,b\}=\{c,d\}$? | When $(a=c\land b=d)\lor(a=d\land b=c)$. The elements need not be distinct. | Set.pair_eq_pair_iff | Feferman, exercise 1(a).
''', T + 'Pair.lean')
    rows(r'''
ordered-pair-law | State the one law required of an ordered pair. | $(a,b)=(c,d)\iff a=c\land b=d$. | OrderedPairInterface | Any way of forming pairs that obeys this law will do. The project's ordered pair is Lean's (a, b).
c:ordered-vs-pair | How does the ordered pair $(a,b)$ differ from the pair $\{a,b\}$? | $\{a,b\}=\{b,a\}$ always. $(a,b)=(b,a)$ only when $a=b$.
''', S + 'OrderedPairInterface.lean')
    rows(r'''
kuratowski | Define the Kuratowski ordered pair of $a$ and $b$. | The collection $\{\{a\},\{a,b\}\}$. It shows that an ordered pair can be built from sets alone. | Set.kuratowskiPair | Both terms must have one type. Enderton, Theorem 3A, proves that it obeys the law of an ordered pair.
''', S + 'Constructions/KuratowskiPair/KuratowskiPair.lean')
    rows(r'''
product | Define the product $A\times B$ of a set $A$ of elements of $X$ and a set $B$ of elements of $Y$. | The set of ordered pairs $(x,y)$ with $x\in A$ and $y\in B$: $\{p\mid p_1\in A\land p_2\in B\}$, a set of elements of $X\times Y$. | Set.prod | Feferman (2:3-8).
n:product-lean | How do the Lean sources write the product of two sets, and why not ×? | A ×ˢ B, which is Set.prod A B. The symbol × is the product of two types. | Set.prod | It binds tighter than ∩ and ∪.
''', S + 'Product.lean')
    rows(r'''
mem-prod | When is $(x,y)\in A\times B$? | Exactly when $x\in A$ and $y\in B$. | Set.mem_prod_iff | For a pair p that is not written out, use x := p.1 and y := p.2.
prod-mono | State monotonicity of the product of sets. | If $A\subseteq A'$ and $B\subseteq B'$ then $A\times B\subseteq A'\times B'$. | Set.prod_mono | Feferman (2:3-14).
''', T + 'Product.lean')

    group('sets', 'sets-predicates-covers', 'Nonempty, disjoint and overlapping sets; covers')
    rows(r'''
nonempty | Define: the set $S$ is nonempty. | $\exists x,\ x\in S$. | Set.Nonempty
disjoint | Define: $S$ and $T$ are disjoint. | They have no common element: $\forall x,\ x\in S\Rightarrow x\in T\Rightarrow\mathrm{False}$. | Set.Disjoint
overlaps | Define: $S$ and $T$ overlap. | They have a common element: $\exists x,\ x\in S\land x\in T$. | Set.Overlaps
partially-overlaps | Define: $S$ and $T$ partially overlap. | They overlap, and each has an element outside the other. | Set.PartiallyOverlaps | Ordinary overlap also allows containment and equality.
''', S + 'Predicates.lean')
    rows(r'''
disjoint-iff | Relate disjointness and overlap. | $S$ and $T$ are disjoint exactly when they do not overlap. | Set.disjoint_iff_not_overlaps
symmetric | Which of disjoint, overlapping and partially overlapping are symmetric in the two sets? | All three. | Set.Disjoint.symm | The others are Overlaps.symm and PartiallyOverlaps.symm.
''', T + 'Predicates.lean')
    rows(r'''
covers | Define: the collection $C$ covers the set $S$. | $S\subseteq\bigcup C$: every element of $S$ belongs to some member of $C$. | Collection.Covers
c:cover-inside | Must the members of a cover of $S$ lie inside $S$? | No. A collection of open intervals can cover a closed one.
c:subcover | Define: $D$ is a subcover of $C$ for $S$. | $D\subseteq C$ and $D$ covers $S$. It needs no definition of its own. | Collection.Covers
c:cover-in-order | What other meaning does "covers" have in order theory? | $b$ covers $a$ when $a<b$ with nothing between. That is a relation between two elements and is not a cover of a set.
''', S + 'Cover.lean')
    rows(r'''
covers-elements | State "$C$ covers $S$" with elements. | $\forall x,\ x\in S\Rightarrow\exists T,\ T\in C\land x\in T$. | Collection.covers_iff
covers-always | What does every collection $C$ cover? | Its own union, each of its members, and the empty set. | Collection.covers_sUnion | The others are covers_of_mem and covers_empty.
covers-univ | When does $C$ cover the whole type? | Exactly when $\bigcup C=\mathrm{univ}$. | Collection.covers_univ_iff
covers-mono | If $C$ covers $S$ and $C\subseteq D$, what does $D$ cover? | $S$. A larger collection covers what a smaller one covers. | Collection.Covers.mono
covers-subset | If $C$ covers $T$ and $S\subseteq T$, what follows? | $C$ covers $S$. | Collection.Covers.subset
covers-union | If $C$ covers $S$ and $D$ covers $T$, what covers $S\cup T$? | $C\cup D$. | Collection.Covers.union
covers-trans | If $C$ covers $S$ and $D$ covers every member of $C$, what follows? | $D$ covers $S$. | Collection.Covers.trans
covers-family | When do the sets of a family $F$ cover $S$? | Exactly when $S\subseteq\bigcup_i F_i$. | Collection.covers_range_iff | "The family F covers S" means that the range of F covers S.
''', T + 'Cover.lean')
