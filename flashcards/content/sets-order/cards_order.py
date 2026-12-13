"""Order theory cards: Aim/OrderTheory, except bounds and intervals."""
O = 'Aim/OrderTheory/'


def build(group, rows):
    group('order', 'order-kinds', 'Order laws and kinds of order')
    rows(r'''
d:reflexive | State reflexivity of $\le$. | $\forall a,\ a\le a$. | IsLERefl
d:transitive | State transitivity of $\le$. | $\forall a\,b\,c,\ a\le b\Rightarrow b\le c\Rightarrow a\le c$. | IsLETrans
d:antisymmetric | State antisymmetry of $\le$. | $\forall a\,b,\ a\le b\Rightarrow b\le a\Rightarrow a=b$. | IsLEAntisymm
d:total | State totality of $\le$. | $\forall a\,b,\ a\le b\lor b\le a$. | IsLETotal
d:strict-part | How is $<$ tied to $\le$ in the project's orders? | $a<b\iff a\le b\land\lnot(b\le a)$. The strict order is the asymmetric part of the non-strict order. | IsLTIffLENotLE
c:law-per-class | Why is each law of order a class of its own? | So that a theorem can assume exactly the laws it uses. A theorem about bounds that needs only antisymmetry then serves the real numbers under $\le$ and sets under inclusion.
c:decidable | What does LEDecidable supply, and why is it separate from the laws of order? | A decision procedure for $a\le b$. It is data and not a proposition: it is what if branches on, and max and min need it. | LEDecidable
''', O + 'OrderRelations.lean')
    rows(r'''
preorder | Define a preorder. | A comparison $\le$ that is reflexive and transitive, with $<$ its strict part. | Preorder
''', O + 'Orders/Preorder.lean')
    rows(r'''
partial-order | Define a partial order. | A preorder that is antisymmetric: reflexive, transitive and antisymmetric. | PartialOrder
''', O + 'Orders/PartialOrder.lean')
    rows(r'''
total-order | Define a total order. | A partial order in which every two elements are comparable: $a\le b\lor b\le a$. | TotalOrder | Also called a linear order.
c:ladder | Which law is added at each step from preorder to partial order to total order? | Antisymmetry, then totality.
ex:preorder-not-partial | Give a preorder that is not a partial order. | Divisibility on the integers: $2\mid -2$ and $-2\mid 2$, but $2\ne -2$.
ex:partial-not-total | Give a partial order that is not total. | Inclusion on the sets of elements of a type with two different elements $a$ and $b$: neither $\{a\}\subseteq\{b\}$ nor $\{b\}\subseteq\{a\}$.
''', O + 'Orders/TotalOrder.lean')

    group('order', 'order-reasoning', 'Reasoning with strict and non-strict order')
    rows(r'''
lt-irrefl | Can $a<a$ hold in a preorder? | No. | lt_irrefl
le-of-lt | What does $a<b$ give about $\le$? | $a\le b$. | le_of_lt
ne-of-lt | What does $a<b$ give about equality? | $a\ne b$. | ne_of_lt | Read from the larger side it is ne_of_gt.
lt-asymm | If $a<b$, can $b<a$? | No. Strict order is asymmetric. | lt_asymm
not-le-of-gt | If $a<b$, can $b\le a$? | No. | not_le_of_gt
not-lt-of-ge | If $a\le b$, can $b<a$? | No. | not_lt_of_ge
lt-trans | State transitivity of $<$. | If $a<b$ and $b<c$ then $a<c$. | lt_trans
mixed-transitivity | What do $a<b$ with $b\le c$, and $a\le b$ with $b<c$, give? | $a<c$ in both cases. One strict step keeps the chain strict. | lt_of_lt_of_le | The second is lt_of_le_of_lt.
build-lt | How do you prove $a<b$ in a preorder without unfolding $<$? | Prove $a\le b$ and $\lnot(b\le a)$. | lt_of_le_not_ge
le-of-eq | What does $a=b$ give about $\le$? | $a\le b$. | le_of_eq
n:calc-chains | Why can calc chain steps of $\le$ and $<$ in the project's orders? | The project registers instances of Lean's Trans for each pair of steps: ≤ with ≤, < with <, < with ≤, ≤ with <, and the same for ≥ and >.
''', O + 'Orders/Preorder.lean')
    rows(r'''
eq-iff-le-le | State equality in terms of $\le$ in a partial order. | $a=b\iff a\le b\land b\le a$. | le_antisymm_iff
lt-of-le-of-ne | What do $a\le b$ and $a\ne b$ give in a partial order? | $a<b$. | lt_of_le_of_ne
le-iff-lt-or-eq | Split $a\le b$ in a partial order. | $a\le b\iff a<b\lor a=b$. | le_iff_lt_or_eq | Classical: the proof splits on whether $a=b$.
lt-iff-le-and-ne | State $a<b$ with $\le$ and $\ne$ in a partial order. | $a<b\iff a\le b\land a\ne b$. | lt_iff_le_and_ne
h:lt-of-le-of-ne-law | Which law of order lets $a\le b$ and $a\ne b$ give $a<b$? | Antisymmetry. In a preorder $a\le b$ and $b\le a$ can hold with $a\ne b$, and then $a<b$ fails. | lt_of_le_of_ne
''', O + 'Orders/PartialOrder.lean')
    rows(r'''
trichotomy | State trichotomy in a total order. | For all $a$ and $b$: $a<b$, or $a=b$, or $b<a$. | lt_trichotomy | Exactly one of the three holds.
not-le | In a total order, what is $\lnot(a\le b)$? | $b<a$. | not_le
not-lt | In a total order, what is $\lnot(a<b)$? | $b\le a$. | not_lt
lt-or-ge | State the dichotomy of a total order. | For all $a$ and $b$: $a<b$ or $b\le a$. | lt_or_ge | The other form is le_or_gt.
ne-iff-lt-or-gt | In a total order, what is $a\ne b$? | $a<b\lor b<a$. | ne_iff_lt_or_gt
h:not-le-needs-total | In which kind of order does $\lnot(a\le b)$ give $b<a$? | In a total order only. In a partial order $a$ and $b$ can be incomparable: neither $a\le b$ nor $b\le a$. | not_le
''', O + 'Orders/TotalOrder.lean')

    group('order', 'order-comparability', 'Comparable and incomparable elements')
    rows(r'''
comparable | Define: $a$ and $b$ are comparable. | $a\le b\lor b\le a$. | Comparable
incomparable | Define: $a$ and $b$ are incomparable, $a\parallel b$. | $\lnot(a\le b)\land\lnot(b\le a)$. | Incomparable
comparable-properties | Is comparability reflexive? Symmetric? | Reflexive when $\le$ is, and always symmetric. | comparable_symm | The reflexive half is comparable_refl.
cx:comparable-not-transitive | Is comparability transitive? | Not in general. Under inclusion $\{a\}$ and $\{a,b\}$ are comparable, and so are $\{a,b\}$ and $\{b\}$, but $\{a\}$ and $\{b\}$ are not when $a\ne b$.
incomparable-properties | Is $a\parallel a$ possible? Is $\parallel$ symmetric? | No when $\le$ is reflexive, so incomparable elements are different. And $\parallel$ is symmetric. | incomparable_irrefl | The others are incomparable_symm and Incomparable.ne.
either-or | How are comparable and incomparable related? | $a\parallel b\iff\lnot\,\mathrm{Comparable}\ a\ b$. So any two elements are comparable or incomparable. | incomparable_iff_not_comparable | The second sentence is comparable_or_incomparable, which is classical.
comparable-partial | In a partial order, what does "comparable" unfold to with $<$? | $a<b\lor a=b\lor b<a$. | comparable_iff_lt_or_eq_or_gt
total-iff-comparable | State totality with comparability. | The order is total exactly when every two elements are comparable. | isLETotal_iff_forall_comparable
''', O + 'Comparability.lean')

    group('order', 'order-chains', 'Chains and antichains')
    rows(r'''
chain | Define a chain. | A set $S$ in which every two elements are comparable. | IsChain
antichain | Define an antichain. | A set $S$ in which $a\le b$ holds between elements only when $a=b$. | IsAntichain
antichain-incomparable | Give the other usual form of "antichain". | Different elements of $S$ are incomparable: $a\ne b\Rightarrow a\parallel b$ for $a,b\in S$. | isAntichain_iff_incomparable | Classical.
small-sets | Are $\varnothing$ and $\{a\}$ chains? Antichains? | Both are chains and both are antichains. | isChain_singleton | The chain $\{a\}$ needs reflexivity. The other three need no law.
subsets | Is a subset of a chain a chain? Of an antichain an antichain? | Yes to both. | IsChain.subset | The second is IsAntichain.subset.
chain-pair | When is $\{a,b\}$ a chain? | Exactly when $a$ and $b$ are comparable. | isChain_pair_iff
antichain-pair | When is $\{a,b\}$ an antichain? | Exactly when $a=b$ or $a\parallel b$. | isAntichain_pair_iff
chain-union | When is $S\cup T$ a chain? | When $S$ is a chain, $T$ is a chain, and every element of $S$ is comparable with every element of $T$. | isChain_union_iff
chain-nested-union | When is the union of a collection of chains a chain? | When the collection is nested: of any two members, one is a subset of the other. | isChain_sUnion | This is the step that arguments with Zorn's lemma use.
chain-and-antichain | How many elements can a set have that is a chain and an antichain? | At most one: any two of its elements are equal. | IsChain.eq_of_isAntichain
univ-chain | When is the whole type a chain? | Exactly when the order is total. | isChain_univ_iff_isLETotal | So in a total order every set is a chain: isChain_of_total.
chain-trichotomy | What holds for two elements $a$, $b$ of a chain in a partial order? | $a<b\lor a=b\lor b<a$. | IsChain.lt_trichotomy
chain-maximal | In a chain, how do maximal and greatest elements compare? | They are the same: a maximal element of a chain is its greatest element. | IsChain.isGreatest_of_isMaximal | With antisymmetry, IsChain.isMaximal_iff_isGreatest. The same holds for minimal and least.
antichain-maximal | State "antichain" with maximal elements. | $S$ is an antichain exactly when each of its elements is maximal in $S$. Also exactly when each is minimal in $S$. | isAntichain_iff_forall_isMaximal
maximal-elements-antichain | What kind of set do the maximal elements of a set form? | An antichain. So do the minimal elements. | isAntichain_setOf_isMaximal
''', O + 'Chains.lean')

    group('order', 'order-max-min', 'Maximum, minimum and betweenness')
    rows(r'''
d:max | How is $\max(a,b)$ defined in the project? | If $a\le b$ then $b$, else $a$. It needs a decidable $\le$. | max_def
d:min | How is $\min(a,b)$ defined in the project? | If $a\le b$ then $a$, else $b$.
le-max | How do $a$ and $b$ compare with $\max(a,b)$ in a total order? | $a\le\max(a,b)$ and $b\le\max(a,b)$. | le_max_left | The second is le_max_right.
min-le | How does $\min(a,b)$ compare with $a$ and $b$ in a total order? | $\min(a,b)\le a$ and $\min(a,b)\le b$. | min_le_left | The second is min_le_right.
max-eq | When is $\max(a,b)=a$? When is it $b$? | It is $a$ when $b\le a$, and $b$ when $a\le b$. | max_eq_left | The second is max_eq_right.
max-comm | Are max and min commutative? | Yes: $\max(a,b)=\max(b,a)$ and $\min(a,b)=\min(b,a)$. | max_comm | The second is min_comm.
c:max-as-lub | Which three facts say that $\max(a,b)$ is the least upper bound of $\{a,b\}$? | $a\le\max(a,b)$, $b\le\max(a,b)$, and if $a\le c$ and $b\le c$ then $\max(a,b)\le c$. | max_le
''', O + 'MinMax.lean')
    rows(r'''
max-le-iff | When is $\max(a,b)\le c$? | Exactly when $a\le c$ and $b\le c$. | max_le_iff
le-max-iff | When is $a\le\max(b,c)$? | Exactly when $a\le b$ or $a\le c$. | le_max_iff
le-min-iff | When is $c\le\min(a,b)$? | Exactly when $c\le a$ and $c\le b$. | le_min_iff
min-le-iff | When is $\min(b,c)\le a$? | Exactly when $b\le a$ or $c\le a$. | min_le_iff
max-lt-iff | When is $\max(b,c)<a$? | Exactly when $b<a$ and $c<a$. | max_lt_iff
lt-max-iff | When is $a<\max(b,c)$? | Exactly when $a<b$ or $a<c$. | lt_max_iff
lt-min-iff | When is $a<\min(b,c)$? | Exactly when $a<b$ and $a<c$. | lt_min_iff
min-lt-iff | When is $\min(b,c)<a$? | Exactly when $b<a$ or $c<a$. | min_lt_iff
c:and-or-rule | In comparisons with max and min, when is the answer "and" and when "or"? | "And" when the max is on the small side or the min is on the large side: both elements must pass. "Or" when the max is on the large side or the min is on the small side: one element is enough.
''', O + 'MinMaxComparisons.lean')
    rows(r'''
between | Define: $c$ is between $a$ and $b$. | $a\le c\land c\le b$, endpoints allowed. | Between
strictly-between | Define: $c$ is strictly between $a$ and $b$. | $a<c\land c<b$. | StrictlyBetween
between-le | If some element is between $a$ and $b$, how do $a$ and $b$ compare? | $a\le b$. If it is strictly between, $a<b$. | Between.le | The strict form is StrictlyBetween.lt.
''', O + 'Between.lean')

    group('order', 'order-set-comparisons', 'Comparing two sets')
    rows(r'''
set-below | Define: the set $A$ is below the set $B$. | $\forall a\in A,\ \forall b\in B,\ a\le b$. | SetBelow
set-strictly-below | Define: the set $A$ is strictly below the set $B$. | $\forall a\in A,\ \forall b\in B,\ a<b$. | SetStrictlyBelow
cofinal | Define: $B$ cofinally dominates $A$. | $\forall a\in A,\ \exists b\in B,\ a\le b$: every element of $A$ has some element of $B$ above it. | CofinalDominates
coinitial | Define: $A$ coinitially minorizes $B$. | $\forall b\in B,\ \exists a\in A,\ a\le b$: every element of $B$ has some element of $A$ below it. | CoinitialMinorizes
egli-milner | Define the Egli–Milner comparison of $A$ and $B$. | Every element of $A$ has some element of $B$ above it, and every element of $B$ has some element of $A$ below it. | EgliMilner
c:all-all-vs-all-some | What separates "A is below B" from the Egli–Milner comparison? | The quantifiers. Below is for all, for all. Egli–Milner is for all, there exists, in both directions.
below-as-bounds | State "A is below B" with sets of bounds. | $B$ lies in the set of upper bounds of $A$. Equivalently, $A$ lies in the set of lower bounds of $B$. | setBelow_iff_upperBounds | The second is setBelow_iff_lowerBounds.
strictly-below-disjoint | If $A$ is strictly below $B$, what follows about common elements? | $A$ and $B$ are disjoint. | SetStrictlyBelow.disjoint
below-trans | Is "below" transitive for sets? | Through a nonempty middle set: if $A$ is below $B$, $B$ is below $C$ and $B$ is nonempty, then $A$ is below $C$. | SetBelow.trans
h:below-trans-nonempty | Why must the middle set be nonempty for transitivity of "below"? | With $B=\varnothing$ both hypotheses hold for every $A$ and $C$, and $A$ need not be below $C$. | SetBelow.trans
egli-milner-laws | Which laws of order does the Egli–Milner comparison have on sets? | Reflexive and transitive. Not antisymmetric: a strict chain $a<b<c$ gives two different sets, each compared with the other. | EgliMilner.trans | The others are EgliMilner.refl and exists_egliMilner_not_antisymm.
''', O + 'SetOrder.lean')

    group('order', 'order-inclusion', 'Sets ordered by inclusion')
    rows(r'''
order-on-sets | What order do the sets of elements of $X$ carry? | Inclusion: $S\le T$ is $S\subseteq T$, and $S<T$ is proper inclusion, $S\subseteq T\land\lnot(T\subseteq S)$. A partial order, not total. | Set.le_iff_subset | The strict half is lt_iff_subset_and_not_subset.
upper-bound-collection | Under inclusion, what is an upper bound of a collection $C$? | A set that contains every member of $C$. | Set.isUpperBound_iff_forall_subset
lower-bound-collection | Under inclusion, what is a lower bound of a collection $C$? | A set contained in every member of $C$. | Set.isLowerBound_iff_forall_subset
smallest-member | Under inclusion, what is the least element of a collection $C$? | The smallest set in $C$: a member contained in every member. | Set.isLeast_iff_forall_subset
largest-member | Under inclusion, what is the greatest element of a collection $C$? | The largest set in $C$: a member containing every member. | Set.isGreatest_iff_forall_subset
always-bounded | Is every collection bounded under inclusion? | Yes. $\mathrm{univ}$ is an upper bound and $\varnothing$ is a lower bound of every collection. | Set.isUpperBound_univ | The lower half is isLowerBound_empty.
lub-is-union | What is the least upper bound of a collection $C$ under inclusion? | $\bigcup C$: the smallest set containing every member. | Set.isLUB_sUnion
glb-is-inter | What is the greatest lower bound of a collection $C$ under inclusion? | $\bigcap C$: the largest set contained in every member. | Set.isGLB_sInter
lub-two-sets | What are the least upper bound and the greatest lower bound of $\{S,T\}$ under inclusion? | $S\cup T$ and $S\cap T$. | Set.isLUB_union | The second is isGLB_inter.
has-smallest-iff | When does a collection $C$ have a smallest member, and which set is it? | Exactly when $\bigcap C\in C$. The smallest member is then $\bigcap C$. | Set.exists_isLeast_iff_sInter_mem
has-largest-iff | When does a collection $C$ have a largest member, and which set is it? | Exactly when $\bigcup C\in C$. The largest member is then $\bigcup C$. | Set.exists_isGreatest_iff_sUnion_mem
c:smallest-unique | Why does a collection have at most one smallest member? | Inclusion is antisymmetric, so the theorem that a least element is unique applies. No new argument is needed.
c:union-not-member | Is the least upper bound $\bigcup C$ of a collection always a member of $C$? | No. A supremum need not belong to the set. $\bigcup C$ is the largest member only when it is a member.
''', O + 'Inclusion.lean')

    group('order', 'order-closure', 'Closure systems and closure operators')
    rows(r'''
closure-system | Define a closure system. | A collection $C$ that contains the intersection of each of its subcollections: $\forall D\subseteq C,\ \bigcap D\in C$. | Collection.IsClosureSystem
contains-univ | Why does a closure system contain $\mathrm{univ}$? | The empty subcollection is allowed, and its intersection is $\mathrm{univ}$. | Collection.IsClosureSystem.univ_mem
generate | Define the set generated by $B$ in the collection $C$. | The intersection of the members of $C$ that contain $B$: $\bigcap\{S\mid S\in C\land B\subseteq S\}$. | Collection.generate
mem-generate | When does $x$ belong to the set generated by $B$ in $C$? | When $x$ belongs to every member of $C$ that contains $B$. | Collection.mem_generate_iff
generate-contains-seed | How does $B$ compare with the set it generates? | $B$ is a subset of it. | Collection.subset_generate
generate-inside | If $S\in C$ and $B\subseteq S$, how does the set generated by $B$ compare with $S$? | It is a subset of $S$. | Collection.generate_subset_of_mem
generate-member | In a closure system, is the generated set a member? | Yes. | Collection.IsClosureSystem.generate_mem | In a collection that is not a closure system it need not be.
generate-smallest | In a closure system $C$, describe the set generated by $B$ in one phrase. | The smallest member of $C$ that contains $B$. | Collection.IsClosureSystem.isLeast_generate
generate-induction | State induction on a generated set, for a property $p$. | If the elements satisfying $p$ form a member of $C$, and every element of $B$ satisfies $p$, then every element of the set generated by $B$ satisfies $p$. | Collection.generate_induction
generate-mono | How does the generated set change with a larger seed? With a larger collection? | A larger seed generates a larger set. A larger collection generates a smaller set. | Collection.generate_mono | The second is generate_anti.
generate-fixed | In a closure system $C$, which sets generate themselves? | Exactly the members of $C$. | Collection.IsClosureSystem.generate_eq_self_iff
generate-twice | In a closure system, what does generating twice give? | The same as generating once. | Collection.IsClosureSystem.generate_generate
closure-operator | Define a closure operator $F$ on the sets of elements of $X$. | Extensive: $S\subseteq F(S)$. Monotone: $S\subseteq T\Rightarrow F(S)\subseteq F(T)$. Idempotent: $F(F(S))=F(S)$. | IsClosureOperator
system-to-operator | How does a closure system give a closure operator? | Generation: $B\mapsto$ the set generated by $B$. | Collection.IsClosureSystem.isClosureOperator_generate
operator-to-system | How does a closure operator $F$ give a closure system? | Take the sets it leaves unchanged, $\{S\mid F(S)=S\}$. Generation in that system is $F$ again. | IsClosureOperator.generate_setOf_eq_self | That the unchanged sets form a closure system is IsClosureOperator.isClosureSystem_setOf_eq_self.
ex:closure-systems | Name three kinds of collection that are closure systems. | The sets containing a given set. The sets closed under an operation. The sets closed under one step of a monotone operator. | Collection.isClosureSystem_setOf_closed_binary
closure-system-inter | Is the intersection of closure systems a closure system? | Yes, of two and of any set of them: the sets closed under every one of the conditions. | Collection.isClosureSystem_sInter
c:closure-uses | Where does "the smallest set with a property that contains B" appear later? | The closure of a set in a topology, the topology generated by a collection, the σ-algebra generated by a collection, and the subgroup generated by a set. Each is one generation in a closure system.
''', O + 'ClosureSystem.lean')
