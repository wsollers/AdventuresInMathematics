"""Relations cards: Aim/Relations, and the function names defined from relations."""
GI = 'Aim/Relations/Graph/Interface/'
RI = 'Aim/Relations/Relation/Interface/'
RT = 'Aim/Relations/Relation/Theorems/'
FI = 'Aim/Relations/Functions/Interface/Function.lean'
FT = 'Aim/Relations/Functions/Theorems/'


def build(group, rows):
    group('relations', 'relations-basics', 'Relations, domain, range and converse')
    rows(r'''
relation | Define a relation between elements of $X$ and elements of $Y$. | A set of ordered pairs: a set of elements of $X\times Y$. | Relation
c:set-laws-apply | Why do the laws of sets apply to relations as stated? | A relation is a set of pairs. So equality, inclusion, union, intersection, difference and complement of relations are the set operations, $\varnothing$ is the empty relation and $\mathrm{univ}$ is the relation that holds between everything.
domain | Define the domain of a relation $R$. | $\{x\mid\exists y,\ (x,y)\in R\}$. | Relation.domain | Feferman (2:3-15).
range | Define the range of a relation $R$. | $\{y\mid\exists x,\ (x,y)\in R\}$. | Relation.range | Feferman (2:3-16).
converse | Define the converse of a relation $R$. | The pairs of $R$ with their terms exchanged: $(y,x)$ belongs to the converse exactly when $(x,y)\in R$. | Relation.converse
n:converse-notation | Textbooks write the converse of $R$ as $R^{-1}$. What does the project write, and why? | R.converse. The symbol ⁻¹ is kept for the inverse in a field. | Relation.converse
''', RI + 'Relation.lean')
    rows(r'''
mem-domain | When is $x$ in the domain of $R$? | Exactly when $(x,y)\in R$ for some $y$. | Relation.mem_domain_iff
mem-range | When is $y$ in the range of $R$? | Exactly when $(x,y)\in R$ for some $x$. | Relation.mem_range_iff
inside-box | In which product of sets does every relation $R$ lie? | $R\subseteq\mathrm{dom}\,R\times\mathrm{ran}\,R$. | Relation.subset_domain_prod_range | Feferman (2:3-17).
subset-prod-iff | When is $R\subseteq A\times B$? | Exactly when $\mathrm{dom}\,R\subseteq A$ and $\mathrm{ran}\,R\subseteq B$. | Relation.subset_prod_iff | So the domain and the range are the smallest sets that R holds between.
domain-union | What is the domain of $R\cup S$? | $\mathrm{dom}\,R\cup\mathrm{dom}\,S$. | Relation.domain_union | Suppes, Theorem 5.
domain-inter | Compare the domain of $R\cap S$ with $\mathrm{dom}\,R\cap\mathrm{dom}\,S$. | $\mathrm{dom}(R\cap S)\subseteq\mathrm{dom}\,R\cap\mathrm{dom}\,S$. Equality fails in general. | Relation.domain_inter_subset | Suppes, Theorem 6.
cx:domain-inter-strict | Show that $\mathrm{dom}(R\cap S)$ can be smaller than $\mathrm{dom}\,R\cap\mathrm{dom}\,S$. | $R=\{(1,3)\}$ and $S=\{(1,4)\}$. Then $R\cap S$ is empty, and $1$ is in both domains. | Relation.domain_inter_subset
domain-sdiff | Compare $\mathrm{dom}\,R\setminus\mathrm{dom}\,S$ with the domain of $R\setminus S$. | $\mathrm{dom}\,R\setminus\mathrm{dom}\,S\subseteq\mathrm{dom}(R\setminus S)$. Equality fails in general. | Relation.subset_domain_sdiff | Suppes, Theorem 7.
cx:domain-sdiff-strict | Show that $\mathrm{dom}(R\setminus S)$ can be larger than $\mathrm{dom}\,R\setminus\mathrm{dom}\,S$. | $R=\{(1,3),(1,4)\}$ and $S=\{(1,4)\}$. Then $1$ is in the domain of $R\setminus S$ and also in the domain of $S$. | Relation.subset_domain_sdiff
c:why-union-exact | Why is the domain of a union exact while the domain of an intersection is only an inclusion? | The domain is "there exists $y$". There-exists passes through "or" in both directions. Through "and" it passes one way only: the two witnesses can be different.
range-union | What is the range of $R\cup S$? | $\mathrm{ran}\,R\cup\mathrm{ran}\,S$. | Relation.range_union
mem-converse | When is $(y,x)$ in the converse of $R$? | Exactly when $(x,y)\in R$. | Relation.mem_converse_iff
converse-converse | What is the converse of the converse of $R$? | $R$. | Relation.converse_converse
domain-converse | What is the domain of the converse of $R$? | The range of $R$. | Relation.domain_converse
converse-union | What is the converse of $R\cup S$? | The union of the converses. | Relation.converse_union
''', RT + 'Relation.lean')

    group('relations', 'relations-image', 'Image and preimage')
    rows(r'''
image | Define the image of a set $A$ under a relation $R$. | $\{y\mid\exists x,\ x\in A\land(x,y)\in R\}$. | Relation.image | Suppes writes it R″A (Definition 9, p. 65).
preimage | Define the preimage of a set $B$ under a relation $R$. | $\{x\mid\exists y,\ y\in B\land(x,y)\in R\}$. | Relation.preimage
c:image-vs-range | How does the image differ from the range? | The image takes a set $A$ and collects the second terms of the pairs whose first term is in $A$. The range is the set of all second terms.
c:preimage-laws | For a relation that is not the graph of a function, which set laws does the preimage keep? | The preimage of a union is the union of the preimages. The preimage of an intersection is only contained in the intersection of the preimages. | Relation.preimage
''', RI + 'Relation.lean')
    rows(r'''
mem-image | When is $y$ in the image of $A$ under $R$? | Exactly when $(x,y)\in R$ for some $x\in A$. | Relation.mem_image_iff | Suppes, Theorem 34.
mem-preimage | When is $x$ in the preimage of $B$ under $R$? | Exactly when $(x,y)\in R$ for some $y\in B$. | Relation.mem_preimage_iff
range-as-image | Write the range of $R$ as an image. | The image of the whole of $X$: of $\mathrm{univ}$. | Relation.range_eq_image_univ
domain-as-preimage | Write the domain of $R$ as a preimage. | The preimage of the whole of $Y$: of $\mathrm{univ}$. | Relation.domain_eq_preimage_univ
preimage-as-image | Write the preimage of $B$ under $R$ as an image. | The image of $B$ under the converse of $R$. | Relation.preimage_eq_image_converse | So each theorem about images gives one about preimages.
''', RT + 'Relation.lean')
    rows(r'''
function-range | Define the range of a function $f:X\to Y$. | The set of all values $f(x)$. It is the range of the graph of $f$. | range | A sequence is a function, so its range is the set of its terms.
function-image | Define the image of $A$ under a function $f$. | The set of all values $f(x)$ with $x\in A$. It is the image of $A$ under the graph of $f$. | image
function-preimage | Define the preimage of $B$ under a function $f$. | The set of all $x$ with $f(x)\in B$. It is the preimage of $B$ under the graph of $f$. | preimage
c:one-definition | How does the project define a name such as range, image or preimage for a function? | Once, on relations. The name for a function is that definition applied to the graph of the function, with one theorem giving the textbook form.
''', FI)
    rows(r'''
mem-function-range | When is $y$ in the range of a function $f$? | Exactly when $f(x)=y$ for some $x$. | mem_range_iff
mem-function-image | When is $y$ in the image of $A$ under a function $f$? | Exactly when $f(x)=y$ for some $x\in A$. | mem_image_iff
mem-function-preimage | When is $x$ in the preimage of $B$ under a function $f$? | Exactly when $f(x)\in B$. | mem_preimage_iff | For a relation the preimage says that some output lies in B. A function has one output, so the "some" disappears.
function-range-as-image | Write the range of a function $f$ as an image. | The image of the whole of $X$ under $f$. | range_eq_image_univ
''', FT + 'Image.lean')

    group('relations', 'relations-graphs', 'Relations that are graphs of functions')
    rows(r'''
single-valued | Define: the relation $R$ is single-valued. | No $x$ has two outputs: $(x,y_1)\in R$ and $(x,y_2)\in R$ give $y_1=y_2$. | Graph.SingleValued
total | Define: the relation $R$ is total. | Every $x$ has at least one output: $\forall x,\ \exists y,\ (x,y)\in R$. | Graph.Total
total-on | Define: the relation $R$ is total on the set $A$. | Every $x\in A$ has at least one output. Nothing is said about the elements outside $A$. | Graph.TotalOn
c:total-two-meanings | "Total" is used for relations in two ways in the project. What are they? | A total relation gives every $x$ an output. A total order compares every two elements: $a\le b\lor b\le a$. They are different properties.
''', GI + 'FunctionGraph.lean')
    rows(r'''
total-on-iff | State "total on $A$" with the domain. | $R$ is total on $A$ exactly when $A\subseteq\mathrm{dom}\,R$. | Relation.totalOn_iff_subset_domain
total-on-univ | What is "total on $\mathrm{univ}$"? | Total. | Relation.totalOn_univ_iff
''', RT + 'FunctionGraph.lean')
    rows(r'''
graph | Define the graph of a function $f:X\to Y$. | The relation $\{(x,y)\mid y=f(x)\}$. | graph
''', FI)
    rows(r'''
mem-graph | When is $(x,y)$ in the graph of $f$? | Exactly when $y=f(x)$. | mem_graph_iff
graph-properties | Which two properties does the graph of every function have? | It is total and single-valued. | graph_singleValued | The total half is graph_total.
graph-injective | What follows when two functions have the same graph? | The functions are equal. | graph_injective
graph-iff | Which relations are graphs of functions? | Exactly the relations that are total and single-valued. | Relation.total_and_singleValued_iff
graph-exists | Given a total single-valued relation $R$, which function has graph $R$? | The function that sends $x$ to the one $y$ with $(x,y)\in R$. | Relation.exists_graph_eq | This is unique choice: a value is produced from a proof that exactly one exists.
c:well-defined | What does "well defined" ask of a rule that is given as a relation? | That the relation is total, so a value exists, and single-valued, so the value is unique. Then it is the graph of exactly one function.
''', FT + 'Graph.lean')
