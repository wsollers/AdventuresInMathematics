"""Generate Formalization cards and matching Lean examples from one source."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
groups = []
examples = []


def group(slug, title):
    groups.append(dict(slug=slug, title=title, stage=-11 + len(groups), cards=[]))


def card(key, front, back, explanation, *, binders=None, goal=None, proof=None):
    g = groups[-1]
    cid = f'aim.formalization.{g["slug"]}.{key}'
    source = {'note': 'Original Formalization card for this repository; Lean 4.32.1. No Mathlib imports.'}
    c = dict(id=cid, type='example' if proof else 'definition', stage=g['stage'],
             topic=g['title'], difficulty='foundation', front=front, back=back,
             explanation=explanation, source=source, prerequisites=[],
             tags=['formalization', g['slug']], format='lean')
    if proof is not None:
        c['lean_example'] = dict(binders=binders, goal=goal, proof=proof)
        source['note'] += ' The answer is checked by Examples.lean; imported set lemmas may depend on learner proof holes.'
        examples.append(f'-- {cid}\nexample {binders} : {goal} := by\n' +
                        '\n'.join('  ' + line for line in proof.splitlines()))
    g['cards'].append(c)


def ex(key, binders, goal, proof, explanation, prompt='Complete the proof.'):
    card(key, f'{prompt}\n\nexample {binders} : {goal} := by\n  -- your proof',
         proof, explanation, binders=binders, goal=goal, proof=proof)


group('proof-state', 'Reading a proof state')
card('turnstile', 'In a Lean proof state, what does ⊢ Q mean?', 'Q is the current goal: Lean needs a term whose type is Q.', 'The declarations above the turnstile are the local context.')
card('hypothesis', 'What does h : P mean when P : Prop?', 'h is a proof of the proposition P.', 'P is the proposition; h is evidence for it.')
card('element', 'How do x : X and hx : P x differ?', 'x is an element of type X; hx is a proof that P holds of x.', 'Both are typed terms, but they play different mathematical roles.')
card('prop', 'How do P : Prop and h : P differ?', 'P names a proposition. h proves that proposition.', 'A goal P asks for h, not for the expression P itself.')
card('context', 'Does every hypothesis in the context have to appear in your proof?', 'No. Use the evidence needed to prove the goal.', 'An unused hypothesis does not invalidate a proof.')
card('by', 'What does := by introduce in a theorem declaration?', 'A tactic block that constructs a proof of the declared proposition.', 'Tactics guide proof construction; Lean checks the resulting term.')
card('sorry', 'What does sorry mean in this project?', 'An unfinished proof hole, not a verified mathematical argument.', 'Successful elaboration with sorry does not establish a completed proof.')
ex('exact', '(P : Prop) (h : P)', 'P', 'exact h', 'The type of h is exactly the goal.')
card('inaccessible', 'In a proof state, what does the cross in h✝ : P mean?', 'Lean made the name up because the proof gave none. A name with the cross cannot be typed.', 'Give the names when you split: cases h with | inl hP => ..., or rcases h with hP | hQ. Or write rename_i hP afterwards. assumption and contradiction search the context and need no name. inst✝ is the same mark on an instance that was written without a name.')

group('basic-moves', 'Basic proof moves')
ex('intro', '(P : Prop)', 'P → P', 'intro hp\nexact hp', 'intro assumes the antecedent and leaves the consequent as the goal.')
ex('application', '(P Q : Prop) (h : P → Q) (hp : P)', 'Q', 'exact h hp', 'Apply the proof of the implication to a proof of its premise.')
ex('apply', '(P Q : Prop) (h : P → Q) (hp : P)', 'Q', 'apply h\nexact hp', 'apply h works backwards: its conclusion matches Q and its premise becomes the goal P.')
ex('have', '(P Q : Prop) (h : P → Q) (hp : P)', 'Q', 'have hq : Q := h hp\nexact hq', 'have names a derived fact without replacing the main goal.')
ex('have-block', '(P Q : Prop) (h : P → Q) (hp : P)', 'Q', 'have hq : Q := by\n  apply h\n  exact hp\nexact hq', 'A nested by block proves the local fact before the main proof resumes.')
ex('show', '(P : Prop) (hp : P)', 'P', 'show P\nexact hp', 'show states the expected goal explicitly; it must be definitionally equal to the current goal.')
ex('refine', '(P Q : Prop) (hp : P) (hq : Q)', 'P ∧ Q', 'refine ⟨hp, ?_⟩\nexact hq', 'refine supplies a partial proof; ?_ creates the remaining proof obligation.')
card('forward-backward', 'Compare have hq : Q := h hp with apply h when h : P → Q.', 'have derives Q from evidence hp : P. With goal Q, apply h asks you to prove P.', 'Forward reasoning derives facts; backward reasoning reduces the goal to sufficient premises.')
ex('trivial', '(P : Prop) (hp : P)', 'True ∧ P', 'trivial', 'trivial tries a short list of closing steps: the proof of True, assumption, rfl, contradiction, and splitting an ∧ whose two parts it can close. Here it splits the ∧, proves True, and finds hp.')
card('trivial-fails', 'Goal: P ∨ Q, with hp : P in the context. Does trivial close it?', 'No. trivial does not choose a side of an ∨. Write left, then exact hp.', 'The error names the last step trivial tried, not the cause: Tactic `assumption` failed. trivial also gives no witness for an ∃ and does not use intro.')

group('connectives', 'And, or, and iff')
ex('and-intro', '(P Q : Prop) (hp : P) (hq : Q)', 'P ∧ Q', 'constructor\n· exact hp\n· exact hq', 'Conjunction introduction requires both components.')
ex('and-left', '(P Q : Prop) (h : P ∧ Q)', 'P', 'exact h.1', 'Conjunction elimination extracts the first proof; h.2 extracts the second.')
ex('and-right', '(P Q : Prop) (h : P ∧ Q)', 'Q', 'exact h.2', 'The second projection proves Q.')
ex('or-left', '(P Q : Prop) (hp : P)', 'P ∨ Q', 'left\nexact hp', 'To introduce a disjunction, proving either alternative suffices.')
ex('or-right', '(P Q : Prop) (hq : Q)', 'P ∨ Q', 'right\nexact hq', 'right selects Q as the alternative to prove.')
ex('or-elim', '(P Q R : Prop) (h : P ∨ Q) (hp : P → R) (hq : Q → R)', 'R', 'rcases h with hP | hQ\n· exact hp hP\n· exact hq hQ', 'Disjunction elimination requires reaching the same conclusion in both cases.')
ex('iff-intro', '(P Q : Prop) (hpq : P → Q) (hqp : Q → P)', 'P ↔ Q', 'constructor\n· exact hpq\n· exact hqp', 'An iff requires both implication directions.')
ex('iff-mp', '(P Q : Prop) (h : P ↔ Q) (hp : P)', 'Q', 'exact h.mp hp', 'h.mp uses P → Q.')
ex('iff-mpr', '(P Q : Prop) (h : P ↔ Q) (hq : Q)', 'P', 'exact h.mpr hq', 'h.mpr uses Q → P.')

group('quantifiers', 'Quantifiers and witnesses')
ex('forall-intro', '(X : Type) (P : X → Prop) (h : ∀ x, P x)', '∀ x, P x', 'intro x\nexact h x', 'Introduce an arbitrary element; do not choose a special one.')
ex('forall-elim', '(X : Type) (P : X → Prop) (h : ∀ x, P x) (a : X)', 'P a', 'exact h a', 'Universal elimination specializes h at a.')
ex('bounded', '(X : Type) (P Q : X → Prop) (h : ∀ x, P x → Q x) (a : X) (ha : P a)', 'Q a', 'exact h a ha', 'Supply the element first, then its premise proof.')
ex('exists-intro', '(X : Type) (P : X → Prop) (a : X) (ha : P a)', '∃ x, P x', 'exact ⟨a, ha⟩', 'An existential proof packages a witness and proof of its property.')
ex('witness-refine', '(X : Type) (P : X → Prop) (a : X) (ha : P a)', '∃ x, P x', 'refine ⟨a, ?_⟩\nexact ha', 'Choose the witness a, then prove P a.')
ex('obtain', '(X : Type) (P : X → Prop) (h : ∃ x, P x)', '∃ x, P x', 'obtain ⟨a, ha⟩ := h\nexact ⟨a, ha⟩', 'obtain unpacks the witness and its evidence into named local declarations.')
ex('rcases-exists', '(X : Type) (P Q : X → Prop) (h : ∃ x, P x ∧ Q x)', '∃ x, Q x', 'rcases h with ⟨a, hp, hq⟩\nexact ⟨a, hq⟩', 'A nested rcases pattern unpacks an existential and conjunction together.')
card('use', 'Is use a available with this repository’s current Lean imports? How can you supply a witness instead?', 'use is not available in the checked Lean 4.32.1 environment. Use refine ⟨a, ?_⟩, or exact ⟨a, ha⟩ when ha proves the property.', 'Tactic availability depends on imports. Do not import Mathlib to obtain a convenience tactic here.')
ex('choose-spec', '(X : Type) (P : X → Prop) (h : ∃ x, P x)', 'P (Classical.choose h)', 'exact Classical.choose_spec h', 'Classical.choose h is the element chosen from h. Classical.choose_spec h proves that this element has the property. This is classical choice.')
card('choose-vs-obtain', 'Given h : ∃ x, P x, when do you write Classical.choose h instead of obtain ⟨a, ha⟩ := h?', 'Use obtain inside a proof, where any witness will do. Use Classical.choose h when the witness must be a term: in a definition, or named in a statement. Classical.choose_spec h proves its property.', 'Classical choice is not constructive: a definition built from Classical.choose must be marked noncomputable.')

group('negation', 'Negation and contradiction')
card('not-definition', 'What does ¬ P mean in Lean?', 'P → False.', 'To prove a negation, assume P and derive False.')
ex('not-intro', '(P Q : Prop) (h : P → Q) (hnq : ¬ Q)', '¬ P', 'intro hp\nexact hnq (h hp)', 'This is a constructive proof of the contrapositive.')
ex('false', '(P : Prop) (hp : P) (hnp : ¬ P)', 'False', 'exact hnp hp', 'A negation is a function from a proof of P to False.')
ex('false-elim', '(P : Prop) (hf : False)', 'P', 'exact False.elim hf', 'False elimination proves any proposition from a contradiction.')
ex('exfalso', '(P Q : Prop) (hp : P) (hnp : ¬ P)', 'Q', 'exfalso\nexact hnp hp', 'exfalso replaces the goal by False; you must still prove the contradiction.')
ex('contradiction', '(P Q : Prop) (hp : P) (hnp : ¬ P)', 'Q', 'contradiction', 'The tactic finds the incompatible hypotheses already in the context.')
ex('contradiction-ne', '(X : Type) (P : Prop) (a b : X) (h : a ≠ b) (heq : a = b)', 'P', 'contradiction', 'a ≠ b is ¬ (a = b), so h and heq are incompatible and any goal follows. The tactic needs no names: it also finds a hypothesis shown with a cross.')
ex('classical', '(P : Prop) (hnn : ¬ ¬ P)', 'P', 'apply Classical.byContradiction\nintro hnp\nexact hnn hnp', 'Classical reasoning: assume ¬ P and derive False. Double-negation elimination is not generally constructive.')
ex('contrapositive', '(P Q : Prop) (h : ¬ Q → ¬ P)', 'P → Q', 'contrapositive\nexact h', 'The project tactic requires Aim.Common.AimTactic. Changing this goal to its contrapositive uses classical reasoning.')

group('equality', 'Equality and rewriting')
ex('rfl', '(X : Type) (a : X)', 'a = a', 'rfl', 'Reflexivity also works when both sides compute to the same term.')
ex('rw', '(X : Type) (P : X → Prop) (a b : X) (h : a = b) (hb : P b)', 'P a', 'rw [h]\nexact hb', 'Rewriting h changes occurrences of a to b in the goal.')
ex('rw-reverse', '(X : Type) (P : X → Prop) (a b : X) (h : a = b) (ha : P a)', 'P b', 'rw [← h]\nexact ha', 'The left arrow reverses the rewrite direction.')
ex('rw-at', '(X : Type) (P : X → Prop) (a b : X) (h : a = b) (ha : P a)', 'P b', 'rw [h] at ha\nexact ha', 'at ha changes that hypothesis instead of the goal.')
ex('calc', '(X : Type) (a b c : X) (hab : a = b) (hbc : b = c)', 'a = c', 'calc\n  a = b := hab\n  _ = c := hbc', 'calc displays a chain with a proof for each step.')
ex('subst', '(X : Type) (P : X → Prop) (a b : X) (h : a = b) (ha : P a)', 'P b', 'subst b\nexact ha', 'subst uses an equality to eliminate a variable throughout the context and goal.')
ex('iff-rw', '(P Q : Prop) (h : P ↔ Q) (hq : Q)', 'P', 'rw [h]\nexact hq', 'rw can rewrite propositions using an iff, as well as terms using equality.')
card('equality-iff', 'When should a statement use a = b, and when P ↔ Q?', 'Use equality for terms being equal; use iff for propositions implying each other.', 'Lean distinguishes these types even though propositions can also be compared by equality.')

group('definitions', 'Definitions and simplification')
ex('change', '(P : Prop) (h : P → False)', '¬ P', 'change P → False\nexact h', 'change exposes a definitionally equal form without proving a new equivalence.')
ex('unfold', '(P : Prop) (h : P → False)', '¬ P', 'unfold Not\nexact h', 'unfold expands the named definition; here Not P is P → False.')
ex('simp', '(P : Prop) (hp : P)', 'P ∧ True', 'simp [hp]', 'simp uses simplification rules and the supplied hypothesis to normalize the goal.')
ex('simpa', '(P : Prop) (hp : P)', 'P ∧ True', 'simpa using hp', 'simpa simplifies both the goal and the type of the supplied proof.')
ex('simp-only', '(P : Prop) (hp : P)', 'P ∧ True', 'simp only [and_true]\nexact hp', 'simp only restricts the lemma set to the listed rules; basic simplifier reductions still apply.')
ex('simp-at', '(P : Prop) (h : P ∧ True)', 'P', 'simp only [and_true] at h\nexact h', 'Simplification can target a hypothesis.')
card('rw-vs-simp', 'How do rw and simp differ as proof tools?', 'rw performs the directed rewrites you list. simp repeatedly applies simplification rules toward a normal form.', 'Use a small explicit rule list when the transformation itself is what you want to explain.')
card('interface', 'For this project’s sets, should you unfold the predicate representation to prove a membership fact?', 'No. Use the set interface and named membership lemmas such as mem_inter_iff and subset_def.', 'Only the typed-set construction may rely on sets being predicates.')

group('structure', 'Structuring proofs and arguments')
ex('bullets', '(P Q : Prop) (hp : P) (hq : Q)', 'Q ∧ P', 'constructor\n· exact hq\n· exact hp', 'Each bullet focuses one goal. Indentation keeps its proof together.')
ex('rcases-and', '(P Q : Prop) (h : P ∧ Q)', 'Q ∧ P', 'rcases h with ⟨hp, hq⟩\nexact ⟨hq, hp⟩', 'Angle brackets decompose a constructor’s fields, including conjunction proofs.')
ex('obtain-fact', '(P Q : Prop) (h : P → Q) (hp : P)', 'Q', 'obtain hq : Q := h hp\nexact hq', 'obtain can name a derived fact as well as unpack structured evidence.')
ex('named', '(X : Type) (a b : X) (h : a = b)', 'b = a', 'exact Eq.symm (a := a) (b := b) h', 'Named arguments identify parameters explicitly when inference needs guidance.')
card('implicit', 'How do (x : X) and {x : X} differ in a declaration?', '(x : X) is normally supplied explicitly. {x : X} is normally inferred; it can be supplied as (x := a).', 'Curly brackets mark implicit arguments, not set notation in this position.')
card('underscore', 'How do _ and ?_ differ in a proof term?', '_ asks elaboration to infer a term. In refine, ?_ marks a hole to expose as a proof goal.', 'Neither is a completed mathematical proof by itself.')
ex('cases', '(P Q : Prop) (h : P ∨ Q)', 'Q ∨ P', 'cases h with\n| inl hp => exact Or.inr hp\n| inr hq => exact Or.inl hq', 'cases names the constructors explicitly; rcases offers compact destructuring patterns.')
card('scope', 'Can a witness obtained inside one case automatically be used in a different case?', 'No. A declaration is available only within its scope.', 'An existential gives a witness in the current proof context, not a globally chosen element.')

group('sets', 'Set interfaces in Lean')
ex('subset-apply', '(X : Type) (B C : Set X) (a : X) (hBC : B ⊆ C) (ha : a ∈ B)', 'a ∈ C', 'exact (subset_def.mp hBC) a ha', 'Turn subset inclusion into its universal membership implication, then supply a and ha.')
ex('subset-intro', '(X : Type) (S : Set X)', 'S ⊆ S', 'rw [subset_def]\nintro x hx\nexact hx', 'To prove inclusion, take an arbitrary member of the source set.')
ex('inter-elim', '(X : Type) (S T : Set X) (x : X) (h : x ∈ S ∩ T)', 'x ∈ S', 'exact (mem_inter_iff.mp h).1', 'The membership interface produces a conjunction; its first component proves membership in S.')
ex('inter-intro', '(X : Type) (S T : Set X) (x : X) (hs : x ∈ S) (ht : x ∈ T)', 'x ∈ S ∩ T', 'exact mem_inter_iff.mpr ⟨hs, ht⟩', 'Build the conjunction and use the reverse direction of the membership equivalence.')
ex('union-intro', '(X : Type) (S T : Set X) (x : X) (hs : x ∈ S)', 'x ∈ S ∪ T', 'apply mem_union_iff.mpr\nexact Or.inl hs', 'Membership in the left set supplies the left alternative.')
ex('union-elim', '(X : Type) (S T U : Set X) (x : X) (h : x ∈ S ∪ T) (hs : S ⊆ U) (ht : T ⊆ U)', 'x ∈ U', 'rcases mem_union_iff.mp h with hxS | hxT\n· exact (subset_def.mp hs) x hxS\n· exact (subset_def.mp ht) x hxT', 'Eliminate the disjunction and transport membership along the appropriate inclusion.')
ex('indexed-union', '(X I : Type) (F : I → Set X) (x : X) (h : x ∈ ⋃ i, F i)', '∃ i, x ∈ F i', 'exact mem_iUnion_iff.mp h', 'Indexed-union membership gives an existential witness, the index of a containing set.')
card('product', 'After rewriting product membership as x ∈ A ∧ y ∈ B, how do you obtain the two component proofs from h?', 'h.1 proves x ∈ A; h.2 proves y ∈ B.', 'The same conjunction-elimination pattern applies after using the product membership interface.')

group('pairs', 'Ordered pairs')
card('type', 'What is the type of the ordered pair (a, b) when a : X and b : Y?', 'X × Y, the structure Prod X Y. The pair (a, b) is Prod.mk a b.', 'Prod has two fields, fst and snd, and one constructor, Prod.mk. This is Lean’s built-in ordered pair. The project uses it for relations: a relation is a set of such pairs.')
card('projections', 'For p : X × Y, how do you write its first and second entries?', 'p.1 and p.2. Their full names are p.fst and p.snd.', 'The InfoView shows the full names, as in h : (x, y).snd = f (x, y).fst.')
ex('fst', '(X Y : Type) (a : X) (b : Y)', '(a, b).1 = a', 'rfl', 'The entries of a written-out pair are read by computation, so no lemma is needed.')
ex('exact-through', '(X Y : Type) (a : X) (b c : Y) (h : (a, b).2 = c)', 'b = c', 'exact h', 'exact compares up to computation. Lean reduces (a, b).2 to b, so h already is the goal.')
ex('change-at', '(X Y : Type) (a : X) (b c : Y) (h : (a, b).2 = c)', 'b = c', 'change b = c at h\nexact h', 'change restates a hypothesis as something equal to it by computation. After it, h shows as b = c.', prompt='Complete the proof, first making h display as b = c.')
ex('eta', '(X Y : Type) (p : X × Y)', '(p.1, p.2) = p', 'rfl', 'A pair is the pair of its own entries, by computation. The named lemma is Prod.eta.')
ex('injEq', '(X Y : Type) (a c : X) (b d : Y) (h : (a, b) = (c, d))', 'a = c ∧ b = d', 'rw [Prod.mk.injEq] at h\nexact h', 'Before the rewrite, h : (a, b) = (c, d). After it, h : a = c ∧ b = d. The rewrite replaces the whole proposition that h proves.')
card('injEq-name', 'What does the name Prod.mk.injEq say, and what does the lemma state?', 'Prod.mk is the constructor of the pair; inj says it is injective; Eq says the fact is an equation between two propositions:\n((a, b) = (c, d)) = (a = c ∧ b = d).', 'Because it is an equation, rw can use it: wherever the proposition (a, b) = (c, d) appears, rw replaces it by a = c ∧ b = d. Lean generates such a lemma for every constructor.')
ex('inj-obtain', '(X Y : Type) (a c : X) (b d : Y) (h : (a, b) = (c, d))', 'b = d', 'rw [Prod.mk.injEq] at h\nobtain ⟨hac, hbd⟩ := h\nexact hbd', 'After the rewrite h is a conjunction. obtain splits it into hac : a = c and hbd : b = d.')
ex('ext', '(X Y : Type) (p q : X × Y) (h₁ : p.1 = q.1) (h₂ : p.2 = q.2)', 'p = q', 'apply Prod.ext\n· exact h₁\n· exact h₂', 'Prod.ext proves two pairs equal from equality of their first entries and of their second entries. It leaves those two goals.')
ex('obtain-pair', '(X Y : Type) (P : X × Y → Prop) (h : ∀ a b, P (a, b)) (p : X × Y)', 'P p', 'obtain ⟨a, b⟩ := p\nexact h a b', 'obtain replaces a pair that is not written out by a written-out pair (a, b), everywhere in the goal and the context.')
ex('forall', '(X Y : Type) (P : X × Y → Prop) (h : ∀ a b, P (a, b))', '∀ p, P p', 'rw [Prod.forall]\nexact h', 'Prod.forall turns a statement about every pair into a statement about every a and every b.')
ex('exists', '(X Y : Type) (P : X × Y → Prop) (h : ∃ p, P p)', '∃ a b, P (a, b)', 'rw [Prod.exists] at h\nexact h', 'Prod.exists does for ∃ what Prod.forall does for ∀.')
ex('swap', '(X Y : Type) (a : X) (b : Y)', '(a, b).swap = (b, a)', 'rfl', 'Prod.swap exchanges the two entries. The converse of a relation is this, applied to each of its pairs.')
ex('map', '(X Y Z W : Type) (f : X → Z) (g : Y → W) (a : X) (b : Y)', 'Prod.map f g (a, b) = (f a, g b)', 'rfl', 'Prod.map applies one function to each entry.')
ex('uncurry', '(X Y Z : Type) (f : X → Y → Z) (a : X) (b : Y)', 'Function.uncurry f (a, b) = f a b', 'rfl', 'Function.uncurry turns a function of two arguments into a function of one pair. Function.curry goes back.')
ex('triple', '(X Y Z : Type) (a : X) (b : Y) (c : Z)', '((a, b, c) : X × Y × Z).2.1 = b', 'rfl', 'A triple nests to the right: (a, b, c) is (a, (b, c)). Its middle entry is p.2.1.')
ex('pair-in-setOf', '(X Y : Type) (a x : X) (y : Y) (h : (x, y) ∈ {p : X × Y | p.1 = a})', 'x = a', 'rw [mem_setOf_iff] at h\nexact h', 'First open the set-builder with mem_setOf_iff. Then h : (x, y).fst = a, which is x = a by computation.')
card('pair-vs-set', 'Is the ordered pair (a, b) the same thing as the set {a, b}?', 'No. (a, b) is a term of the type X × Y, and its entries may have different types. {a, b} is a set with two elements of one type, Set.pair a b.', 'Set.mem_pair_iff is about the set {a, b}. No set lemma is about the ordered pair; its entries are read by computation.')
card('project-law', 'In this project, which statement says when two ordered pairs are equal?', 'orderedPair_eq_iff, in Aim/SetTheory/Constructions/LeanPair/LeanPair.lean:\n(a, b) = (c, d) ↔ a = c ∧ b = d.', 'It is the one law of the ordered pair contract, OrderedPairInterface. Lean’s pair and the Kuratowski pair each have a certificate that they satisfy it.')

group('errors', 'Diagnosing proof errors')
card('proposition', 'Goal: P. Why is exact P wrong when P : Prop?', 'P is a proposition, not a proof of P. Supply h : P, or construct such a proof.', 'Always compare the type of the supplied expression with the goal.')
card('missing-premise', 'Given h : P → Q and goal Q, why may exact h fail?', 'h proves an implication, not Q. Supply hp : P and write exact h hp, or use apply h to create the premise goal.', 'Applying a theorem and merely naming it are different operations.')
card('direction', 'Given h : P ↔ Q and hq : Q, why does h.mp hq have the wrong input?', 'h.mp expects P. Use h.mpr hq to obtain P.', 'Read the direction before selecting .mp or .mpr.')
card('or-projection', 'Given h : P ∨ Q, can you use h.1 to obtain P?', 'No. A disjunction does not guarantee its left alternative. Split into cases and handle both.', 'Conjunction projections do not apply to disjunctions.')
card('witness-proof', 'Goal: ∃ x, P x. Is choosing a witness a enough?', 'No. You must also prove P a.', 'The existential constructor needs both the witness and its property proof.')
card('chosen-witness', 'Goal: P (Classical.choose h), where h : ∃ x, P x. Why does obtain ⟨a, ha⟩ := h not help?', 'It gives some a with ha : P a, but nothing says that a is the chosen element. Use exact Classical.choose_spec h.', 'An unpacked witness is not known to equal Classical.choose h. Only Classical.choose_spec speaks about the chosen element.')
card('rewrite-location', 'You intended to transform h, but rw [e] changed only the goal. What is missing?', 'The location: write rw [e] at h.', 'The default rewrite location is the goal.')
card('remaining-goals', 'Why can constructor or apply succeed without finishing the proof?', 'They can replace one goal with new obligations. Every remaining goal still needs a proof.', 'Inspect the proof state after each step.')
card('unknown-tactic', 'What should you check after an unknown tactic error?', 'Check spelling, the pinned Lean version, and the file’s imports. Use a supported equivalent where possible.', 'This project does not permit importing Mathlib for tactics; the limited copying exception belongs only in Aim/Common/Tactics.lean.')


def write(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


cards, stages, levels = [], [], []
for g in groups:
    ids = [c['id'] for c in g['cards']]
    write(g['slug'] + '.json', g['cards'])
    stages.append(dict(stage=g['stage'], title=g['title'], file=g['slug'] + '.json', card_ids=ids))
    levels.append(dict(id='formalization-' + g['slug'], title=g['title'], requires=[], card_ids=ids))
    cards.extend(g['cards'])
write('manifest.json', dict(version=1, title='Formalization', stages=stages,
                           cards=[{k: c[k] for k in ['id', 'stage', 'topic', 'type']} for c in cards]))
write('unlock-levels.json', dict(version=1, policy='manual-unlock',
                                default_unlocked=[l['id'] for l in levels], levels=levels))
(ROOT / 'Examples.lean').write_text(
    'import Lean\nimport Aim.Common.Tactics\nimport Aim.Common.AimTactic\nimport Aim.SetTheory.Theorems.Membership\n\n'
    '/-! Generated by generate.py. Checks card answers; does not fill learner exercises. -/\n'
    'namespace Aim\nnamespace Set\n\n' + '\n\n'.join(examples) + '\n\nend Set\nend Aim\n', encoding='utf-8')
print(f'Generated {len(cards)} Formalization cards and {len(examples)} Lean examples.')
