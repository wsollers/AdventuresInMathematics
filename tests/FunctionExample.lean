import Aim.Relations.Functions.Theorems.Graph
import Aim.Relations.Relation.Theorems.Relation
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.Satisfies.NaturalNumbers
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition

/-!
# One addition, two ways to define a function

Place this file in `tests/` in AdventuresInMathematics. In the editor, try
the examples in step 6 first, then follow their proofs back to steps 1–5.
This experiment does not change `Aim` or require Mathlib.

The question: what comes for free when we write `fun x => a + x`, and what
must we prove if we specify the output by an equation instead?
-/

open scoped Aim
open Aim (LeanNat)

namespace William

universe u v w

-- 1. The abbreviation is interchangeable with Lean's arrow, even by `rfl`.
-- The structure is different: it stores a set of pairs and two proofs.
abbrev LeanFunction (X : Type u) (Y : Type v) := X → Y

structure Function (X : Type u) (Y : Type v) where
    graph : Aim.Relation X Y
    total : graph.Total
    singleValued : graph.SingleValued

scoped infixr:25 " ⟶ " => William.Function

variable {X : Type u} {Y : Type v} {Z : Type w}

namespace Function

-- 2. Totality gives a witness. Single-valuedness says it is the only one.
-- `Classical.choose` extracts data from a proof of existence, not an algorithm.
noncomputable def toFun (f : X ⟶ Y) (x : X) : Y :=
    Classical.choose (f.total x)

noncomputable instance : CoeFun (X ⟶ Y) (fun _ => X → Y) := ⟨toFun⟩

theorem apply_mem (f : X ⟶ Y) (x : X) : (x, f x) ∈ f.graph :=
    Classical.choose_spec (f.total x)

theorem mem_graph_iff (f : X ⟶ Y) (x : X) (y : Y) :
    (x, y) ∈ f.graph ↔ y = f x := by
    constructor
    ·
        intro h
        exact f.singleValued x y (f x) h (f.apply_mem x)
    ·
        intro h
        rw [h]
        exact f.apply_mem x

-- 3. Going the other way needs no choice and no facts about arithmetic.
-- Aim already proved both obligations for the graph of ANY Lean function.
def ofFun (g : X → Y) : X ⟶ Y where
    graph := Aim.graph g
    total := Aim.graph_total g
    singleValued := Aim.graph_singleValued g

@[simp] theorem ofFun_apply (g : X → Y) (x : X) : (ofFun g) x = g x :=
    Aim.mem_graph_iff.mp ((ofFun g).apply_mem x)

-- 4. Round trips. Equal values give equal graphs by set extensionality.
-- Once the graphs agree, the proof fields agree by proof irrelevance.
theorem ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
    have sameGraph : f.graph = g.graph := by
        apply Aim.Set.ext
        intro p
        obtain ⟨x, y⟩ := p
        rw [f.mem_graph_iff, g.mem_graph_iff, h]
    obtain ⟨R, hR, sR⟩ := f
    obtain ⟨S, hS, sS⟩ := g
    change R = S at sameGraph
    cases sameGraph
    rfl

theorem toFun_ofFun (g : X → Y) : (ofFun g).toFun = g :=
    funext (ofFun_apply g)

theorem ofFun_toFun (f : X ⟶ Y) : ofFun f.toFun = f :=
    ext (ofFun_apply f.toFun)

-- 5. Set operations inspect the stored graph, not a second copy of it.
def domain (f : X ⟶ Y) : Aim.Set X := f.graph.domain
def range (f : X ⟶ Y) : Aim.Set Y := f.graph.range
def image (f : X ⟶ Y) (A : Aim.Set X) : Aim.Set Y := f.graph.image A
def preimage (f : X ⟶ Y) (B : Aim.Set Y) : Aim.Set X := f.graph.preimage B

theorem domain_eq_univ (f : X ⟶ Y) : f.domain = Aim.Set.univ := by
    apply Aim.Set.ext
    intro x
    exact ⟨fun _ => Aim.Set.mem_univ, fun _ => Aim.Graph.mem_domain_iff.mpr (f.total x)⟩

def Injective (f : X ⟶ Y) : Prop := ∀ ⦃x y : X⦄, f x = f y → x = y
def Surjective (f : X ⟶ Y) : Prop := ∀ y : Y, ∃ x : X, f x = y
def Bijective (f : X ⟶ Y) : Prop := f.Injective ∧ f.Surjective

theorem ofFun_injective_iff (g : X → Y) :
    (ofFun g).Injective ↔ _root_.Function.Injective g := by
    change _root_.Function.Injective (ofFun g).toFun ↔ _
    rw [toFun_ofFun]

theorem ofFun_surjective_iff (g : X → Y) :
    (ofFun g).Surjective ↔ _root_.Function.Surjective g := by
    change _root_.Function.Surjective (ofFun g).toFun ↔ _
    rw [toFun_ofFun]

def identity (X : Type u) : X ⟶ X := ofFun id

noncomputable def comp (g : Y ⟶ Z) (f : X ⟶ Y) : X ⟶ Z :=
    ofFun (fun x => g (f x))

theorem identity_toFun : (identity X).toFun = id := toFun_ofFun id

theorem comp_toFun (g : Y ⟶ Z) (f : X ⟶ Y) :
    (g.comp f).toFun = g.toFun ∘ f.toFun :=
    toFun_ofFun (g.toFun ∘ f.toFun)

end Function

-- Keep the reverse coercion and syntax scoped to William. Outside this
-- namespace, `open scoped William` opts in. `fn` wraps one argument at a time.
scoped instance : Coe (X → Y) (X ⟶ Y) := ⟨Function.ofFun⟩
scoped macro "fn " x:ident " => " body:term : term =>
    `(William.Function.ofFun (fun $x => $body))

-- 6. Addition as a rule. Neither definition needs induction or cancellation.
-- `add a` is itself a graph function; `add a b` is its value at b.
def nativeAdd {N : Type u} [Add N] : LeanFunction N (LeanFunction N N) :=
    fun a b => a + b

def add {N : Type u} [Add N] : N ⟶ N ⟶ N :=
    fn a => fn b => a + b

theorem add_apply {N : Type u} [Add N] (a b : N) : add a b = a + b := by
    simp only [add, Function.ofFun_apply]

#eval nativeAdd (2 : Nat) 3
example : nativeAdd (2 : LeanNat) 3 = 5 := by rfl

-- Try `rfl` before the calculation. Choice does not compute; the theorem
-- restores the original rule, after which LeanNat addition does compute.
example : add (2 : LeanNat) 3 = 5 := by
    calc
        add (2 : LeanNat) 3 = 2 + 3 := add_apply _ _
        _ = 5 := by rfl

-- Native to graph by Coe, then graph to native in an ordinary library call.
def plusTwo : LeanNat ⟶ LeanNat := nativeAdd (2 : LeanNat)

example : plusTwo = add (2 : LeanNat) := by
    apply Function.ext
    intro x
    rw [add_apply]
    exact Function.ofFun_apply (nativeAdd (2 : LeanNat)) x

example : List.map (add (2 : LeanNat)) [0, 1, 3] = [2, 3, 5] := by
    simp only [List.map_cons, List.map_nil, add_apply] <;> rfl

example (A : Aim.Set LeanNat) (h : 3 ∈ A) : 5 ∈ plusTwo.image A := by
    apply Aim.Graph.mem_image_iff.mpr
    refine ⟨3, h, ?_⟩
    exact (Aim.mem_graph_iff (f := nativeAdd (2 : LeanNat)) (x := 3) (y := 5)).mpr rfl

-- 7. Now arithmetic matters. Fixing the FIRST input gives an injection
-- precisely because we may cancel that summand, not just because + is a function.
variable {N : Type u} [Aim.NaturalNumberAddition N]

theorem add_injective (a : N) : (add a).Injective := by
    intro x y h
    rw [add_apply, add_apply] at h
    exact Aim.NaturalNumbers.add_left_cancel a x y h

example (a b : LeanNat) : add a b = add b a := by
    rw [add_apply, add_apply, Aim.NaturalNumbers.add_comm]

-- 8. Start from an equation instead of a rule. Given x, find y such that
-- a + y = (a + a) + x. This time existence and uniqueness are our job.
def shiftGraph (a : N) : Aim.Relation N N :=
    {p | a + p.2 = (a + a) + p.1}

theorem mem_shiftGraph_iff (a x y : N) :
    (x, y) ∈ shiftGraph a ↔ a + y = (a + a) + x :=
    Aim.Set.mem_setOf_iff

theorem shift_solution (a x : N) : (x, a + x) ∈ shiftGraph a :=
    (mem_shiftGraph_iff a x (a + x)).mpr (Aim.NaturalNumbers.add_assoc a a x).symm

def shift (a : N) : N ⟶ N where
    graph := shiftGraph a
    total := fun x => ⟨a + x, shift_solution a x⟩
    singleValued := by
        intro x y z hy hz
        rw [mem_shiftGraph_iff] at hy hz
        exact Aim.NaturalNumbers.add_left_cancel a y z (hy.trans hz.symm)

-- The output we guessed is in the graph, so it must be the chosen output.
theorem shift_eq_add (a : N) : shift a = add a := by
    apply Function.ext
    intro x
    rw [add_apply]
    exact (((shift a).mem_graph_iff x (a + x)).mp (shift_solution a x)).symm

example : shift (2 : LeanNat) 3 = 5 := by
    rw [shift_eq_add, add_apply] <;> rfl

-- Compare constructing the graph with reading a value from it.
#print axioms shift
#print axioms shift_eq_add

end William
