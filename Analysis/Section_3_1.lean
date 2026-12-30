import Mathlib.Tactic

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 3.1: Fundamentals (of set theory)

In this section we set up a version of Zermelo-Frankel set theory (with atoms) that tries to be
as faithful as possible to the original text of Analysis I, Section 3.1. All numbering refers to
the original text.

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- A type `Chapter3.SetTheory.Set` of sets
- A type `Chapter3.SetTheory.Object` of objects
- An axiom that every set is (or can be coerced into) an object
- The empty set {syntax term}`∅`, singletons {syntax term}`{y}`, and pairs {syntax term}`{y, z}`
  (and more general finite tuples), with their attendant axioms
- Pairwise union {syntax term}`X ∪ Y`, and their attendant axioms
- Coercion of a set `A` to its associated type `A.toSubtype`, which is a subtype of `Object`, and
  basic API. (This is a technical construction needed to make the Zermelo-Frankel set theory
  compatible with the dependent type theory of Lean.)
- The specification `A.specify P` of a set `A` and a predicate `P: A.toSubtype → Prop` to the
  subset of elements of `A` obeying `P`, and the axiom of specification.
  TODO: somehow implement set builder elaboration for this.
- The replacement `A.replace hP` of a set `A` via a predicate
  `P: A.toSubtype → Object → Prop` obeying a uniqueness condition
  `∀ x y y', P x y ∧ P x y' → y = y'`, and the axiom of replacement.
- A bijective correspondence between the Mathlib natural numbers `ℕ` and a set
  `Chapter3.Nat : Chapter3.Set` (the axiom of infinity).
- Axioms of regularity, power set, and union (used in later sections of this chapter, but not
  required here)
- Connections with Mathlib's notion of a {name}`Set`

The other axioms of Zermelo-Frankel set theory are discussed in later sections.

Some technical notes:
- Mathlib of course has its own notion of a {name}`Set` (or more precisely, a type `Set X`
  associated to each type `X`), which is not compatible with the notion `Chapter3.Set` defined
  here, though we will try to make the notations match as much as possible. This causes some
  notational conflict: for instance, one may need to explicitly specify `(∅:Chapter3.Set)`
  instead of just {syntax term}`∅` to indicate that one is using the `Chapter3.Set` version of the
  empty set, rather than the Mathlib version of the empty set, and similarly for other notation\
  defined here.
- In Analysis I, we chose to work with an "impure" set theory, in which there could be more
  `Object`s than just `Set`s. In the type theory of Lean, this requires treating `Chapter3.Set`
  and `Chapter3.Object` as distinct types. Occasionally this means we have to use a coercion
  `(X: Chapter3.Object)` of a `Chapter3.Set` `X` to make into a `Chapter3.Object`: this is
  mostly needed when manipulating sets of sets.
- Strictly speaking, a set `X:Set` is not a type; however, we will coerce sets to types, and
  specifically to a subtype of `Object`. A similar coercion is in place for Mathlib's
  formalization of sets.
- After this chapter is concluded, the notion of a `Chapter3.SetTheory.Set` will be deprecated in
  favor of the standard Mathlib notion of a {name}`Set` (or more precisely of the type `Set X` of
  a set in a given type `X`). However, due to various technical incompatibilities between set
  theory and type theory, we will not attempt to create a full equivalence between these two
  notions of sets. (As such, this makes this entire chapter optional from the point of view of
  the rest of the book, though we retain it for pedagogical purposes.)


## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their
tips for future users in this section as PRs.

- (Add tip here)
-/

namespace Chapter3

/- The ability to work in multiple universe is not relevant immediately, but
becomes relevant when constructing models of set theory in the Chapter 3 epilogue. -/
universe u v

/-- The axioms of Zermelo-Frankel theory with atoms -/
class SetTheory where
  Set : Type u -- Axiom 3.1
  Object : Type v -- Axiom 3.1
  set_to_object : Set ↪ Object -- Axiom 3.1
  mem : Object → Set → Prop -- Axiom 3.1
  extensionality X Y : (∀ x, mem x X ↔ mem x Y) → X = Y -- Axiom 3.2
  emptyset: Set -- Axiom 3.3
  emptyset_mem x : ¬ mem x emptyset -- Axiom 3.3
  singleton : Object → Set -- Axiom 3.4
  singleton_axiom x y : mem x (singleton y) ↔ x = y -- Axiom 3.4
  union_pair : Set → Set → Set -- Axiom 3.5
  union_pair_axiom X Y x : mem x (union_pair X Y) ↔ (mem x X ∨ mem x Y) -- Axiom 3.5
  specify A (P: Subtype (mem . A) → Prop) : Set -- Axiom 3.6
  specification_axiom A (P: Subtype (mem . A) → Prop) :
    (∀ x, mem x (specify A P) → mem x A) ∧ ∀ x, mem x.val (specify A P) ↔ P x -- Axiom 3.6
  replace A (P: Subtype (mem . A) → Object → Prop)
    (hP: ∀ x y y', P x y ∧ P x y' → y = y') : Set -- Axiom 3.7
  replacement_axiom A (P: Subtype (mem . A) → Object → Prop)
    (hP: ∀ x y y', P x y ∧ P x y' → y = y') : ∀ y, mem y (replace A P hP) ↔ ∃ x, P x y -- Axiom 3.7
  nat : Set -- Axiom 3.8
  nat_equiv : ℕ ≃ Subtype (mem . nat) -- Axiom 3.8
  regularity_axiom A (hA : ∃ x, mem x A) :
    ∃ x, mem x A ∧ ∀ S, x = set_to_object S → ¬ ∃ y, mem y A ∧ mem y S -- Axiom 3.9
  pow : Set → Set → Set -- Axiom 3.11
  function_to_object (X: Set) (Y: Set) :
    (Subtype (mem . X) → Subtype (mem . Y)) ↪ Object -- Axiom 3.11
  powerset_axiom (X: Set) (Y: Set) (F:Object) :
    mem F (pow X Y) ↔ ∃ f: Subtype (mem . Y) → Subtype (mem . X),
    function_to_object Y X f = F -- Axiom 3.11
  union : Set → Set -- Axiom 3.12
  union_axiom A x : mem x (union A) ↔ ∃ S, mem x S ∧ mem (set_to_object S) A -- Axiom 3.12

-- This enables one to use `Set` and `Object` instead of `SetTheory.Set` and `SetTheory.Object`.
export SetTheory (Set Object)

-- This instance implicitly imposes the axioms of Zermelo-Frankel set theory with atoms.
variable [SetTheory]

/-- Definition 3.1.1 (objects can be elements of sets) -/
instance SetTheory.objects_mem_sets : Membership Object Set where
  mem X x := mem x X

-- Now we can use the `∈` notation between our `Object` and `Set`.
example (X: Set) (x: Object) : x ∈ X ↔ SetTheory.mem x X := by rfl

/-- Axiom 3.1 (Sets are objects, coercion). -/
instance SetTheory.sets_are_objects : Coe Set Object where
  coe X := set_to_object X

-- Now we can treat a `Set` as an `Object` when needed.
example (X: Set) : (X: Object) = SetTheory.set_to_object X := rfl

/-- Axiom 3.1 (Sets are objects, injectivity). -/
theorem SetTheory.Set.coe_eq {X Y:Set} (h: (X: Object) = (Y: Object)) : X = Y :=
  set_to_object.inj' h

/-- Axiom 3.1 (Sets are objects, iff lemma). -/
@[simp]
theorem SetTheory.Set.coe_eq_iff (X Y:Set) : (X: Object) = (Y: Object) ↔ X = Y :=
  ⟨coe_eq, by intro rfl; rfl⟩

/-- Axiom 3.2 (Equality of sets). The {attr}`@[ext]` tag allows the {tactic}`ext` tactic to work
    for sets. -/
@[ext]
theorem SetTheory.Set.ext {X Y:Set} (h: ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := extensionality _ _ h

-- Axiom 3.2 (Equality of sets, ext_iff)
#check SetTheory.Set.ext_iff

instance SetTheory.Set.instEmpty : EmptyCollection Set where
  emptyCollection := emptyset

-- Now we can use the `∅` notation to refer to `SetTheory.emptyset`.
example : ∅ = SetTheory.emptyset := rfl

-- Make everything we define in `SetTheory.Set.*` accessible directly.
open SetTheory.Set

/--
  Axiom 3.3 (empty set)
  Note: in some applications one may have to explicitly cast {lean}`(∅ : Set)` to {name}`Set` due
  to Mathlib's existing set theory notation.
-/
@[simp]
theorem SetTheory.Set.not_mem_empty : ∀ x, x ∉ (∅:Set) := emptyset_mem

theorem SetTheory.Set.mem_empty (x : Object) : x ∈ (∅ : Set) ↔ False := ⟨not_mem_empty x, (·.elim)⟩

/-- Empty set has no elements -/
theorem SetTheory.Set.eq_empty_iff_forall_notMem {X:Set} : X = ∅ ↔ (∀ x, x ∉ X) := by
  constructor
  · intro h
    rewrite [h]
    exact not_mem_empty
  intro h
  ext x
  constructor
  · intro hx
    exfalso
    exact h x hx
  intro hx
  exfalso
  exact not_mem_empty x hx

/-- Empty set is unique (why?) -/
theorem SetTheory.Set.empty_unique : ∃! (X:Set), ∀ x, x ∉ X := by
  use ∅
  constructor
  · exact not_mem_empty
  intro X h
  rewrite [eq_empty_iff_forall_notMem]
  exact h

/-- Lemma 3.1.5 (Single choice) -/
lemma SetTheory.Set.nonempty_def {X:Set} (h: X ≠ ∅) : ∃ x, x ∈ X := by
  -- This proof is written to follow the structure of the original text.
  by_contra! this
  have claim (x:Object) : x ∈ X ↔ x ∈ (∅:Set) := by simp [this, not_mem_empty]
  apply ext at claim
  contradiction

theorem SetTheory.Set.nonempty_of_inhabited {X:Set} {x:Object} (h:x ∈ X) : X ≠ ∅ := by
  contrapose h
  rewrite [eq_empty_iff_forall_notMem] at h
  exact h x

instance SetTheory.Set.instSingleton : Singleton Object Set where
  singleton := singleton

-- Now we can use the `{x}` notation for a single element `Set`.
example (x: Object) : {x} = SetTheory.singleton x := rfl

/--
  Axiom 3.4(a) (singleton)
  Note: in some applications one may have to explicitly cast {lean (type := "Set")}`{a}` to
  {name}`Set` due to Mathlib's existing set theory notation.
-/
@[simp]
theorem SetTheory.Set.mem_singleton (x a:Object) : x ∈ ({a}:Set) ↔ x = a := singleton_axiom x a

instance SetTheory.Set.instUnion : Union Set where
  union := union_pair

-- Now we can use the `X ∪ Y` notation for a union of two `Set`s.
example (X Y: Set) : X ∪ Y = SetTheory.union_pair X Y := rfl

/-- Axiom 3.5 (Pairwise union). -/
@[simp]
theorem SetTheory.Set.mem_union (x:Object) (X Y:Set) : x ∈ (X ∪ Y) ↔ (x ∈ X ∨ x ∈ Y) :=
  union_pair_axiom X Y x

instance SetTheory.Set.instInsert : Insert Object Set where
  insert x X := {x} ∪ X

@[simp]
theorem SetTheory.Set.mem_insert (a b: Object) (X: Set) : a ∈ insert b X ↔ a = b ∨ a ∈ X := by
  simp only [insert, Insert.insert, mem_union, mem_singleton]

theorem SetTheory.Set.pair_eq (a b:Object) : ({a,b}:Set) = {a} ∪ {b} := by rfl

/-- Axiom 3.4(b) (pair). Note: in some applications one may have to cast
    {lean (type := "Set")}`{a,b}` to {name}`Set`. -/
@[simp]
theorem SetTheory.Set.mem_pair (x a b:Object) : x ∈ ({a,b}:Set) ↔ (x = a ∨ x = b) := by
  simp only [pair_eq, mem_union, mem_singleton]

@[simp]
theorem SetTheory.Set.mem_triple (x a b c:Object) :
    x ∈ ({a,b,c}:Set) ↔ (x = a ∨ x = b ∨ x = c) := by
  simp only [Insert.insert, mem_union, mem_singleton]

/-- Remark 3.1.8 (why?) -/
theorem SetTheory.Set.singleton_uniq (a:Object) : ∃! (X:Set), ∀ x, x ∈ X ↔ x = a := by
  use {a}
  constructor
  · intro x
    apply mem_singleton
  intro X h
  ext x
  rewrite [h x]
  symm
  apply mem_singleton

/-- Remark 3.1.8 -/
theorem SetTheory.Set.pair_uniq (a b:Object) : ∃! (X:Set), ∀ x, x ∈ X ↔ x = a ∨ x = b := by
  use {a, b}
  constructor
  · intro x
    apply mem_pair
  intro X h
  ext x
  rewrite [h]
  symm
  apply mem_pair

/-- Remark 3.1.8 (why?) -/
theorem SetTheory.Set.pair_comm (a b:Object) : ({a,b}:Set) = {b,a} := by
  ext x
  rewrite [mem_pair, mem_pair]
  tauto

/-- Remark 3.1.8 (why?) -/
@[simp]
theorem SetTheory.Set.pair_self (a:Object) : ({a,a}:Set) = {a} := by
  ext x
  rewrite [mem_pair, mem_singleton]
  tauto

/-- Example 3.1.10 -/
theorem SetTheory.Set.pair_union_pair (a b c:Object) :
    ({a,b}:Set) ∪ {b,c} = {a,b,c} := by
  ext; simp only [mem_union, mem_pair, mem_triple]; tauto

/--
  Remark 3.1.11 (why?)
  (These results can be proven either by a direct rewrite, or by using extensionality.)
-/
theorem SetTheory.Set.union_congr_left (A A' B:Set) (h: A = A') : A ∪ B = A' ∪ B := by rw [h]

/--
  Remark 3.1.11
  (These results can be proven either by a direct rewrite, or by using extensionality.)
-/
theorem SetTheory.Set.union_congr_right (A B B':Set) (h: B = B') : A ∪ B = A ∪ B' := by rw [h]

/-- Lemma 3.1.12 (Basic properties of unions, singletons) / Exercise 3.1.3 -/
theorem SetTheory.Set.singleton_union_singleton (a b:Object) :
    ({a}:Set) ∪ ({b}:Set) = {a,b} := by rfl

/-- Lemma 3.1.12 (Basic properties of unions, commutativity) / Exercise 3.1.3 /
    Proposition 3.1.27(d) / Exercise 3.1.6 -/
theorem SetTheory.Set.union_comm (A B:Set) : A ∪ B = B ∪ A := by
  ext x
  rewrite [mem_union, mem_union]
  tauto

/-- Lemma 3.1.12 (Basic properties of unions, associativity) / Exercise 3.1.3 /
    Proposition 3.1.27(e) / Exercise 3.1.6 -/
theorem SetTheory.Set.union_assoc (A B C:Set) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  -- this proof is written to follow the structure of the original text.
  ext x
  constructor
  . intro hx; rw [mem_union] at hx
    obtain case1 | case2 := hx
    . rw [mem_union] at case1
      obtain case1a | case1b := case1
      . rw [mem_union]; tauto
      have : x ∈ B ∪ C := by rw [mem_union]; tauto
      rw [mem_union]; tauto
    have : x ∈ B ∪ C := by rw [mem_union]; tauto
    rw [mem_union]; tauto
  rewrite [mem_union, mem_union, mem_union, mem_union]
  intro hx
  rcases hx with ha | hb | hc <;> tauto

/-- Lemma 3.1.12 (Basic properties of unions) / Exercise 3.1.3
    Proposition 3.1.27(c) (Union idempotent) / Exercise 3.1.6 -/
@[simp]
theorem SetTheory.Set.union_self (A:Set) : A ∪ A = A := by
  ext x
  rewrite [mem_union]
  constructor
  · intro h
    cases h <;> assumption
  intro h
  left
  exact h

/-- Lemma 3.1.12 (Basic properties of unions) / Exercise 3.1.3 /
    Proposition 3.1.27(a) (Union with empty) / Exercise 3.1.6 -/
@[simp]
theorem SetTheory.Set.union_empty (A:Set) : A ∪ ∅ = A := by
  ext x
  rewrite [mem_union]
  constructor
  · intro h
    rcases h with h | h
    · exact h
    exfalso
    exact nonempty_of_inhabited h rfl
  intro h
  left
  exact h

/-- Lemma 3.1.12 (Basic properties of unions) / Exercise 3.1.3 -/
@[simp]
theorem SetTheory.Set.empty_union (A:Set) : ∅ ∪ A = A := by
  ext x
  rewrite [mem_union]
  constructor
  · intro h
    rcases h with h | h
    · exfalso
      exact nonempty_of_inhabited h rfl
    exact h
  intro h
  right
  exact h

theorem SetTheory.Set.triple_eq (a b c:Object) : {a,b,c} = ({a}:Set) ∪ {b,c} := by rfl

/-- Definition 3.1.14 (Subset). -/
instance SetTheory.Set.instSubset : HasSubset Set where
  Subset X Y := ∀ x, x ∈ X → x ∈ Y

-- Now we can use `⊆` for a subset relationship between two `Set`s.
example (X Y: Set) : X ⊆ Y ↔ ∀ x, x ∈ X → x ∈ Y := by rfl

/--
  Definition 3.1.14 (Strict subset).
  Note that the strict subset operation in Mathlib is denoted {kw (of := «term_⊂_»)}`⊂` rather than
  `⊊`.
-/
instance SetTheory.Set.instSSubset : HasSSubset Set where
  SSubset X Y := X ⊆ Y ∧ X ≠ Y

/-- Now we can use {kw (of := «term_⊂_»)}`⊂` for a strict subset relationship between two
    {name}`Set`s. -/
example (X Y: Set) : X ⊂ Y ↔ X ⊆ Y ∧ X ≠ Y := by rfl

/-- Definition 3.1.14 -/
theorem SetTheory.Set.subset_def (X Y:Set) : X ⊆ Y ↔ ∀ x, x ∈ X → x ∈ Y := by rfl

/--
  Definition 3.1.14
  Note that the strict subset operation in Mathlib is denoted {kw (of := «term_⊂_»)}`⊂` rather
  than `⊊`.
-/
theorem SetTheory.Set.ssubset_def (X Y:Set) : X ⊂ Y ↔ (X ⊆ Y ∧ X ≠ Y) := by rfl

/-- Remark 3.1.15 -/
theorem SetTheory.Set.subset_congr_left {A A' B:Set} (hAA':A = A') (hAB: A ⊆ B) : A' ⊆ B := by
  rewrite [←hAA']
  exact hAB

/-- Examples 3.1.16 (reflexivity) (why?) -/
@[simp, refl]
theorem SetTheory.Set.subset_self (A:Set) : A ⊆ A := by
  intro x h
  exact h

/-- Examples 3.1.16 (the empty set is a subset) (why?) -/
@[simp]
theorem SetTheory.Set.empty_subset (A:Set) : ∅ ⊆ A := by
  intro x h
  exfalso
  exact nonempty_of_inhabited h rfl

/-- Proposition 3.1.17 (Partial ordering by set inclusion, transitivity) -/
theorem SetTheory.Set.subset_trans {A B C:Set} (hAB:A ⊆ B) (hBC:B ⊆ C) : A ⊆ C := by
  -- This proof is written to follow the structure of the original text.
  rewrite [subset_def]
  intro x hx
  rewrite [subset_def] at hAB
  apply hAB x at hx
  apply hBC x at hx
  assumption

/-- Proposition 3.1.17 (Partial ordering by set inclusion, antisymmetry) / Exercise 3.1.4 -/
theorem SetTheory.Set.subset_antisymm (A B:Set) (hAB:A ⊆ B) (hBA:B ⊆ A) : A = B := by
  ext x
  constructor
  · intro h
    exact hAB x h
  intro h
  exact hBA x h

/-- Proposition 3.1.17 (Partial ordering by set inclusion, strict transitivity) / Exercise 3.1.4 -/
theorem SetTheory.Set.ssubset_trans (A B C:Set) (hAB:A ⊂ B) (hBC:B ⊂ C) : A ⊂ C := by
  rewrite [ssubset_def] at *
  constructor
  · exact subset_trans hAB.left hBC.left
  intro n
  rewrite [n] at hAB
  exact hAB.right (subset_antisymm _ _ hAB.left hBC.left)

/--
  This defines the subtype {lean}`A.toSubtype` for any {lean}`A:Set`.
  Note that {lean}`A.toSubtype` gives you a type, similar to how {name}`Object` or {name}`Set` are
  types. A value {given (type := "A.toSubtype")}`x'` of type {lean}`A.toSubtype` combines some
  {given}`x: Object` with a proof that {given}`hx: x ∈ A`.

  To produce an element {name}`x'` of this subtype, use {lean (type := "A.toSubtype")}`⟨x, hx⟩`,
  where {lean}`x: Object` and {lean}`hx: x ∈ A`. The object {name}`x` associated to a subtype
  element {name}`x'` is recovered as {lean}`x'.val`, and the property {name}`hx` that {name}`x`
  belongs to {name}`A` is recovered as {lean}`x'.property`.
-/
abbrev SetTheory.Set.toSubtype (A:Set) := Subtype (fun x ↦ x ∈ A)

example (A: Set) (x: Object) (hx: x ∈ A) : A.toSubtype := ⟨x, hx⟩
example (A: Set) (x': A.toSubtype) : Object := x'.val
example (A: Set) (x': A.toSubtype) : x'.val ∈ A := x'.property

-- In practice, a subtype lets us carry an object with a membership proof as a single value.
-- Compare these two proofs. They are equivalent, but the latter packs `x` and `hx` into `x'`.
example (A B: Set) (x: Object) (hx: x ∈ A) : x ∈ A ∪ B := by simp; left; exact hx
example (A B: Set) (x': A.toSubtype) : x'.val ∈ A ∪ B := by simp; left; exact x'.property

instance : CoeSort (Set) (Type v) where
  coe A := A.toSubtype

-- Now instead of writing `x': A.toSubtype`, we can just write `x': A`.
-- Compare these three proofs. They are equivalent, but the last one reads most concisely.
example (A B: Set) (x: Object) (hx: x ∈ A) : x ∈ A ∪ B := by simp; left; exact hx
example (A B: Set) (x': A.toSubtype) : x'.val ∈ A ∪ B := by simp; left; exact x'.property
example (A B: Set) (x': A) : x'.val ∈ A ∪ B := by simp; left; exact x'.property

/--
  Elements of a set (implicitly coerced to a subtype) are also elements of the set
  (with respect to the membership operation of the set theory).
-/
lemma SetTheory.Set.subtype_property (A:Set) (x:A) : x.val ∈ A := x.property

lemma SetTheory.Set.subtype_coe (A:Set) (x:A) : x.val = x := rfl

lemma SetTheory.Set.coe_inj (A:Set) (x y:A) : x.val = y.val ↔ x = y := Subtype.coe_inj

/--
  If one has a proof {name}`hx` of {lean}`x ∈ A`, then {lean}`A.subtype_mk hx` will then make the
  element of {name}`A` (viewed as a subtype) corresponding to {name}`x`.
-/
def SetTheory.Set.subtype_mk (A:Set) {x:Object} (hx:x ∈ A) : A := ⟨x, hx⟩

@[simp]
lemma SetTheory.Set.subtype_mk_coe {A:Set} {x:Object} (hx:x ∈ A) : A.subtype_mk hx = x := by rfl

abbrev SetTheory.Set.specify (A:Set) (P: A → Prop) : Set := SetTheory.specify A P

/-- Axiom 3.6 (axiom of specification, membership) -/
theorem SetTheory.Set.specification_axiom {A:Set} {P: A → Prop} {x:Object} (h: x ∈ A.specify P) :
    x ∈ A := (SetTheory.specification_axiom A P).1 x h

/-- Axiom 3.6 (axiom of specification, the property holds) -/
theorem SetTheory.Set.specification_axiom' {A:Set} (P: A → Prop) (x:A) :
    x.val ∈ A.specify P ↔ P x :=
  (SetTheory.specification_axiom A P).2 x

/-- Axiom 3.6 (axiom of specification, the specified set is a subset) -/
@[simp]
theorem SetTheory.Set.specification_axiom'' {A:Set} (P: A → Prop) (x:Object) :
    x ∈ A.specify P ↔ ∃ h:x ∈ A, P ⟨x, h⟩ := by
  constructor
  . intro h; use specification_axiom h
    simp [←specification_axiom' P, h]
  intro ⟨h, hP⟩
  simpa [←specification_axiom' P] using hP

/-- (why?) -/
theorem SetTheory.Set.specify_subset {A:Set} (P: A → Prop) : A.specify P ⊆ A := by
  intro x h
  exact specification_axiom h

/-- (why?) This exercise may require some understanding of how subtypes are implemented in Lean. -/
theorem SetTheory.Set.specify_congr {A A':Set} (hAA':A = A') {P: A → Prop} {P': A' → Prop}
    (hPP': (x:Object) → (h:x ∈ A) → (h':x ∈ A') → P ⟨x, h⟩ ↔ P' ⟨x, h'⟩) :
    A.specify P = A'.specify P' := by
  ext x
  rewrite [specification_axiom'', specification_axiom'']
  constructor
  · intro ⟨h, hP⟩
    have h' := h
    rewrite [hAA'] at h'
    use h'
    have h1 := hPP' x h h'
    exact h1.mp hP
  intro ⟨h', hP'⟩
  have h := h'
  rewrite [←hAA'] at h
  use h
  exact (hPP' x h h').mpr hP'

instance SetTheory.Set.instIntersection : Inter Set where
  inter X Y := X.specify (fun x ↦ x.val ∈ Y)

-- Now we can use the `X ∩ Y` notation for an intersection of two `Set`s.
example (X Y: Set) : X ∩ Y = X.specify (fun x ↦ x.val ∈ Y) := rfl

/-- Definition 3.1.22 (Intersections) -/
@[simp]
theorem SetTheory.Set.mem_inter (x:Object) (X Y:Set) : x ∈ (X ∩ Y) ↔ (x ∈ X ∧ x ∈ Y) := by
  constructor
  . intro h; have h' := specification_axiom h; simp [h']
    exact (specification_axiom' _ ⟨x, h'⟩).mp h
  intro ⟨hX, hY⟩; exact (specification_axiom' (fun x ↦ x.val ∈ Y) ⟨x,hX⟩).mpr hY

instance SetTheory.Set.instSDiff : SDiff Set where
  sdiff X Y := X.specify (fun x ↦ x.val ∉ Y)

-- Now we can use the `X \ Y` notation for a difference of two `Set`s.
example (X Y: Set) : X \ Y = X.specify (fun x ↦ x.val ∉ Y) := rfl

/-- Definition 3.1.26 (Difference sets) -/
@[simp]
theorem SetTheory.Set.mem_sdiff (x:Object) (X Y:Set) : x ∈ (X \ Y) ↔ (x ∈ X ∧ x ∉ Y) := by
  constructor
  . intro h; have h' := specification_axiom h; simp [h']
    exact (specification_axiom' _ ⟨x, h'⟩).mp h
  intro ⟨hX, hY⟩; exact (specification_axiom' (fun x ↦ x.val ∉ Y) ⟨x, hX⟩).mpr hY

/-- Proposition 3.1.27(a) / Exercise 3.1.6 -/
theorem SetTheory.Set.inter_empty (A : Set) : A ∩ ∅ = ∅ := by
  ext x
  rewrite [mem_inter, mem_empty]
  tauto

/-- Proposition 3.1.27(b) / Exercise 3.1.6 -/
theorem SetTheory.Set.subset_inter {A X : Set} (hAX : A ⊆ X) : A ∩ X = A := by
  ext x
  rewrite [mem_inter]
  tauto

/-- Proposition 3.1.27(b) (Subset absorption) / Exercise 3.1.6 -/
theorem SetTheory.Set.subset_union {A X: Set} (hAX: A ⊆ X) : A ∪ X = X := by
  ext x
  rewrite [mem_union]
  constructor
  · intro h
    rcases h with a | h
    · exact hAX x a
    exact h
  intro h
  right
  exact h

theorem SetTheory.Set.union_subset {A X: Set} (hAX: A ⊆ X) : X ∪ A = X := by
  rewrite [union_comm]
  exact subset_union hAX

/-- Proposition 3.1.27(c) (Intersection idempotent) / Exercise 3.1.6 -/
@[simp]
theorem SetTheory.Set.inter_self (A:Set) : A ∩ A = A := by
  ext x
  rewrite [mem_inter]
  tauto

/-- Proposition 3.1.27(d) / Exercise 3.1.6 -/
theorem SetTheory.Set.inter_comm (A B:Set) : A ∩ B = B ∩ A := by
  ext x
  rewrite [mem_inter, mem_inter]
  tauto

/-- Proposition 3.1.27(e) / Exercise 3.1.6 -/
theorem SetTheory.Set.inter_assoc (A B C:Set) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  ext x
  rewrite [mem_inter, mem_inter, mem_inter, mem_inter]
  tauto

/-- Proposition 3.1.27(f) (Intersection distributes over union) / Exercise 3.1.6 -/
theorem  SetTheory.Set.inter_union_distrib_left (A B C:Set) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  rewrite [mem_inter, mem_union, mem_union, mem_inter, mem_inter]
  tauto

/-- Proposition 3.1.27(f) (Union distributes over intersection) / Exercise 3.1.6 -/
theorem  SetTheory.Set.union_inter_distrib_left (A B C:Set) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  rewrite [mem_union, mem_inter, mem_inter, mem_union, mem_union]
  tauto

/-- Proposition 3.1.27(g) (Partition of a superset) / Exercise 3.1.6 -/
theorem SetTheory.Set.union_compl {A X:Set} (hAX: A ⊆ X) : A ∪ (X \ A) = X := by
  ext x
  rewrite [mem_union, mem_sdiff]
  tauto

/-- Proposition 3.1.27(g) (Disjoint intersection with complement) / Exercise 3.1.6 -/
theorem SetTheory.Set.inter_compl {A X:Set} : A ∩ (X \ A) = ∅ := by
  ext x
  rewrite [mem_inter, mem_sdiff, mem_empty]
  tauto

/-- Proposition 3.1.27(h) (Complement of a union) / Exercise 3.1.6 -/
theorem SetTheory.Set.compl_union {A B X:Set} : X \ (A ∪ B) = (X \ A) ∩ (X \ B) := by
  ext x
  rewrite [mem_sdiff, mem_inter, mem_sdiff, mem_sdiff, mem_union]
  tauto

/-- Proposition 3.1.27(h) (Complement of an intersection) / Exercise 3.1.6 -/
theorem SetTheory.Set.compl_inter {A B X:Set} : X \ (A ∩ B) = (X \ A) ∪ (X \ B) := by
  ext x
  rewrite [mem_sdiff, mem_inter, mem_union, mem_sdiff, mem_sdiff]
  tauto

/-- Not from textbook: sets form a distributive lattice. -/
instance SetTheory.Set.instDistribLattice : DistribLattice Set where
  le := (· ⊆ ·)
  le_refl := subset_self
  le_trans := fun _ _ _ ↦ subset_trans
  le_antisymm := subset_antisymm
  inf := (· ∩ ·)
  sup := (· ∪ ·)
  le_sup_left := by
    intro A B x a
    rewrite [mem_union]
    left
    exact a
  le_sup_right := by
    intro A B x b
    rewrite [mem_union]
    right
    exact b
  sup_le := by
    intro A B C ac bc x
    rewrite [mem_union]
    tauto
  inf_le_left := by
    intro A B x
    rewrite [mem_inter]
    exact λ h ↦ h.1
  inf_le_right := by
    intro A B x
    rewrite [mem_inter]
    exact λ h ↦ h.2
  le_inf := by
    intro A B C ab ac x
    rewrite [mem_inter]
    exact λ a ↦ ⟨ab x a, ac x a⟩
  le_sup_inf := by
    intro X Y Z; change (X ∪ Y) ∩ (X ∪ Z) ⊆ X ∪ (Y ∩ Z)
    rw [←union_inter_distrib_left]

/-- Sets have a minimal element. -/
instance SetTheory.Set.instOrderBot : OrderBot Set where
  bot := ∅
  bot_le := empty_subset

-- Now we've defined `A ≤ B` to mean `A ⊆ B`, and set `⊥` to `∅`.
-- This makes the `Disjoint` definition from Mathlib work with our `Set`.
example (A B: Set) : (A ≤ B) ↔ (A ⊆ B) := by rfl
example : ⊥ = (∅: Set) := by rfl
example (A B: Set) : Prop := Disjoint A B

/-- Definition of disjointness (using the previous instances) -/
theorem SetTheory.Set.disjoint_iff (A B:Set) : Disjoint A B ↔ A ∩ B = ∅ := by
  convert _root_.disjoint_iff

/-- (why?) -/
example : Disjoint (∅:Set) ∅ := by
  rewrite [disjoint_iff]
  ext x
  rewrite [mem_inter]
  exact ⟨λ h ↦ h.1, λ h ↦ ⟨h, h⟩⟩

abbrev SetTheory.Set.replace (A:Set) {P: A → Object → Prop}
  (hP : ∀ x y y', P x y ∧ P x y' → y = y') : Set := SetTheory.replace A P hP

/-- Axiom 3.7 (Axiom of replacement) -/
@[simp]
theorem SetTheory.Set.replacement_axiom {A:Set} {P: A → Object → Prop}
    (hP: ∀ x y y', P x y ∧ P x y' → y = y') (y:Object) :
    y ∈ A.replace hP ↔ ∃ x, P x y := SetTheory.replacement_axiom A P hP y

abbrev Nat := SetTheory.nat

-- Going forward, we'll use `Nat` as a type.
-- However, notice we've set `Nat` to `SetTheory.nat` which is a `Set` and not a type.
-- The only reason we can write `x: Nat` is because we've previously defined a `CoeSort`
-- coercion that lets us write `x: A` (when `A` is a `Set`) as a shortcut for `x: A.toSubtype`.
-- This is why, whenever you see `x: Nat`, you're really looking at `x: Nat.toSubtype`.
example (x: Nat) : Nat.toSubtype := x
example (x: Nat) : Object := x.val
example (x: Nat) : (x.val ∈ Nat) := x.property
example (o: Object) (ho: o ∈ Nat) : Nat := ⟨o, ho⟩

/-- Axiom 3.8 (Axiom of infinity) -/
def SetTheory.Set.nat_equiv : ℕ ≃ Nat := SetTheory.nat_equiv

-- Below are some API for handling coercions. This may not be the optimal way to set things up.
instance SetTheory.Set.instOfNat {n:ℕ} : OfNat Nat n where
  ofNat := nat_equiv n

-- Now we can define `Nat` with a natural literal.
example : Nat := 5
example : (5 : Nat).val ∈ Nat := (5 : Nat).property

instance SetTheory.Set.instNatCast : NatCast Nat where
  natCast n := nat_equiv n

-- Now we can turn `ℕ` into `Nat`.
example (n : ℕ) : Nat := n
example (n : ℕ) : (n : Nat).val ∈ Nat := (n : Nat).property

instance SetTheory.Set.toNat : Coe Nat ℕ where
  coe n := nat_equiv.symm n

-- Now we can turn `Nat` into `ℕ`.
example (n : Nat) : ℕ := n

instance SetTheory.Object.instNatCast : NatCast Object where
  natCast n := (n:Nat).val

-- Now we can turn `ℕ` into an `Object`.
example (n: ℕ) : Object := n
example (n: ℕ) : Set := {(n: Object)}

instance SetTheory.Object.instOfNat {n:ℕ} : OfNat Object n where
  ofNat := ((n:Nat):Object)

-- Now we can define `Object` with a natural literal.
example : Object := 1
example : Set := {1, 2, 3}

@[simp]
lemma SetTheory.Object.ofnat_eq {n:ℕ} : ((n:Nat):Object) = (n:Object) := rfl

lemma SetTheory.Object.ofnat_eq' {n:ℕ} : (ofNat(n):Object) = (n:Object) := rfl

@[simp]
lemma SetTheory.Object.ofnat_eq'' {n:Nat} : ((n:ℕ):Object) = (n: Object) := by
  simp [Nat.cast, NatCast.natCast, Equiv.apply_symm_apply]

@[simp]
lemma SetTheory.Object.ofnat_eq''' {n:ℕ} {hn} : ((⟨(n:Object), hn⟩: nat): ℕ) = n := by
  simp [Nat.cast, NatCast.natCast, Equiv.symm_apply_apply]

lemma SetTheory.Set.nat_coe_eq {n:ℕ} : (n:Nat) = OfNat.ofNat n := rfl

@[simp]
lemma SetTheory.Set.nat_equiv_inj (n m:ℕ) : (n:Nat) = (m:Nat) ↔ n=m :=
  Equiv.apply_eq_iff_eq nat_equiv

@[simp]
lemma SetTheory.Set.nat_equiv_symm_inj (n m:Nat) : (n:ℕ) = (m:ℕ) ↔ n = m :=
  Equiv.apply_eq_iff_eq nat_equiv.symm

@[simp]
theorem SetTheory.Set.ofNat_inj (n m:ℕ) :
    (ofNat(n) : Nat) = (ofNat(m) : Nat) ↔ ofNat(n) = ofNat(m) := by
  convert nat_equiv_inj _ _

example : (5:Nat) ≠ (3:Nat) := by
  simp

@[simp]
theorem SetTheory.Set.ofNat_inj' (n m:ℕ) :
    (ofNat(n) : Object) = (ofNat(m) : Object) ↔ ofNat(n) = ofNat(m) := by
  simp only [←Object.ofnat_eq, Object.ofnat_eq', Set.coe_inj, Set.nat_equiv_inj]
  rfl

example : (5:Object) ≠ (3:Object) := by
  simp

@[simp]
lemma SetTheory.Set.nat_coe_eq_iff {m n : ℕ} : (m:Object) = ofNat(n) ↔ m = n := by
  exact ofNat_inj' m n

example (n: ℕ) : (n: Object) = 2 ↔ n = 2 := by
  simp

@[simp]
theorem SetTheory.Object.natCast_inj (n m:ℕ) :
    (n : Object) = (m : Object) ↔ n = m := by
  simp [←ofnat_eq, Subtype.val_inj]

@[simp]
lemma SetTheory.Set.nat_equiv_coe_of_coe (n:ℕ) : ((n:Nat):ℕ) = n :=
  Equiv.symm_apply_apply nat_equiv n

@[simp]
lemma SetTheory.Set.nat_equiv_coe_of_coe' (n:Nat) : ((n:ℕ):Nat) = n :=
  Equiv.symm_apply_apply nat_equiv.symm n

@[simp]
lemma SetTheory.Set.nat_equiv_coe_of_coe'' (n:ℕ) : ((ofNat(n):Nat):ℕ) = n :=
  nat_equiv_coe_of_coe n

@[simp]
lemma SetTheory.Set.nat_coe_eq_iff' {m: Nat} {n : ℕ} :
    (m:Object) = (ofNat(n):Object) ↔ (m:ℕ) = ofNat(n) := by
  constructor <;> intro h <;> rw [show m = n by aesop]
  apply nat_equiv_coe_of_coe; rfl

/-- Example 3.1.16 (simplified) -/
example : ({3, 5}:Set) ⊆ {1, 3, 5} := by
  simp only [subset_def, mem_pair, mem_triple]; tauto

/-- Example 3.1.21 (simplified) -/
example : ({3, 5}:Set).specify (fun x ↦ x.val ≠ 3) = ({5}:Set) := by
  ext
  simp only [mem_singleton, specification_axiom'']
  constructor
  · intro ⟨h1, h2⟩; simp only [mem_pair] at h1; tauto
  rintro ⟨rfl⟩; norm_num

/-- Example 3.1.24 -/
example : ({1, 2, 4}:Set) ∩ {2,3,4} = {2, 4} := by
  ext x
  -- Instead of unfolding repetitive branches by hand like earlier,
  -- you can use the `aesop` tactic which does this automatically.
  aesop

/-- Example 3.1.24 -/
example : ({1, 2}:Set) ∩ {3,4} = ∅ := by
  rewrite [eq_empty_iff_forall_notMem]
  aesop

example : ¬Disjoint ({1, 2, 3}:Set) {2,3,4} := by
  rewrite [disjoint_iff]
  intro h
  rewrite [eq_empty_iff_forall_notMem] at h
  aesop

/-- Definition 3.1.26 example -/
example : ({1, 2, 3, 4}:Set) \ {2,4,6} = {1, 3} := by
  apply ext; aesop

/-- Example 3.1.30 -/
example : ({3,5,9}:Set).replace (P := fun x y ↦ ∃ (n:ℕ), x.val = n ∧ y = (n+1:ℕ)) (by aesop)
    = {4,6,10} := by
  ext x
  rewrite [replacement_axiom]
  constructor
  · intro ⟨y, n, h1, h2⟩
    aesop
  intro h
  aesop

/-- Example 3.1.31 -/
example : ({3,5,9}:Set).replace (P := fun _ y ↦ y=1) (by aesop) = {1} := by
  ext; simp only [replacement_axiom]; aesop

/-- Exercise 3.1.1 -/
theorem SetTheory.Set.pair_eq_pair {a b c d:Object} (h: ({a,b}:Set) = {c,d}) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have ha : a ∈ ({a, b} : Set)
  · rewrite [mem_pair]
    left
    rfl
  have hb : b ∈ ({a, b} : Set)
  · rewrite [mem_pair]
    right
    rfl
  rewrite [h, mem_pair] at ha hb
  rcases ha, hb with ⟨ac | ad, bc | bd⟩
  · left
    rewrite [ac, bc, pair_self] at h
    have hd : d ∈ ({c, d} : Set)
    · rewrite [mem_pair]
      right
      rfl
    rewrite [←h, mem_singleton] at hd
    rewrite [bc, hd]
    exact ⟨ac, rfl⟩
  · left
    exact ⟨ac, bd⟩
  · right
    exact ⟨ad, bc⟩
  left
  rewrite [ad, bd, pair_self] at h
  have hc : c ∈ ({c, d} : Set)
  · rewrite [mem_pair]
    left
    rfl
  rewrite [←h, mem_singleton] at hc
  rewrite [ad, bd, hc]
  exact ⟨rfl, rfl⟩

abbrev SetTheory.Set.empty : Set := ∅
abbrev SetTheory.Set.singleton_empty : Set := {(empty: Object)}
abbrev SetTheory.Set.pair_empty : Set := {(empty: Object), (singleton_empty: Object)}
abbrev SetTheory.Set.singleton_singleton_empty : Set := {(singleton_empty : Object)}

/-- Exercise 3.1.2 -/
theorem SetTheory.Set.emptyset_neq_singleton : empty ≠ singleton_empty := by
  intro h
  have ne : (empty : Object) ∈ singleton_empty
  · rw [mem_singleton]
  exact (nonempty_of_inhabited ne).symm h

/-- Exercise 3.1.2 -/
theorem SetTheory.Set.emptyset_neq_pair : empty ≠ pair_empty := by
  intro h
  have ne : (empty : Object) ∈ pair_empty
  · rewrite [mem_pair]
    left
    rfl
  exact (nonempty_of_inhabited ne).symm h

/-- Exercise 3.1.2 -/
theorem SetTheory.Set.singleton_empty_neq_pair : singleton_empty ≠ pair_empty := by
  intro h
  have has : (singleton_empty : Object) ∈ pair_empty
  · rewrite [mem_pair]
    right
    rfl
  have hnt : (singleton_empty : Object) ∉ singleton_empty
  · rewrite [mem_singleton]
    intro eq
    symm at eq
    apply coe_eq at eq
    exact emptyset_neq_singleton eq
  rewrite [h] at has hnt
  exact hnt has

/-- Exercise 3.1.2 -/
theorem SetTheory.Set.singleton_singleton_neq_emptyset : singleton_singleton_empty ≠ empty := by
  intro h
  have ne : (singleton_empty : Object) ∈ singleton_singleton_empty
  · rw [mem_singleton]
  exact nonempty_of_inhabited ne h

/-- Exercise 3.1.2 -/
theorem SetTheory.Set.singleton_singleton_neq_singleton :
    singleton_singleton_empty ≠ singleton_empty := by
  intro h
  have has : (empty : Object) ∈ singleton_empty
  · rw [mem_singleton]
  have hsnt : (empty : Object) ∉ singleton_singleton_empty
  · rw [mem_singleton]
    intro eq
    exact emptyset_neq_singleton (coe_eq eq)
  rewrite [h] at hsnt
  exact hsnt has

/-- Exercise 3.1.2 -/
theorem SetTheory.Set.singleton_singleton_neq_pair : singleton_singleton_empty ≠ pair_empty := by
  intro h
  have has : (empty : Object) ∈ pair_empty
  · rewrite [mem_pair]
    left
    rfl
  have hsnt : (empty : Object) ∉ singleton_singleton_empty
  · rewrite [mem_singleton]
    intro eq
    exact emptyset_neq_singleton (coe_eq eq)
  rewrite [h] at hsnt
  exact hsnt has

/-- Exercise 3.1.5. One can use the {tactic}`tfae_have` and {tactic}`tfae_finish` tactics here. -/
theorem SetTheory.Set.subset_tfae (A B:Set) : [A ⊆ B, A ∪ B = B, A ∩ B = A].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    ext x
    rewrite [mem_union]
    tauto
  tfae_have 2 → 3 := by
    intro h
    ext x
    rewrite [mem_inter, ←h, mem_union]
    tauto
  tfae_have 3 → 1 := by
    intro h x a
    rewrite [←h, mem_inter] at a
    tauto
  tfae_finish

/-- Exercise 3.1.7 (a) -/
theorem SetTheory.Set.inter_subset_left (A B:Set) : A ∩ B ⊆ A := by
  intro x
  rewrite [mem_inter]
  tauto

/-- Exercise 3.1.7 (b) -/
theorem SetTheory.Set.inter_subset_right (A B:Set) : A ∩ B ⊆ B := by
  rewrite [inter_comm]
  exact inter_subset_left _ _

/-- Exercise 3.1.7 (c) -/
@[simp]
theorem SetTheory.Set.subset_inter_iff (A B C:Set) : C ⊆ A ∩ B ↔ C ⊆ A ∧ C ⊆ B := by
  constructor
  · intro h
    constructor
    · exact subset_trans h (inter_subset_left _ _)
    exact subset_trans h (inter_subset_right _ _)
  intro ⟨h1, h2⟩ x c
  rewrite [mem_inter]
  tauto

/-- Exercise 3.1.7 (d) -/
theorem SetTheory.Set.subset_union_left (A B:Set) : A ⊆ A ∪ B := by
  intro x a
  rewrite [mem_union]
  left
  exact a

/-- Exercise 3.1.7 (e) -/
theorem SetTheory.Set.subset_union_right (A B:Set) : B ⊆ A ∪ B := by
  rewrite [union_comm]
  exact subset_union_left _ _

/-- Exercise 3.1.7 (f) -/
@[simp]
theorem SetTheory.Set.union_subset_iff (A B C:Set) : A ∪ B ⊆ C ↔ A ⊆ C ∧ B ⊆ C := by
  constructor
  · intro h
    constructor
    · exact subset_trans (subset_union_left A B) h
    exact subset_trans (subset_union_right A B) h
  intro ⟨h1, h2⟩ x h
  rewrite [mem_union] at h
  tauto

/-- Exercise 3.1.8 (a) -/
@[simp]
theorem SetTheory.Set.inter_union_cancel (A B:Set) : A ∩ (A ∪ B) = A := by
  exact subset_inter (subset_union_left _ _)

/-- Exercise 3.1.8 (b) -/
@[simp]
theorem SetTheory.Set.union_inter_cancel (A B:Set) : A ∪ (A ∩ B) = A := by
  exact union_subset (inter_subset_left _ _)

/-- Exercise 3.1.9 (a) -/
theorem SetTheory.Set.partition_left {A B X:Set} (h_union: A ∪ B = X) (h_inter: A ∩ B = ∅) :
    A = X \ B := by
  ext x
  rewrite [mem_sdiff]
  constructor
  · intro a
    rewrite [←h_union, mem_union]
    constructor
    · left
      exact a
    intro b
    rewrite [←mem_empty x, ←h_inter, mem_inter]
    exact ⟨a, b⟩
  intro ⟨h, nb⟩
  rewrite [←h_union, mem_union] at h
  tauto

/-- Exercise 3.1.9 (b) -/
theorem SetTheory.Set.partition_right {A B X:Set} (h_union: A ∪ B = X) (h_inter: A ∩ B = ∅) :
    B = X \ A := by
  rewrite [union_comm] at h_union
  rewrite [inter_comm] at h_inter
  exact partition_left h_union h_inter

/--
  Exercise 3.1.10
  You may find {name}`Function.onFun_apply` and the {tactic}`fin_cases` tactic useful.
-/
theorem SetTheory.Set.pairwise_disjoint (A B:Set) :
    Pairwise (Function.onFun Disjoint ![A \ B, A ∩ B, B \ A]) := by
  intro i j ne
  rewrite [Function.onFun_apply]
  fin_cases i <;> fin_cases j
  all_goals simp at *
  all_goals clear ne
  all_goals rewrite [disjoint_iff]
  all_goals ext x
  all_goals rewrite [mem_empty]
  all_goals constructor
  <;> try tauto
  all_goals rewrite [mem_inter, mem_sdiff]
  all_goals try rewrite [mem_inter]
  all_goals try rewrite [mem_sdiff]
  · exact λ ⟨⟨_, nb⟩, ⟨_, b⟩⟩ ↦ nb b
  · exact λ ⟨⟨a, _⟩, ⟨_, na⟩⟩ ↦ na a
  · exact λ ⟨⟨_, b⟩, ⟨_, nb⟩⟩ ↦ nb b
  · exact λ ⟨⟨a, _⟩, ⟨_, na⟩⟩ ↦ na a
  · exact λ ⟨⟨_, na⟩, ⟨a, _⟩⟩ ↦ na a
  exact λ ⟨⟨_, na⟩, ⟨a, _⟩⟩ ↦ na a

/-- Exercise 3.1.10 -/
theorem SetTheory.Set.union_eq_partition (A B:Set) : A ∪ B = (A \ B) ∪ (A ∩ B) ∪ (B \ A) := by
  ext x
  rewrite [mem_union, mem_union, mem_union, mem_sdiff, mem_sdiff, mem_inter]
  tauto

/--
  Exercise 3.1.11
  The challenge is to prove this without using {name}`Set.specify`,
  {name}`Set.specification_axiom`, {name}`Set.specification_axiom'`, or anything built from them
  (like differences and intersections).
-/
theorem SetTheory.Set.specification_from_replacement {A:Set} {P: A → Prop} :
    ∃ B, B ⊆ A ∧ ∀ x, x.val ∈ B ↔ P x := by
  set Q := λ x (y : Object) ↦ P x ∧ x = y
  have hQ : ∀ x y y', Q x y ∧ Q x y' → y = y'
  · intro x y y' ⟨hQ, hQ'⟩
    rw [←hQ.right, ←hQ'.right]
  use A.replace hQ
  constructor
  · intro y
    rewrite [replacement_axiom]
    intro ⟨x, ⟨h, eq⟩⟩
    rewrite [←eq]
    exact x.property
  intro y
  constructor
  · rewrite [replacement_axiom hQ y]
    intro ⟨x, ⟨h, eq⟩⟩
    rewrite [coe_inj A x y] at eq
    rewrite [←eq]
    exact h
  intro hP
  rewrite [replacement_axiom hQ]
  use y

/-- Exercise 3.1.12 (unions) -/
theorem SetTheory.Set.subset_union_subset {A B A' B':Set} (hA'A: A' ⊆ A) (hB'B: B' ⊆ B) :
    A' ∪ B' ⊆ A ∪ B := by
  intro x
  rewrite [mem_union, mem_union]
  tauto

/-- Exercise 3.1.12 i (intersections) -/
theorem SetTheory.Set.subset_inter_subset {A B A' B':Set} (hA'A: A' ⊆ A) (hB'B: B' ⊆ B) :
    A' ∩ B' ⊆ A ∩ B := by
  intro x
  rewrite [mem_inter, mem_inter]
  tauto

/-- Exercise 3.1.12 ii (differences: a counterexample) -/
theorem SetTheory.Set.subset_diff_subset_counter :
    ∃ A B A' B':Set, A' ⊆ A ∧ B' ⊆ B ∧ ¬ A' \ B' ⊆ A \ B := by
  use singleton_empty, singleton_empty, singleton_empty, empty
  split_ands
  · intro x
    exact λ a ↦ a
  · intro x
    rewrite [mem_empty]
    exact λ f ↦ f.elim
  intro h
  have h1 : singleton_empty \ empty = singleton_empty
  · ext x
    rewrite [mem_sdiff, mem_empty]
    tauto
  have h2 : singleton_empty \ singleton_empty = empty
  · ext x
    rewrite [mem_sdiff, mem_empty]
    tauto
  rewrite [h1, h2] at h
  clear h1 h2
  rewrite [←mem_empty empty]
  apply h empty
  rw [mem_singleton]

/- Exercise 3.1.12 ii -/
theorem SetTheory.Set.diff_subset_diff {A B A' B' : Set} (hA'A : A' ⊆ A) (hB'B : B' ⊆ B) :
    A' \ B ⊆ A \ B' := by
  intro x
  rewrite [mem_sdiff, mem_sdiff]
  tauto

/-- Exercise 3.1.13 -/
theorem SetTheory.Set.singleton_iff (A:Set) (hA: A ≠ ∅) : (¬∃ B ⊂ A, B ≠ ∅) ↔ ∃ x, A = {x} := by
  constructor
  · intro nh
    apply nonempty_def at hA
    obtain ⟨x, hA⟩ := hA
    use x
    ext a
    rewrite [mem_singleton]
    constructor
    · intro aA
      contrapose! nh
      use {x}
      constructor
      · constructor
        · intro b
          rewrite [mem_singleton]
          intro eq
          rewrite [eq]
          exact hA
        intro xA
        rewrite [←xA, mem_singleton] at aA
        exact nh aA
      intro c
      have h : x ∈ ({x}:Set)
      · rw [mem_singleton]
      rewrite [c, mem_empty] at h
      exact h
    intro ax
    rewrite [ax]
    exact hA
  clear hA
  intro ⟨a, hA⟩ ⟨B, ⟨⟨BssA, BneA⟩, hB⟩⟩
  apply BneA
  clear BneA
  apply nonempty_def at hB
  obtain ⟨b, hB⟩ := hB
  have bA := BssA b hB
  rewrite [hA, mem_singleton] at bA
  ext x
  constructor
  · exact BssA x
  rewrite [hA, mem_singleton]
  intro eq
  rewrite [eq, ←bA]
  exact hB

/-
  Now we introduce connections between this notion of a set, and Mathlib's notion.
  The exercise below will acquiant you with the API for Mathlib's sets.
-/

instance SetTheory.Set.inst_coe_set : Coe Set (_root_.Set Object) where
  coe X := {x | x ∈ X}

-- Now we can convert our `Set` into a Mathlib `_root_.Set`.
-- Notice that Mathlib sets are parameterized by the element type, in our case `Object`.
example (X: Set) : _root_.Set Object := X

/--
  Injectivity of the coercion. Note however that we do NOT assert that the coercion is surjective
  (and indeed Russell's paradox prevents this)
-/
@[simp]
theorem SetTheory.Set.coe_inj' (X Y:Set) :
    (X : _root_.Set Object) = (Y : _root_.Set Object) ↔ X = Y := by
  constructor
  . intro h; apply ext; intro x
    replace h := congr(x ∈ $h); simpa using h
  intro rfl; rfl

/-- Compatibility of the membership operation {kw (of := «term_∈_»)}`∈` -/
theorem SetTheory.Set.mem_coe (X:Set) (x:Object) : x ∈ (X : _root_.Set Object) ↔ x ∈ X := by
  simp

/-- Compatibility of the emptyset -/
theorem SetTheory.Set.coe_empty : ((∅:Set) : _root_.Set Object) = ∅ := by simp

/-- Compatibility of subset -/
theorem SetTheory.Set.coe_subset (X Y:Set) :
    (X : _root_.Set Object) ⊆ (Y : _root_.Set Object) ↔ X ⊆ Y := by
  simp
  rfl

theorem SetTheory.Set.coe_ssubset (X Y:Set) :
    (X : _root_.Set Object) ⊂ (Y : _root_.Set Object) ↔ X ⊂ Y := by
  constructor
  · intro ⟨h1, h2⟩
    constructor
    · exact h1
    intro eq
    apply h2
    rw [eq]
  intro ⟨h1, h2⟩
  constructor
  · intro x h
    exact h1 x h
  intro h
  apply h2
  ext x
  tauto

/-- Compatibility of singleton -/
theorem SetTheory.Set.coe_singleton (x: Object) : (({x}:Set) : _root_.Set Object) = {x} := by simp

/-- Compatibility of union -/
theorem SetTheory.Set.coe_union (X Y: Set) :
    ((X ∪ Y:Set) : _root_.Set Object) = (X : _root_.Set Object) ∪ (Y : _root_.Set Object) := by
  ext x
  simp

/-- Compatibility of pair -/
theorem SetTheory.Set.coe_pair (x y: Object) : (({x, y}:Set) : _root_.Set Object) = {x, y} := by
  ext x
  simp

/-- Compatibility of subtype -/
theorem SetTheory.Set.coe_subtype (X: Set) : (X : _root_.Set Object) = X.toSubtype := by simp

/-- Compatibility of intersection -/
theorem SetTheory.Set.coe_intersection (X Y: Set) :
    ((X ∩ Y:Set) : _root_.Set Object) = (X : _root_.Set Object) ∩ (Y : _root_.Set Object) := by
  ext x
  simp

/-- Compatibility of set difference -/
theorem SetTheory.Set.coe_diff (X Y: Set) :
    ((X \ Y:Set) : _root_.Set Object) = (X : _root_.Set Object) \ (Y : _root_.Set Object) := by
  ext x
  simp

/-- Compatibility of disjointness -/
theorem SetTheory.Set.coe_Disjoint (X Y: Set) :
    Disjoint (X : _root_.Set Object) (Y : _root_.Set Object) ↔ Disjoint X Y := by
  rewrite [disjoint_iff, _root_.Set.disjoint_iff, _root_.Set.subset_def]
  constructor
  · intro h
    ext x
    replace h := h x
    simp at h
    rewrite [mem_inter, mem_empty]
    tauto
  intro h1 x h2
  simp at h2
  rewrite [←mem_inter] at h2
  rewrite [h1, mem_empty] at h2
  trivial

end Chapter3
