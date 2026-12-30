import Mathlib.Tactic
import Analysis.Section_2_3

/-!
# Analysis I, Chapter 2 epilogue: Isomorphism with the Mathlib natural numbers

In this (technical) epilogue, we show that the "Chapter 2" natural numbers {name}`Chapter2.Nat` are
isomorphic in various senses to the standard natural numbers {lean}`ℕ`.

After this epilogue, {name}`Chapter2.Nat` will be deprecated, and we will instead use the standard
natural numbers {lean}`ℕ` throughout. In particular, one should use the full Mathlib API for
{lean}`ℕ` for all subsequent chapters, in lieu of the {name}`Chapter2.Nat` API.

Filling the sorries here requires both the {name}`Chapter2.Nat` API and the Mathlib API for the
standard natural numbers {lean}`ℕ`. As such, they are excellent exercises to prepare you for the
aforementioned transition.

In second half of this section we also give a fully axiomatic treatment of the natural numbers
via the Peano axioms. The treatment in the preceding three sections was only partially axiomatic,
because we used a specific construction {name}`Chapter2.Nat` of the natural numbers that was an
inductive type, and used that inductive type to construct a recursor. Here, we give some exercises
to show how one can accomplish the same tasks directly from the Peano axioms, without knowing the
specific implementation of the natural numbers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their
tips for future users in this section as PRs.

- (Add tip here)

-/

/-- Converting a Chapter 2 natural number to a Mathlib natural number. -/
abbrev Chapter2.Nat.toNat (n : Chapter2.Nat) : ℕ := match n with
  | zero => 0
  | succ n' => n'.toNat + 1

lemma Chapter2.Nat.zero_toNat : (0 : Chapter2.Nat).toNat = 0 := rfl

lemma Chapter2.Nat.succ_toNat (n : Chapter2.Nat) : (n++).toNat = n.toNat + 1 := rfl

/-- The conversion is a bijection. Here we use the existing capability (from Section 2.1) to map
the Mathlib natural numbers to the Chapter 2 natural numbers. -/
abbrev Chapter2.Nat.equivNat : Chapter2.Nat ≃ ℕ where
  toFun := toNat
  invFun n := (n:Chapter2.Nat)
  left_inv n := by
    induction' n with n hn; rfl
    simp [hn]
    rw [succ_eq_add_one]
  right_inv n := by
    induction' n with n hn; rfl
    simp [←succ_eq_add_one, hn]

/-- The conversion preserves addition. -/
abbrev Chapter2.Nat.map_add : ∀ (n m : Nat), (n + m).toNat = n.toNat + m.toNat := by
  intro n m
  induction' n with n hn
  · rw [show zero = 0 from rfl, zero_add, _root_.Nat.zero_add]
  rw [succ_add, succ_toNat, succ_toNat, hn, _root_.Nat.succ_add]

/-- The conversion preserves multiplication. -/
abbrev Chapter2.Nat.map_mul : ∀ (n m : Nat), (n * m).toNat = n.toNat * m.toNat := by
  intro n m
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [succ_mul, succ_toNat, map_add, _root_.Nat.add_mul, ih, _root_.Nat.one_mul]

/-- The conversion preserves order. -/
abbrev Chapter2.Nat.map_le_map_iff : ∀ {n m : Nat}, n.toNat ≤ m.toNat ↔ n ≤ m := by
  intro n m
  rewrite [le_iff, le_iff_exists_add]
  constructor
  · intro ⟨c, h⟩
    use c
    apply equivNat.injective
    simp only [Equiv.coe_fn_mk]
    rwa [map_add, show ((c : Nat).toNat = c) by exact equivNat.right_inv c]
  intro ⟨a, h⟩
  use a.toNat
  rw [h, map_add]

abbrev Chapter2.Nat.equivNat_ordered_ring : Chapter2.Nat ≃+*o ℕ where
  toEquiv := equivNat
  map_add' := map_add
  map_mul' := map_mul
  map_le_map_iff' := map_le_map_iff

/-- The conversion preserves exponentiation. -/
lemma Chapter2.Nat.pow_eq_pow (n m : Chapter2.Nat) :
    n.toNat ^ m.toNat = (n^m).toNat := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    rw [succ_toNat, pow_succ, map_mul, _root_.pow_succ, ih]

/-- The Peano axioms for an abstract type {name}`Nat` -/
@[ext]
structure PeanoAxioms where
  Nat : Type
  zero : Nat -- Axiom 2.1
  succ : Nat → Nat -- Axiom 2.2
  succ_ne : ∀ n : Nat, succ n ≠ zero -- Axiom 2.3
  succ_cancel : ∀ {n m : Nat}, succ n = succ m → n = m -- Axiom 2.4
  induction : ∀ (P : Nat → Prop),
    P zero → (∀ n : Nat, P n → P (succ n)) → ∀ n : Nat, P n -- Axiom 2.5

namespace PeanoAxioms

/-- The Chapter 2 natural numbers obey the Peano axioms. -/
def Chapter2_Nat : PeanoAxioms where
  Nat := Chapter2.Nat
  zero := Chapter2.Nat.zero
  succ := Chapter2.Nat.succ
  succ_ne := Chapter2.Nat.succ_ne
  succ_cancel := Chapter2.Nat.succ_cancel
  induction := Chapter2.Nat.induction

/-- The Mathlib natural numbers obey the Peano axioms. -/
def Mathlib_Nat : PeanoAxioms where
  Nat := ℕ
  zero := 0
  succ := Nat.succ
  succ_ne := Nat.succ_ne_zero
  succ_cancel := Nat.succ_inj.mp
  induction _ := Nat.rec

/-- One can map the Mathlib natural numbers into any other structure obeying the Peano axioms. -/
abbrev natCast (P : PeanoAxioms) : ℕ → P.Nat := fun n ↦ match n with
  | Nat.zero => P.zero
  | Nat.succ n => P.succ (natCast P n)

/-- One can start the proof here with {syntax tactic}`unfold Function.Injective`, although it is
    not strictly necessary. -/
theorem natCast_injective (P : PeanoAxioms) : Function.Injective P.natCast := by
  unfold Function.Injective  -- not strictly necessary
  intro N1
  induction N1 with
  | zero =>
    intro n h
    unfold natCast at h
    rcases n with _ | n
    · rfl
    simp at h
    exact (P.succ_ne (P.natCast n) h.symm).elim
  | succ n1 ih =>
    intro n2 h
    rcases n2 with _ | n2
    · cases P.succ_ne (P.natCast n1) h
    unfold natCast at h
    apply succ_cancel at h
    simp
    apply ih
    exact h

/-- One can start the proof here with {syntax tactic}`unfold Function.Surjective`, although it is
    not strictly necessary. -/
theorem natCast_surjective (P : PeanoAxioms) : Function.Surjective P.natCast := by
  unfold Function.Surjective  -- not strictly necessary
  apply P.induction
  · use 0
  intro n ⟨a, h⟩
  use a + 1
  rewrite [h.symm]
  rfl

/-- The notion of an equivalence between two structures obeying the Peano axioms.
    The symbol {kw (of := «term_≃_»)}`≃` is an alias for Mathlib's {name}`Equiv` class; for
    instance {lean}`P.Nat ≃ Q.Nat` is an alias for {lean}`_root_.Equiv P.Nat Q.Nat`. -/
class Equiv (P Q : PeanoAxioms) where
  equiv : P.Nat ≃ Q.Nat
  equiv_zero : equiv P.zero = Q.zero
  equiv_succ : ∀ n : P.Nat, equiv (P.succ n) = Q.succ (equiv n)

/-- This exercise will require application of Mathlib's API for the {name}`Equiv` class.
    Some of this API can be invoked automatically via the {tactic}`simp` tactic. -/
abbrev Equiv.symm {P Q: PeanoAxioms} (equiv : Equiv P Q) : Equiv Q P where
  equiv := equiv.equiv.symm
  equiv_zero := by
    rewrite [←equiv.equiv_zero]
    simp
  equiv_succ n := by
    have h := equiv.equiv_succ (equiv.equiv.symm n)
    simp at h
    rewrite [←h]
    simp

/-- This exercise will require application of Mathlib's API for the {name}`Equiv` class.
    Some of this API can be invoked automatically via the {tactic}`simp` tactic. -/
abbrev Equiv.trans {P Q R: PeanoAxioms} (equiv1 : Equiv P Q) (equiv2 : Equiv Q R) : Equiv P R where
  equiv := equiv1.equiv.trans equiv2.equiv
  equiv_zero := by
    rewrite [←equiv2.equiv_zero, ←equiv1.equiv_zero]
    simp
  equiv_succ n := by
    simp
    have s1 := equiv1.equiv_succ n
    have s2 := equiv2.equiv_succ (equiv n)
    rwa [s1]

/-- Useful Mathlib tools for inverting bijections include {name}`Function.surjInv` and
    {name}`Function.invFun`. -/
noncomputable abbrev Equiv.fromNat (P : PeanoAxioms) : Equiv Mathlib_Nat P where
  equiv := {
    toFun := P.natCast
    invFun := Function.surjInv P.natCast_surjective
    left_inv := Function.leftInverse_surjInv ⟨P.natCast_injective, P.natCast_surjective⟩
    right_inv := Function.rightInverse_surjInv P.natCast_surjective
  }
  equiv_zero := rfl
  equiv_succ n := rfl

/-- The task here is to establish that any two structures obeying the Peano axioms are equivalent.
    -/
noncomputable abbrev Equiv.mk' (P Q : PeanoAxioms) : Equiv P Q :=
  Equiv.trans (Equiv.symm (Equiv.fromNat P)) (Equiv.fromNat Q)

/-- There is only one equivalence between any two structures obeying the Peano axioms. -/
theorem Equiv.uniq {P Q : PeanoAxioms} (equiv1 equiv2 : PeanoAxioms.Equiv P Q) :
    equiv1 = equiv2 := by
  obtain ⟨equiv1, equiv_zero1, equiv_succ1⟩ := equiv1
  obtain ⟨equiv2, equiv_zero2, equiv_succ2⟩ := equiv2
  congr
  ext n
  revert n
  apply P.induction
  · rw [equiv_zero1, equiv_zero2]
  intro n h
  rw [equiv_succ1 n, equiv_succ2 n, h]

/-- A sample result: recursion is well-defined on any structure obeying the Peano axioms -/
theorem Nat.recurse_uniq {P : PeanoAxioms} (f: P.Nat → P.Nat → P.Nat) (c: P.Nat) :
    ∃! (a: P.Nat → P.Nat), a P.zero = c ∧ ∀ n, a (P.succ n) = f n (a n) := by
  set p_eq_n := Equiv.mk' P Chapter2_Nat
  set pn := p_eq_n.equiv
  set nf := λ n1 n2 ↦ pn (f (pn.symm n1) (pn.symm n2))
  have ⟨a, ⟨⟨h1, h2⟩, h3⟩⟩ := Chapter2.Nat.recurse_uniq nf (pn c)
  use pn.symm ∘ a ∘ pn
  simp at *
  split_ands
  · rw [p_eq_n.equiv_zero, show Chapter2_Nat.zero = (0:Chapter2.Nat) by rfl, h1,
        Equiv.symm_apply_apply]
  · intro n
    rw [p_eq_n.equiv_succ, show Chapter2_Nat.succ (pn n) = (pn n++) by rfl, h2 (pn n),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  clear h1 h2
  intro y h4 h5
  replace h3 := h3 (pn ∘ y ∘ pn.symm)
  simp at h3
  rewrite [←p_eq_n.symm.equiv_zero,
           show p_eq_n.symm.equiv Chapter2_Nat.zero = pn.symm (0:Chapter2.Nat) by rfl] at h4
  replace h3 := h3 congr(pn $h4)
  clear h4
  have h6 : ∀ (n : Chapter2.Nat), pn (y (pn.symm (n++))) = nf n (pn (y (pn.symm n)))
  · intro n
    rewrite [show pn.symm (n++) = P.succ (pn.symm n) by exact p_eq_n.symm.equiv_succ n,
             h5 (pn.symm n)]
    simp [nf]
  clear h5
  rewrite [←h3 h6]
  ext x
  simp

end PeanoAxioms
