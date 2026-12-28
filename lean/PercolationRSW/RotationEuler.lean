-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Combinatorial Rotation Systems and Euler Excess for Finite Spherical Triangulations

Pure finite-combinatorics proof (zero topology axioms) that for every subgraph
`E ⊆ T.dualGraph.edgeFinset` of a `FiniteSphericalTriangulation`, the dual rotation system
`(D(E), σ_E, α_E)` satisfies the exact genus-0 Euler identity:
`(|F| : ℤ) - |E| + (numCycles (phiE T E) + numIsol T E) - 2 * numComps T E = 0`.
-/

namespace PercolationRSW

open scoped BigOperators Classical
open FiniteSphericalTriangulation

/-! ### 1. Finite Permutation Orbits and Cycle Count `numCycles` -/

/-- Two elements `x, y : X` lie in the same cycle of `p : Equiv.Perm X`. -/
def sameCycleRel {X : Type*} (p : Equiv.Perm X) (x y : X) : Prop :=
  ∃ n : ℕ, (p ^ n) x = y

/-- Orbit of `x` under `p : Equiv.Perm X` as a `Finset`. -/
noncomputable def orbitFinset {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) (x : X) :
    Finset X :=
  Finset.univ.filter (fun y => sameCycleRel p x y)

/-- Number of cycles (orbits) of a permutation `p : Equiv.Perm X` on a finite type `X`. -/
noncomputable def numCycles {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) : ℕ :=
  (Finset.univ.image (orbitFinset p)).card

lemma sameCycleRel_refl {X : Type*} (p : Equiv.Perm X) (x : X) : sameCycleRel p x x :=
  ⟨0, rfl⟩

lemma sameCycleRel_trans {X : Type*} {p : Equiv.Perm X} {x y z : X}
    (h1 : sameCycleRel p x y) (h2 : sameCycleRel p y z) : sameCycleRel p x z := by
  rcases h1 with ⟨n, rfl⟩
  rcases h2 with ⟨m, rfl⟩
  exact ⟨m + n, by rw [pow_add, Equiv.Perm.mul_apply]⟩

lemma exists_pos_pow_eq_self {X : Type*} [Fintype X] (p : Equiv.Perm X) (x : X) :
    ∃ k : ℕ, 0 < k ∧ (p ^ k) x = x := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ => (p ^ n) x) := by
    intro hinj
    haveI : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (by omega)
  refine ⟨b - a, by omega, ?_⟩
  have hba : b = a + (b - a) := by omega
  rw [hba, pow_add, Equiv.Perm.mul_apply] at hab
  exact (p ^ a).injective hab.symm

lemma sameCycleRel_symm {X : Type*} [Fintype X] {p : Equiv.Perm X} {x y : X}
    (h : sameCycleRel p x y) : sameCycleRel p y x := by
  rcases h with ⟨n, rfl⟩
  rcases exists_pos_pow_eq_self p x with ⟨k, hk, hkx⟩
  have hpow : ∀ m : ℕ, (p ^ (m * k)) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hkx, ih]
  refine ⟨(n + 1) * k - n, ?_⟩
  have hle : n ≤ (n + 1) * k := by nlinarith
  have hsum : ((n + 1) * k - n) + n = (n + 1) * k := Nat.sub_add_cancel hle
  rw [← Equiv.Perm.mul_apply, ← pow_add, hsum]
  exact hpow (n + 1)

lemma orbitFinset_eq_iff {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) (x y : X) :
    orbitFinset p x = orbitFinset p y ↔ sameCycleRel p x y := by
  constructor
  · intro h
    have hy : y ∈ orbitFinset p y := Finset.mem_filter.mpr ⟨Finset.mem_univ y, sameCycleRel_refl p y⟩
    rw [← h] at hy
    exact (Finset.mem_filter.mp hy).2
  · intro h
    ext z
    simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => sameCycleRel_trans (sameCycleRel_symm h) hx,
           fun hy => sameCycleRel_trans h hy⟩

/-- Cycle count is invariant under conjugation by an equivalence `e : X ≃ Y`. -/
lemma numCycles_congr {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (p : Equiv.Perm X) :
    numCycles (e.permCongr p) = numCycles p := by
  have hpow1 : ∀ (k : ℕ) (y : Y), ((e.permCongr p) ^ k) y = e ((p ^ k) (e.symm y)) := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [Equiv.permCongr_apply]
  have hpow2 : ∀ (k : ℕ) (x : X), ((e.permCongr p) ^ k) (e x) = e ((p ^ k) x) := fun k x => by
    rw [hpow1, e.symm_apply_apply]
  unfold numCycles
  refine Finset.card_bij (fun S _ => S.image e.symm) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨y, _, rfl⟩
    refine Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, ?_⟩
    ext x
    constructor
    · intro hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨n, rfl⟩
      exact Finset.mem_image.mpr ⟨e ((p ^ n) (e.symm y)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, hpow1 n y⟩, e.symm_apply_apply _⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases (Finset.mem_filter.mp hz).2 with ⟨n, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, by rw [hpow1, e.symm_apply_apply]⟩
  · intro S₁ _ S₂ _ h
    ext y
    have hy := congrArg (fun T => e.symm y ∈ T) h
    simp only [Finset.mem_image, eq_iff_iff] at hy
    constructor
    · intro h1; rcases hy.mp ⟨y, h1, rfl⟩ with ⟨z, hz, hez⟩; exact e.symm.injective hez ▸ hz
    · intro h2; rcases hy.mpr ⟨y, h2, rfl⟩ with ⟨z, hz, hez⟩; exact e.symm.injective hez ▸ hz
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, _, rfl⟩
    refine ⟨orbitFinset (e.permCongr p) (e x), Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩, ?_⟩
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨n, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, by rw [hpow2, e.symm_apply_apply]⟩
    · intro hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨n, rfl⟩
      exact Finset.mem_image.mpr ⟨e ((p ^ n) x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, hpow2 n x⟩, e.symm_apply_apply _⟩

/-- **Transposition cycle-count lemma (same-cycle split)**:
If `a ≠ b` lie in the SAME cycle of `p`, then `numCycles (p * Equiv.swap a b) = numCycles p + 1`. -/
lemma numCycles_mul_swap_of_sameCycle {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) {a b : X}
    (hab : a ≠ b) (hsame : sameCycleRel p a b) :
    numCycles (p * Equiv.swap a b) = numCycles p + 1 := by
  let q : Equiv.Perm X := p * Equiv.swap a b
  have hq_ne : ∀ x : X, x ≠ a → x ≠ b → q x = p x := by
    intro x hxa hxb; simp [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hqa : q a = p b := by simp [q, Equiv.Perm.mul_apply]
  have hqb : q b = p a := by simp [q, Equiv.Perm.mul_apply]
  have hex1 : ∃ k : ℕ, 0 < k ∧ (p ^ k) a = b := by
    rcases hsame with ⟨k, hk⟩
    cases k with
    | zero => exact (hab hk).elim
    | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
  have hex2 : ∃ k : ℕ, 0 < k ∧ (p ^ k) b = a := by
    rcases sameCycleRel_symm hsame with ⟨k, hk⟩
    cases k with
    | zero => exact (hab hk.symm).elim
    | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
  let k₁ := Nat.find hex1
  have hk₁_pos : 0 < k₁ := (Nat.find_spec hex1).1
  have hk₁_eq : (p ^ k₁) a = b := (Nat.find_spec hex1).2
  have hk₁_min : ∀ i, 0 < i → i < k₁ → (p ^ i) a ≠ b :=
    fun i hi1 hi2 h => Nat.find_min hex1 hi2 ⟨hi1, h⟩
  let k₂ := Nat.find hex2
  have hk₂_pos : 0 < k₂ := (Nat.find_spec hex2).1
  have hk₂_eq : (p ^ k₂) b = a := (Nat.find_spec hex2).2
  have hk₂_min : ∀ i, 0 < i → i < k₂ → (p ^ i) b ≠ a :=
    fun i hi1 hi2 h => Nat.find_min hex2 hi2 ⟨hi1, h⟩
  have h1_ne_a : ∀ i, 0 < i → i < k₁ → (p ^ i) a ≠ a := by
    intro i hi1 hi2 hia
    have : (p ^ (k₁ - i)) a = b := by
      have hsum : (k₁ - i) + i = k₁ := Nat.sub_add_cancel (le_of_lt hi2)
      rw [← hia, ← Equiv.Perm.mul_apply, ← pow_add, hsum, hk₁_eq]
    exact hk₁_min (k₁ - i) (by omega) (by omega) this
  have h2_ne_b : ∀ i, 0 < i → i < k₂ → (p ^ i) b ≠ b := by
    intro i hi1 hi2 hib
    have : (p ^ (k₂ - i)) b = a := by
      have hsum : (k₂ - i) + i = k₂ := Nat.sub_add_cancel (le_of_lt hi2)
      rw [← hib, ← Equiv.Perm.mul_apply, ← pow_add, hsum, hk₂_eq]
    exact hk₂_min (k₂ - i) (by omega) (by omega) this
  have hq_b : ∀ i, 1 ≤ i → i ≤ k₁ → (q ^ i) b = (p ^ i) a := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => simp [hqb]
      | succ i =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        rw [hq_ne _ (h1_ne_a (i + 1) (by omega) (by omega)) (hk₁_min (i + 1) (by omega) (by omega))]
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hq_a : ∀ i, 1 ≤ i → i ≤ k₂ → (q ^ i) a = (p ^ i) b := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => simp [hqa]
      | succ i =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        rw [hq_ne _ (hk₂_min (i + 1) (by omega) (by omega)) (h2_ne_b (i + 1) (by omega) (by omega))]
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hq_a_per : (q ^ k₂) a = a := (hq_a k₂ hk₂_pos (le_refl _)).trans hk₂_eq
  have hq_a_mod : ∀ n : ℕ, (q ^ n) a = (q ^ (n % k₂)) a := by
    intro n
    have hmult : ∀ m : ℕ, (q ^ (k₂ * m)) a = a := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hq_a_per, ih]
    have hn : (q ^ n) a = (q ^ (k₂ * (n / k₂) + n % k₂)) a := by rw [Nat.div_add_mod]
    rw [hn, add_comm, pow_add, Equiv.Perm.mul_apply, hmult]
  have hnot_ab : ¬ sameCycleRel q a b := by
    rintro ⟨n, hn⟩
    rw [hq_a_mod n] at hn
    have hlt : n % k₂ < k₂ := Nat.mod_lt n hk₂_pos
    cases hm : n % k₂ with
    | zero => rw [hm] at hn; exact hab hn
    | succ j =>
      rw [hm] at hn
      rw [hq_a (j + 1) (by omega) (by omega)] at hn
      exact h2_ne_b (j + 1) (by omega) (by omega) hn
  have hother : ∀ x : X, ¬ sameCycleRel p a x → orbitFinset q x = orbitFinset p x := by
    intro x hx
    have hstep : ∀ n : ℕ, (q ^ n) x = (p ^ n) x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hnea : (p ^ n) x ≠ a := fun h => hx (sameCycleRel_symm ⟨n, h⟩)
        have hneb : (p ^ n) x ≠ b := fun h =>
          hx (sameCycleRel_trans hsame (sameCycleRel_symm ⟨n, h⟩))
        rw [hq_ne _ hnea hneb, ← Equiv.Perm.mul_apply, ← pow_succ']
    ext y
    constructor
    · intro hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨n, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, (hstep n).symm⟩
    · intro hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨n, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, hstep n⟩
  have hsplit : ∀ x : X, sameCycleRel p a x → sameCycleRel q a x ∨ sameCycleRel q b x := by
    intro x hx
    have hper_p : (p ^ (k₁ + k₂)) a = a := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hk₁_eq, hk₂_eq]
    rcases hx with ⟨n, rfl⟩
    have hmod_p : (p ^ n) a = (p ^ (n % (k₁ + k₂))) a := by
      have hmult : ∀ m : ℕ, (p ^ ((k₁ + k₂) * m)) a = a := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper_p, ih]
      have hdiv : n = n % (k₁ + k₂) + (k₁ + k₂) * (n / (k₁ + k₂)) :=
        (Nat.mod_add_div n (k₁ + k₂)).symm
      have hn : (p ^ n) a = (p ^ (n % (k₁ + k₂) + (k₁ + k₂) * (n / (k₁ + k₂)))) a := by
        rw [← hdiv]
      rw [hn, pow_add, Equiv.Perm.mul_apply, hmult]
    rw [hmod_p]
    set r := n % (k₁ + k₂)
    have hr : r < k₁ + k₂ := Nat.mod_lt n (by omega)
    by_cases hr0 : r = 0
    · left; rw [hr0]; exact sameCycleRel_refl q a
    · by_cases hr1 : r ≤ k₁
      · right; exact ⟨r, hq_b r (by omega) hr1⟩
      · left
        refine ⟨r - k₁, ?_⟩
        rw [hq_a (r - k₁) (by omega) (by omega), ← hk₁_eq, ← Equiv.Perm.mul_apply, ← pow_add,
            Nat.sub_add_cancel (by omega)]
  let Op := Finset.univ.image (orbitFinset p)
  let Oq := Finset.univ.image (orbitFinset q)
  have hmem_pa : orbitFinset p a ∈ Op := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hneq_qab : orbitFinset q a ≠ orbitFinset q b := fun h =>
    hnot_ab ((orbitFinset_eq_iff q a b).mp h)
  have hqa_notin : orbitFinset q a ∉ Op.erase (orbitFinset p a) := by
    intro hmem
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hmem) with ⟨x, _, hx⟩
    have hax : a ∈ orbitFinset p x := by
      rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, sameCycleRel_refl q a⟩
    have hpx : orbitFinset p x = orbitFinset p a :=
      (orbitFinset_eq_iff p x a).mpr (Finset.mem_filter.mp hax).2
    exact (Finset.mem_erase.mp hmem).1 (hx.symm.trans hpx)
  have hqb_notin : orbitFinset q b ∉ Op.erase (orbitFinset p a) := by
    intro hmem
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hmem) with ⟨x, _, hx⟩
    have hbx : b ∈ orbitFinset p x := by
      rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, sameCycleRel_refl q b⟩
    have hpx : orbitFinset p x = orbitFinset p a :=
      (orbitFinset_eq_iff p x a).mpr (sameCycleRel_trans (Finset.mem_filter.mp hbx).2 (sameCycleRel_symm hsame))
    exact (Finset.mem_erase.mp hmem).1 (hx.symm.trans hpx)
  have hOq_eq : Oq = insert (orbitFinset q a) (insert (orbitFinset q b) (Op.erase (orbitFinset p a))) := by
    ext S
    simp only [Oq, Op, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : sameCycleRel p a x
      · rcases hsplit x hx with h1 | h2
        · left; exact ((orbitFinset_eq_iff q a x).mpr h1).symm
        · right; left; exact ((orbitFinset_eq_iff q b x).mpr h2).symm
      · right; right
        refine ⟨?_, x, (hother x hx).symm⟩
        intro heq
        rw [hother x hx] at heq
        exact hx (sameCycleRel_symm ((orbitFinset_eq_iff p x a).mp heq))
    · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · have hx : ¬ sameCycleRel p a x := fun h => hne ((orbitFinset_eq_iff p x a).mpr (sameCycleRel_symm h))
        exact ⟨x, hother x hx⟩
  change Oq.card = Op.card + 1
  rw [hOq_eq, Finset.card_insert_of_notMem (by simp [hneq_qab, hqa_notin]),
      Finset.card_insert_of_notMem hqb_notin, Finset.card_erase_of_mem hmem_pa]
  have hpos : 1 ≤ Op.card := Finset.card_pos.mpr ⟨orbitFinset p a, hmem_pa⟩
  omega

/-- **Transposition cycle-count lemma (different-cycle merge)**:
If `a` and `b` lie in DIFFERENT cycles of `p`, then
`numCycles (p * Equiv.swap a b) + 1 = numCycles p`. -/
lemma numCycles_mul_swap_of_not_sameCycle {X : Type*} [Fintype X] [DecidableEq X]
    (p : Equiv.Perm X) {a b : X}
    (hdiff : ¬ sameCycleRel p a b) :
    numCycles (p * Equiv.swap a b) + 1 = numCycles p := by
  have hab : a ≠ b := fun h => hdiff (h ▸ sameCycleRel_refl p a)
  let q : Equiv.Perm X := p * Equiv.swap a b
  have hsame_q : sameCycleRel q a b := by
    rcases exists_pos_pow_eq_self p b with ⟨k, hk, hkb⟩
    have hex : ∃ m : ℕ, 0 < m ∧ (p ^ m) b = b := ⟨k, hk, hkb⟩
    let m := Nat.find hex
    have hm_pos : 0 < m := (Nat.find_spec hex).1
    have hm_eq : (p ^ m) b = b := (Nat.find_spec hex).2
    have hm_min : ∀ i, 0 < i → i < m → (p ^ i) b ≠ b :=
      fun i hi1 hi2 h => Nat.find_min hex hi2 ⟨hi1, h⟩
    have hq_a : ∀ i, 1 ≤ i → i ≤ m → (q ^ i) a = (p ^ i) b := by
      intro i hi1 hi2
      induction i with
      | zero => omega
      | succ i ih =>
        cases i with
        | zero => simp [q, Equiv.Perm.mul_apply]
        | succ i =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          have hnea : (p ^ (i + 1)) b ≠ a := fun h => hdiff (sameCycleRel_symm ⟨i + 1, h⟩)
          have hneb : (p ^ (i + 1)) b ≠ b := hm_min (i + 1) (by omega) (by omega)
          have hstep : q ((p ^ (i + 1)) b) = p ((p ^ (i + 1)) b) := by
            simp [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
          rw [hstep, ← Equiv.Perm.mul_apply, ← pow_succ']
    exact ⟨m, (hq_a m hm_pos (le_refl _)).trans hm_eq⟩
  have hback : q * Equiv.swap a b = p := by
    ext x; simp [q, Equiv.Perm.mul_apply]
  have h := numCycles_mul_swap_of_sameCycle q hab hsame_q
  rw [hback] at h
  exact h.symm

/-- Unified splice permutation on `{y : X // y ≠ x}`: if `p y = x` (only possible when `p x ≠ x`),
jump to `p x`. Otherwise keep `p y`. -/
noncomputable def splicePerm {X : Type*} (p : Equiv.Perm X) (x : X) :
    Equiv.Perm {y : X // y ≠ x} where
  toFun y :=
    if h : p y.1 = x then
      ⟨p x, fun hfix => y.2 (p.injective (h.trans hfix.symm))⟩
    else ⟨p y.1, h⟩
  invFun y :=
    if h : p.symm y.1 = x then
      ⟨p.symm x, fun hfix => y.2 (p.symm.injective (h.trans hfix.symm))⟩
    else ⟨p.symm y.1, h⟩
  left_inv y := by
    apply Subtype.ext
    dsimp only
    split_ifs with h1 h2 h3
    · exact (congrArg p.symm h1).symm.trans (p.symm_apply_apply y.1)
    · exact (h2 (p.symm_apply_apply x)).elim
    · rw [p.symm_apply_apply] at h3; exact (y.2 h3).elim
    · exact p.symm_apply_apply y.1
  right_inv y := by
    apply Subtype.ext
    dsimp only
    split_ifs with h1 h2 h3
    · exact (congrArg p h1).symm.trans (p.apply_symm_apply y.1)
    · exact (h2 (p.apply_symm_apply x)).elim
    · rw [p.apply_symm_apply] at h3; exact (y.2 h3).elim
    · exact p.apply_symm_apply y.1

lemma splicePerm_apply_of_fix {X : Type*} (p : Equiv.Perm X) (x : X) (hfix : p x = x)
    (y : {y : X // y ≠ x}) : (splicePerm p x y).1 = p y.1 := by
  have hne : p y.1 ≠ x := fun h => y.2 (p.injective (h.trans hfix.symm))
  simp [splicePerm, hne]

lemma splicePerm_apply_val {X : Type*} (p : Equiv.Perm X) (x : X) (y : {y : X // y ≠ x}) :
    (splicePerm p x y).1 = if p y.1 = x then p x else p y.1 := by
  simp only [splicePerm, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Removing a fixed point `x` (`p x = x`) via `splicePerm` decreases `numCycles` by `1`. -/
lemma numCycles_splicePerm_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (p : Equiv.Perm X) (x : X) (hfix : p x = x) :
    numCycles (splicePerm p x) + 1 = numCycles p := by
  let p' := splicePerm p x
  have hpow : ∀ (n : ℕ) (y : {y : X // y ≠ x}), ((p' ^ n) y).1 = (p ^ n) y.1 := by
    intro n y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          splicePerm_apply_of_fix p x hfix, ih]
  have hsame : ∀ y z : {y : X // y ≠ x}, sameCycleRel p' y z ↔ sameCycleRel p y.1 z.1 := by
    intro y z
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, (hpow n y).symm⟩
    · rintro ⟨n, h⟩; exact ⟨n, Subtype.ext ((hpow n y).trans h)⟩
  have hfix_orbit : orbitFinset p x = {x} := by
    ext y
    simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    · intro h; rw [h]; exact sameCycleRel_refl p x
  let O' := Finset.univ.image (orbitFinset p')
  let O := Finset.univ.image (orbitFinset p)
  have hx_mem : orbitFinset p x ∈ O := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hbij : O'.card = (O.erase (orbitFinset p x)).card := by
    refine Finset.card_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨y, _, rfl⟩
      have heq : (orbitFinset p' y).image Subtype.val = orbitFinset p y.1 := by
        ext z
        simp only [Finset.mem_image, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact (hsame y w).mp hw
        · intro hz
          have hzx : z ≠ x := by
            intro hEq
            have : y.1 ∈ orbitFinset p x :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCycleRel_symm (hEq ▸ hz)⟩
            rw [hfix_orbit, Finset.mem_singleton] at this
            exact y.2 this
          exact ⟨⟨z, hzx⟩, (hsame y ⟨z, hzx⟩).mpr hz, rfl⟩
      rw [heq]
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨y.1, Finset.mem_univ _, rfl⟩⟩
      intro hEq
      have hyx : y.1 ∈ orbitFinset p x := by
        rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCycleRel_refl p y.1⟩
      rw [hfix_orbit, Finset.mem_singleton] at hyx
      exact y.2 hyx
    · intro S₁ _ S₂ _ h
      ext y
      have hy := congrArg (fun T => y.1 ∈ T) h
      simp only [Finset.mem_image, eq_iff_iff] at hy
      constructor
      · intro h1; rcases hy.mp ⟨y, h1, rfl⟩ with ⟨z, hz, hez⟩; exact Subtype.ext hez ▸ hz
      · intro h2; rcases hy.mpr ⟨y, h2, rfl⟩ with ⟨z, hz, hez⟩; exact Subtype.ext hez ▸ hz
    · intro T hT
      rcases Finset.mem_erase.mp hT with ⟨hne, hTO⟩
      rcases Finset.mem_image.mp hTO with ⟨y, _, rfl⟩
      have hyx : y ≠ x := fun h => hne (by rw [h])
      refine ⟨orbitFinset p' ⟨y, hyx⟩, Finset.mem_image.mpr ⟨⟨y, hyx⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      ext z
      simp only [Finset.mem_image, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact (hsame ⟨y, hyx⟩ w).mp hw
      · intro hz
        have hzx : z ≠ x := by
          intro hEq
          have : y ∈ orbitFinset p x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCycleRel_symm (hEq ▸ hz)⟩
          rw [hfix_orbit, Finset.mem_singleton] at this
          exact hyx this
        exact ⟨⟨z, hzx⟩, (hsame ⟨y, hyx⟩ ⟨z, hzx⟩).mpr hz, rfl⟩
  have h1 : numCycles p' = O'.card := rfl
  have h2 : numCycles p = O.card := rfl
  have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨orbitFinset p x, hx_mem⟩
  rw [h1, h2, hbij, Finset.card_erase_of_mem hx_mem]
  omega

/-- Splicing out a non-fixed point `x` (`p x ≠ x`) preserves `numCycles`. -/
lemma numCycles_splicePerm_nonfixed {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) (x : X)
    (hne : p x ≠ x) : numCycles (splicePerm p x) = numCycles p := by
  let a := p.symm x
  have hax : a ≠ x := fun h => hne (by simpa [a] using congrArg p h.symm)
  have hsame : sameCycleRel p a x := ⟨1, by simp [a]⟩
  let q : Equiv.Perm X := p * Equiv.swap a x
  have hq_fix : q x = x := by simp [q, a, Equiv.Perm.mul_apply]
  have hq_card : numCycles q = numCycles p + 1 := numCycles_mul_swap_of_sameCycle p hax hsame
  have hfix_lem := numCycles_splicePerm_fixed q x hq_fix
  have hp'_eq : splicePerm p x = splicePerm q x := by
    apply Equiv.ext; intro y; apply Subtype.ext
    rw [splicePerm_apply_val, splicePerm_apply_of_fix q x hq_fix]
    by_cases h1 : p y.1 = x
    · have hya : y.1 = a := (p.symm_apply_apply y.1).symm.trans (congrArg p.symm h1)
      rw [if_pos h1]; simp [q, hya, Equiv.Perm.mul_apply]
    · have hya : y.1 ≠ a := fun h => h1 (by rw [h]; exact p.apply_symm_apply x)
      rw [if_neg h1]; simp [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hya y.2]
  rw [hp'_eq]
  omega

/-- Combined splice identity: `numCycles (splicePerm p x) + (if p x = x then 1 else 0) = numCycles p`. -/
lemma numCycles_splicePerm {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) (x : X) :
    numCycles (splicePerm p x) + (if p x = x then 1 else 0) = numCycles p := by
  by_cases h : p x = x
  · simp only [h, ↓reduceIte]; exact numCycles_splicePerm_fixed p x h
  · simp only [h, ↓reduceIte, add_zero]; exact numCycles_splicePerm_nonfixed p x h

/-- First-return permutation of `p : Equiv.Perm X` onto a subset `S : Finset X` that hits every
cycle of `p`: `firstReturn p S ⟨x, hx⟩ = (p ^ m) x` for minimal `m ≥ 1` with `(p ^ m) x ∈ S`. -/
lemma firstReturn_exists {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X) (x : S) :
    ∃ m : ℕ, 0 < m ∧ (p ^ m) x.1 ∈ S := by
  rcases exists_pos_pow_eq_self p x.1 with ⟨k, hk, hkx⟩
  exact ⟨k, hk, by rw [hkx]; exact x.2⟩

noncomputable def firstReturnTime {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X)
    (x : S) : ℕ :=
  Nat.find (firstReturn_exists p S x)

lemma firstReturnTime_pos {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X) (x : S) :
    0 < firstReturnTime p S x :=
  (Nat.find_spec (firstReturn_exists p S x)).1

lemma firstReturnTime_mem {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X) (x : S) :
    (p ^ firstReturnTime p S x) x.1 ∈ S :=
  (Nat.find_spec (firstReturn_exists p S x)).2

lemma firstReturnTime_min {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X) (x : S)
    {i : ℕ} (hi1 : 0 < i) (hi2 : i < firstReturnTime p S x) : (p ^ i) x.1 ∉ S :=
  fun h => Nat.find_min (firstReturn_exists p S x) hi2 ⟨hi1, h⟩

lemma firstReturnTime_le {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X) (x : S)
    {m : ℕ} (hm : 0 < m) (hmem : (p ^ m) x.1 ∈ S) : firstReturnTime p S x ≤ m :=
  Nat.find_min' (firstReturn_exists p S x) ⟨hm, hmem⟩

noncomputable def firstReturn {X : Type*} [Fintype X] (p : Equiv.Perm X) (S : Finset X) :
    Equiv.Perm S where
  toFun x := ⟨(p ^ firstReturnTime p S x) x.1, (Nat.find_spec (firstReturn_exists p S x)).2⟩
  invFun x :=
    ⟨(p.symm ^ firstReturnTime p.symm S x) x.1, (Nat.find_spec (firstReturn_exists p.symm S x)).2⟩
  left_inv x := by
    apply Subtype.ext
    set m := firstReturnTime p S x
    have hm_pos : 0 < m := (Nat.find_spec (firstReturn_exists p S x)).1
    have hm_in : (p ^ m) x.1 ∈ S := (Nat.find_spec (firstReturn_exists p S x)).2
    have hm_min : ∀ i, 0 < i → i < m → (p ^ i) x.1 ∉ S :=
      fun i hi1 hi2 h => Nat.find_min (firstReturn_exists p S x) hi2 ⟨hi1, h⟩
    let y : S := ⟨(p ^ m) x.1, hm_in⟩
    have hinv_sub : ∀ i, i ≤ m → (p.symm ^ i) y.1 = (p ^ (m - i)) x.1 := by
      intro i hi
      induction i with
      | zero => simp [y]
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hstep : m - i = (m - (i + 1)) + 1 := by omega
        rw [hstep, pow_succ', Equiv.Perm.mul_apply, p.symm_apply_apply]
    have htime_eq : firstReturnTime p.symm S y = m := by
      have hle : firstReturnTime p.symm S y ≤ m :=
        Nat.find_min' (firstReturn_exists p.symm S y) ⟨hm_pos, by rw [hinv_sub m (le_refl _)]; simp [x.2]⟩
      by_contra hne
      have hlt : firstReturnTime p.symm S y < m := lt_of_le_of_ne hle hne
      have hpos' : 0 < firstReturnTime p.symm S y := (Nat.find_spec (firstReturn_exists p.symm S y)).1
      have hin' : (p.symm ^ firstReturnTime p.symm S y) y.1 ∈ S :=
        (Nat.find_spec (firstReturn_exists p.symm S y)).2
      rw [hinv_sub _ (le_of_lt hlt)] at hin'
      exact hm_min (m - firstReturnTime p.symm S y) (by omega) (by omega) hin'
    change (p.symm ^ firstReturnTime p.symm S y) y.1 = x.1
    rw [htime_eq, hinv_sub m (le_refl _)]
    simp
  right_inv x := by
    apply Subtype.ext
    set m := firstReturnTime p.symm S x
    have hm_pos : 0 < m := (Nat.find_spec (firstReturn_exists p.symm S x)).1
    have hm_in : (p.symm ^ m) x.1 ∈ S := (Nat.find_spec (firstReturn_exists p.symm S x)).2
    have hm_min : ∀ i, 0 < i → i < m → (p.symm ^ i) x.1 ∉ S :=
      fun i hi1 hi2 h => Nat.find_min (firstReturn_exists p.symm S x) hi2 ⟨hi1, h⟩
    let y : S := ⟨(p.symm ^ m) x.1, hm_in⟩
    have hfwd_sub : ∀ i, i ≤ m → (p ^ i) y.1 = (p.symm ^ (m - i)) x.1 := by
      intro i hi
      induction i with
      | zero => simp [y]
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hstep : m - i = (m - (i + 1)) + 1 := by omega
        rw [hstep, pow_succ', Equiv.Perm.mul_apply, p.apply_symm_apply]
    have htime_eq : firstReturnTime p S y = m := by
      have hle : firstReturnTime p S y ≤ m :=
        Nat.find_min' (firstReturn_exists p S y) ⟨hm_pos, by rw [hfwd_sub m (le_refl _)]; simp [x.2]⟩
      by_contra hne
      have hlt : firstReturnTime p S y < m := lt_of_le_of_ne hle hne
      have hpos' : 0 < firstReturnTime p S y := (Nat.find_spec (firstReturn_exists p S y)).1
      have hin' : (p ^ firstReturnTime p S y) y.1 ∈ S :=
        (Nat.find_spec (firstReturn_exists p S y)).2
      rw [hfwd_sub _ (le_of_lt hlt)] at hin'
      exact hm_min (m - firstReturnTime p S y) (by omega) (by omega) hin'
    change (p ^ firstReturnTime p S y) y.1 = x.1
    rw [htime_eq, hfwd_sub m (le_refl _)]
    simp

/-- If `S : Finset X` meets every cycle of `p : Equiv.Perm X`, then
`numCycles (firstReturn p S) = numCycles p`. -/
lemma numCycles_firstReturn {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) (S : Finset X)
    (hhits : ∀ x : X, ∃ n : ℕ, (p ^ n) x ∈ S) :
    numCycles (firstReturn p S) = numCycles p := by
  -- Orbits of `firstReturn p S` biject with orbits of `p` via `T ↦ orbit(p, x)`!
  have hsame_iff : ∀ x y : S, sameCycleRel (firstReturn p S) x y ↔ sameCycleRel p x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact sameCycleRel_refl p x.1
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact sameCycleRel_trans ih ⟨firstReturnTime p S _, rfl⟩
    · rintro ⟨n, hn⟩
      -- Induct on `n` using strong induction!
      have hstrong : ∀ m : ℕ, ∀ a b : S, (p ^ m) a.1 = b.1 → sameCycleRel (firstReturn p S) a b := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro a b hab
          cases m with
          | zero => exact Subtype.ext hab ▸ sameCycleRel_refl _ a
          | succ m =>
            have hab' : (p ^ (m + 1)) a.1 = b.1 := hab
            let t := firstReturnTime p S a
            have ht_pos : 0 < t := firstReturnTime_pos p S a
            have ht_le : t ≤ m + 1 := firstReturnTime_le p S a (Nat.succ_pos m) (by rw [hab']; exact b.2)
            let a' : S := firstReturn p S a
            have hrem : (p ^ (m + 1 - t)) a'.1 = b.1 := by
              change (p ^ (m + 1 - t)) ((p ^ t) a.1) = b.1
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel ht_le, hab']
            have hnext := ih (m + 1 - t) (by omega) a' b hrem
            exact sameCycleRel_trans ⟨1, by simp [a']⟩ hnext
      exact hstrong n x y hn
  unfold numCycles
  refine Finset.card_bij (fun O _ =>
      if h : O.Nonempty then orbitFinset p (Classical.choose h).1 else ∅) ?_ ?_ ?_
  · intro O hO
    rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
    have hne : (orbitFinset (firstReturn p S) x).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, sameCycleRel_refl _ x⟩⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro O₁ hO₁ O₂ hO₂ hEq
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, _, rfl⟩
    have hne₁ : (orbitFinset (firstReturn p S) x₁).Nonempty :=
      ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCycleRel_refl _ _⟩⟩
    have hne₂ : (orbitFinset (firstReturn p S) x₂).Nonempty :=
      ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCycleRel_refl _ _⟩⟩
    simp only [hne₁, hne₂, ↓reduceDIte] at hEq
    have hc1 : sameCycleRel (firstReturn p S) x₁ (Classical.choose hne₁) :=
      (Finset.mem_filter.mp (Classical.choose_spec hne₁)).2
    have hc2 : sameCycleRel (firstReturn p S) x₂ (Classical.choose hne₂) :=
      (Finset.mem_filter.mp (Classical.choose_spec hne₂)).2
    have hp12 : sameCycleRel p (Classical.choose hne₁).1 (Classical.choose hne₂).1 :=
      (orbitFinset_eq_iff p _ _).mp hEq
    have h12 : sameCycleRel (firstReturn p S) x₁ x₂ :=
      sameCycleRel_trans hc1 (sameCycleRel_trans ((hsame_iff _ _).mpr hp12) (sameCycleRel_symm hc2))
    exact (orbitFinset_eq_iff _ _ _).mpr h12
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, _, rfl⟩
    rcases hhits x with ⟨n, hn⟩
    let y : S := ⟨(p ^ n) x, hn⟩
    refine ⟨orbitFinset (firstReturn p S) y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, ?_⟩
    have hne : (orbitFinset (firstReturn p S) y).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCycleRel_refl _ _⟩⟩
    simp only [hne, ↓reduceDIte]
    have hcy : sameCycleRel (firstReturn p S) y (Classical.choose hne) :=
      (Finset.mem_filter.mp (Classical.choose_spec hne)).2
    have hpy : sameCycleRel p y.1 (Classical.choose hne).1 := (hsame_iff _ _).mp hcy
    have hpx : sameCycleRel p x (Classical.choose hne).1 := sameCycleRel_trans ⟨n, rfl⟩ hpy
    exact ((orbitFinset_eq_iff p _ _).mpr hpx).symm

/-! ### 2. Subgraph Dual Rotation System `(D(E), σ_E, α_E)` and Euler Excess -/

/-- The set of darts (spokes) belonging to a dual edge subset `E ⊆ E(Γ_sph)`. -/
def dualDarts (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) :
    Finset (T.F × Fin 3) :=
  Finset.univ.filter (fun d => T.dualEdgeOfSpoke d ∈ E)

/-- Cyclic vertex rotation `σ_E` restricted to the darts of `E`. -/
def sigmaE (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) :
    Equiv.Perm (dualDarts T E) where
  toFun d :=
    if h1 : T.dualEdgeOfSpoke (d.1.1, d.1.2 + 1) ∈ E then
      ⟨(d.1.1, d.1.2 + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    else if h2 : T.dualEdgeOfSpoke (d.1.1, d.1.2 + 2) ∈ E then
      ⟨(d.1.1, d.1.2 + 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    else d
  invFun d :=
    if h2 : T.dualEdgeOfSpoke (d.1.1, d.1.2 + 2) ∈ E then
      ⟨(d.1.1, d.1.2 + 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    else if h1 : T.dualEdgeOfSpoke (d.1.1, d.1.2 + 1) ∈ E then
      ⟨(d.1.1, d.1.2 + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    else d
  left_inv := by
    rintro ⟨⟨t, j⟩, hd⟩
    have h0 : T.dualEdgeOfSpoke (t, j) ∈ E := (Finset.mem_filter.mp hd).2
    apply Subtype.ext
    by_cases h1 : T.dualEdgeOfSpoke (t, j + 1) ∈ E <;>
      by_cases h2 : T.dualEdgeOfSpoke (t, j + 2) ∈ E <;>
      simp [h0, h1, h2, show j + 1 + 2 = j by fin_cases j <;> decide,
            show j + 1 + 1 = j + 2 by fin_cases j <;> decide,
            show j + 2 + 2 = j + 1 by fin_cases j <;> decide,
            show j + 2 + 1 = j by fin_cases j <;> decide]
  right_inv := by
    rintro ⟨⟨t, j⟩, hd⟩
    have h0 : T.dualEdgeOfSpoke (t, j) ∈ E := (Finset.mem_filter.mp hd).2
    apply Subtype.ext
    by_cases h1 : T.dualEdgeOfSpoke (t, j + 1) ∈ E <;>
      by_cases h2 : T.dualEdgeOfSpoke (t, j + 2) ∈ E <;>
      simp [h0, h1, h2, show j + 1 + 2 = j by fin_cases j <;> decide,
            show j + 1 + 1 = j + 2 by fin_cases j <;> decide,
            show j + 2 + 2 = j + 1 by fin_cases j <;> decide,
            show j + 2 + 1 = j by fin_cases j <;> decide]

/-- Edge-reversal involution `α_E = oppSpoke` restricted to `dualDarts T E`. -/
def alphaE (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) :
    Equiv.Perm (dualDarts T E) where
  toFun d := ⟨T.oppSpoke d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hd : T.dualEdgeOfSpoke d.1 ∈ E := (Finset.mem_filter.mp d.2).2
    have heq : T.dualEdgeOfSpoke (T.oppSpoke d.1) = T.dualEdgeOfSpoke d.1 := by
      unfold FiniteSphericalTriangulation.dualEdgeOfSpoke
      rw [T.oppSpoke_invol, Sym2.eq_swap]
    rw [heq]; exact hd⟩⟩
  invFun d := ⟨T.oppSpoke d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hd : T.dualEdgeOfSpoke d.1 ∈ E := (Finset.mem_filter.mp d.2).2
    have heq : T.dualEdgeOfSpoke (T.oppSpoke d.1) = T.dualEdgeOfSpoke d.1 := by
      unfold FiniteSphericalTriangulation.dualEdgeOfSpoke
      rw [T.oppSpoke_invol, Sym2.eq_swap]
    rw [heq]; exact hd⟩⟩
  left_inv d := Subtype.ext (T.oppSpoke_invol d.1)
  right_inv d := Subtype.ext (T.oppSpoke_invol d.1)

/-- Face permutation `φ_E = σ_E ∘ α_E` of the dual rotation system on `E`. -/
def phiE (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) :
    Equiv.Perm (dualDarts T E) :=
  sigmaE T E * alphaE T E

/-- Number of isolated dual vertices (degree 0 in `E`). -/
def numIsol (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) : ℕ :=
  (Finset.univ.filter (fun t : T.F => ∀ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ E)).card

/-- Number of connected components of the dual subgraph `(T.F, E)` (including isolated vertices). -/
noncomputable def numComps (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) : ℕ :=
  (Finset.univ.image (fun t : T.F =>
    Finset.univ.filter (fun u : T.F =>
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 T.F))).Reachable t u))).card

/-- Euler excess `χ(E) = |F| - |E| + (numCycles φ_E + numIsol E) - 2 * numComps E`. -/
noncomputable def eulerExcess (T : FiniteSphericalTriangulation) (E : Finset (Sym2 T.F)) : ℤ :=
  (Fintype.card T.F : ℤ) - (E.card : ℤ) +
    ((numCycles (phiE T E) + numIsol T E : ℕ) : ℤ) - 2 * (numComps T E : ℤ)

private lemma dualEdgeOfSpoke_eq_iff_rot (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3) :
    T.dualEdgeOfSpoke d₁ = T.dualEdgeOfSpoke d₂ ↔ d₁ = d₂ ∨ d₁ = T.oppSpoke d₂ := by
  rcases d₁ with ⟨t₁, j₁⟩; rcases d₂ with ⟨t₂, j₂⟩
  unfold FiniteSphericalTriangulation.dualEdgeOfSpoke
  simp only [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; subst h1; exact Prod.ext rfl (T.spoke_injective t₁ h2)
    · right
      have ht : t₁ = (T.oppSpoke (t₂, j₂)).1 := h1
      have hinv : (T.oppSpoke (t₁, j₁)).1 = (T.oppSpoke (T.oppSpoke (t₂, j₂))).1 := by
        rw [T.oppSpoke_invol]; exact h2
      rw [ht] at hinv
      exact Prod.ext ht (T.spoke_injective _ hinv)
  · rintro (h | h)
    · left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · right
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      rw [h1, h2]
      have hpair : ((T.oppSpoke (t₂, j₂)).1, (T.oppSpoke (t₂, j₂)).2) = T.oppSpoke (t₂, j₂) :=
        Prod.ext rfl rfl
      rw [hpair, T.oppSpoke_invol]
      exact ⟨rfl, rfl⟩

/-- Deleting an edge `e ∈ E` shifts `numFaces = numCycles φ + numIsol` by the exact same amount
as multiplying `φ_E` by `Equiv.swap d₀ d₁`. -/
lemma numFaces_erase (T : FiniteSphericalTriangulation) {E : Finset (Sym2 T.F)}
    {d₀ : T.F × Fin 3} (hd₀ : T.dualEdgeOfSpoke d₀ ∈ E) :
    let e := T.dualEdgeOfSpoke d₀
    let d₀' : dualDarts T E := ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
    let d₁' : dualDarts T E := alphaE T E d₀'
    numCycles (phiE T (E.erase e)) + numIsol T (E.erase e) =
      numCycles (phiE T E * Equiv.swap d₀' d₁') + numIsol T E := by
  intro e d₀' d₁'
  let E' := E.erase e
  let ψ : Equiv.Perm (dualDarts T E) := phiE T E * Equiv.swap d₀' d₁'
  have hne01 : d₀' ≠ d₁' := fun h =>
    T.oppSpoke_ne_face d₀ (congrArg Prod.fst (congrArg Subtype.val h)).symm
  have hψ_d0 : ψ d₀' = sigmaE T E d₀' := by
    simp [ψ, phiE, d₁', Equiv.Perm.mul_apply, alphaE, Subtype.ext_iff, T.oppSpoke_invol]
  have hψ_d1 : ψ d₁' = sigmaE T E d₁' := by
    simp [ψ, phiE, d₁', Equiv.Perm.mul_apply, alphaE, Subtype.ext_iff, T.oppSpoke_invol]
  have hψ_other : ∀ x : dualDarts T E, x ≠ d₀' → x ≠ d₁' → ψ x = phiE T E x := by
    intro x h0 h1
    simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hsigma_fix : ∀ (d : T.F × Fin 3) (hd : T.dualEdgeOfSpoke d ∈ E),
      sigmaE T E ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩ =
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩ ↔
      ∀ j : Fin 3, j ≠ d.2 → T.dualEdgeOfSpoke (d.1, j) ∉ E := by
    intro ⟨f, j₀⟩ hd
    simp only [sigmaE, Equiv.coe_fn_mk]
    constructor
    · intro h j hj
      have h1 : T.dualEdgeOfSpoke (f, j₀ + 1) ∉ E := by
        intro hmem; simp only [hmem, ↓reduceDIte] at h
        have h2 : j₀ + 1 = j₀ := congrArg Prod.snd (congrArg Subtype.val h)
        exact (by fin_cases j₀ <;> decide : j₀ + 1 ≠ j₀) h2
      have h2 : T.dualEdgeOfSpoke (f, j₀ + 2) ∉ E := by
        intro hmem; simp only [h1, hmem, ↓reduceDIte] at h
        have h3 : j₀ + 2 = j₀ := congrArg Prod.snd (congrArg Subtype.val h)
        exact (by fin_cases j₀ <;> decide : j₀ + 2 ≠ j₀) h3
      have hor : j = j₀ + 1 ∨ j = j₀ + 2 := by fin_cases j <;> fin_cases j₀ <;> simp at hj ⊢
      rcases hor with rfl | rfl <;> assumption
    · intro hall
      have h1 : T.dualEdgeOfSpoke (f, j₀ + 1) ∉ E := hall _ (by fin_cases j₀ <;> decide)
      have h2 : T.dualEdgeOfSpoke (f, j₀ + 2) ∉ E := hall _ (by fin_cases j₀ <;> decide)
      simp [h1, h2]
  have hd₁_mem : T.dualEdgeOfSpoke (T.oppSpoke d₀) ∈ E := by
    rw [(dualEdgeOfSpoke_eq_iff_rot T (T.oppSpoke d₀) d₀).mpr (Or.inr rfl)]; exact hd₀
  have hfix0 : ψ d₀' = d₀' ↔ ∀ j : Fin 3, j ≠ d₀.2 → T.dualEdgeOfSpoke (d₀.1, j) ∉ E := by
    rw [hψ_d0]; exact hsigma_fix d₀ hd₀
  have hfix1 : ψ d₁' = d₁' ↔
      ∀ j : Fin 3, j ≠ (T.oppSpoke d₀).2 → T.dualEdgeOfSpoke ((T.oppSpoke d₀).1, j) ∉ E := by
    rw [hψ_d1]; exact hsigma_fix (T.oppSpoke d₀) hd₁_mem
  have hisol_iff : ∀ f : T.F,
      (∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ E') ↔
        (∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ E) ∨
        (f = d₀.1 ∧ ψ d₀' = d₀') ∨
        (f = (T.oppSpoke d₀).1 ∧ ψ d₁' = d₁') := by
    intro f
    constructor
    · intro h
      by_cases hE_f : ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ E
      · exact Or.inl hE_f
      · push Not at hE_f
        rcases hE_f with ⟨j₀, hj₀⟩
        have heq : T.dualEdgeOfSpoke (f, j₀) = e := by
          have := h j₀; simp only [E', Finset.mem_erase, not_and] at this
          by_contra hne; exact this hne hj₀
        rcases (dualEdgeOfSpoke_eq_iff_rot T (f, j₀) d₀).mp heq with hEq | hEq
        · right; left
          have hf : f = d₀.1 := congrArg Prod.fst hEq
          refine ⟨hf, hfix0.mpr fun j hj hmem => ?_⟩
          have hne_e : T.dualEdgeOfSpoke (d₀.1, j) ≠ e := by
            intro h'
            rcases (dualEdgeOfSpoke_eq_iff_rot T (d₀.1, j) d₀).mp h' with ha | hb
            · exact hj (congrArg Prod.snd ha)
            · exact T.oppSpoke_ne_face d₀ (congrArg Prod.fst hb).symm
          have hfj : T.dualEdgeOfSpoke (f, j) ∈ E' := by
            rw [hf]; exact Finset.mem_erase.mpr ⟨hne_e, hmem⟩
          exact h j hfj
        · right; right
          have hf : f = (T.oppSpoke d₀).1 := congrArg Prod.fst hEq
          refine ⟨hf, hfix1.mpr fun j hj hmem => ?_⟩
          have hne_e : T.dualEdgeOfSpoke ((T.oppSpoke d₀).1, j) ≠ e := by
            intro h'
            rcases (dualEdgeOfSpoke_eq_iff_rot T ((T.oppSpoke d₀).1, j) d₀).mp h' with ha | hb
            · exact T.oppSpoke_ne_face d₀ (Prod.mk.inj ha).1
            · exact hj (Prod.mk.inj hb).2
          have hfj : T.dualEdgeOfSpoke (f, j) ∈ E' := by
            rw [hf]; exact Finset.mem_erase.mpr ⟨hne_e, hmem⟩
          exact h j hfj
    · rintro (h | ⟨rfl, hf0⟩ | ⟨rfl, hf1⟩) j hmem
      · exact h j (Finset.mem_of_mem_erase hmem)
      · rcases Finset.mem_erase.mp hmem with ⟨hne_e, hE_mem⟩
        by_cases hj : j = d₀.2
        · exact hne_e (congrArg T.dualEdgeOfSpoke (Prod.ext rfl hj))
        · exact hfix0.mp hf0 j hj hE_mem
      · rcases Finset.mem_erase.mp hmem with ⟨hne_e, hE_mem⟩
        by_cases hj : j = (T.oppSpoke d₀).2
        · exact hne_e (by
            have : ((T.oppSpoke d₀).1, j) = T.oppSpoke d₀ := Prod.ext rfl hj
            rw [this]; exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inr rfl))
        · exact hfix1.mp hf1 j hj hE_mem
  have hisol_eq : numIsol T E' = numIsol T E +
      (if ψ d₀' = d₀' then 1 else 0) + (if ψ d₁' = d₁' then 1 else 0) := by
    let S := Finset.univ.filter (fun f : T.F => ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ E)
    let S' := Finset.univ.filter (fun f : T.F => ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ E')
    have h0_notin : d₀.1 ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
      exact ⟨d₀.2, hd₀⟩
    have h1_notin : (T.oppSpoke d₀).1 ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
      refine ⟨(T.oppSpoke d₀).2, ?_⟩
      have : ((T.oppSpoke d₀).1, (T.oppSpoke d₀).2) = T.oppSpoke d₀ := Prod.ext rfl rfl
      rw [this]; exact hd₁_mem
    have hne_f : d₀.1 ≠ (T.oppSpoke d₀).1 := (T.oppSpoke_ne_face d₀).symm
    have hS'_eq : S' =
        (if ψ d₀' = d₀' then {d₀.1} else ∅) ∪
        ((if ψ d₁' = d₁' then {(T.oppSpoke d₀).1} else ∅) ∪ S) := by
      ext f
      simp only [S', S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hisol_iff f]
      by_cases h0 : ψ d₀' = d₀' <;> by_cases h1 : ψ d₁' = d₁' <;> simp [h0, h1] <;> tauto
    change S'.card = S.card + _ + _
    rw [hS'_eq]
    by_cases h0 : ψ d₀' = d₀' <;> by_cases h1 : ψ d₁' = d₁'
    · simp only [h0, h1, ↓reduceIte, Finset.singleton_union]
      rw [Finset.card_insert_of_notMem (by simp [hne_f, h0_notin]),
          Finset.card_insert_of_notMem h1_notin]
    · simp only [h0, h1, ↓reduceIte, Finset.empty_union, Finset.singleton_union, add_zero]
      rw [Finset.card_insert_of_notMem h0_notin]
    · simp only [h0, h1, ↓reduceIte, Finset.empty_union, Finset.singleton_union, add_zero]
      rw [Finset.card_insert_of_notMem h1_notin]
    · simp [h0, h1]
  -- Splice `d₀'` and then `d₁'` out of `ψ` using `splicePerm`!
  let ψ₁ := splicePerm ψ d₀'
  have hcard1 : numCycles ψ₁ + (if ψ d₀' = d₀' then 1 else 0) = numCycles ψ :=
    numCycles_splicePerm ψ d₀'
  let d₁'' : {x : dualDarts T E // x ≠ d₀'} := ⟨d₁', hne01.symm⟩
  have hψ_d1_ne_d0 : ψ d₁' ≠ d₀' := by
    rw [hψ_d1]
    intro h
    have hf : ((sigmaE T E d₁').1).1 = d₁'.1.1 := by
      simp only [sigmaE, Equiv.coe_fn_mk]; split_ifs <;> rfl
    have hf0 := congrArg Prod.fst (congrArg Subtype.val h)
    rw [hf] at hf0
    exact T.oppSpoke_ne_face d₀ hf0
  have hψ₁_d1 : (ψ₁ d₁'').1 = ψ d₁' := by
    rw [splicePerm_apply_val]; simp [d₁'', hψ_d1_ne_d0]
  have hfix1_iff : ψ₁ d₁'' = d₁'' ↔ ψ d₁' = d₁' := by
    rw [Subtype.ext_iff, hψ₁_d1]
  let ψ₂ := splicePerm ψ₁ d₁''
  have hcard2 : numCycles ψ₂ + (if ψ d₁' = d₁' then 1 else 0) = numCycles ψ₁ := by
    have h := numCycles_splicePerm ψ₁ d₁''
    have hite : (if ψ₁ d₁'' = d₁'' then 1 else 0) = (if ψ d₁' = d₁' then 1 else 0) :=
      if_congr hfix1_iff rfl rfl
    rw [← hite]; exact h
  let equiv : {y : {x : dualDarts T E // x ≠ d₀'} // y ≠ d₁''} ≃ dualDarts T E' :=
    { toFun := fun y => ⟨y.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨fun heq => by
          rcases (dualEdgeOfSpoke_eq_iff_rot T y.1.1.1 d₀).mp heq with h0 | h1
          · exact y.1.2 (Subtype.ext h0)
          · exact y.2 (Subtype.ext (Subtype.ext h1)),
          (Finset.mem_filter.mp y.1.1.2).2⟩⟩⟩
      invFun := fun z =>
        let hzE := Finset.mem_erase.mp (Finset.mem_filter.mp z.2).2
        ⟨⟨⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzE.2⟩⟩,
          fun h0 => hzE.1 ((dualEdgeOfSpoke_eq_iff_rot T z.1 d₀).mpr (Or.inl (congrArg Subtype.val h0)))⟩,
          fun h1 => hzE.1 ((dualEdgeOfSpoke_eq_iff_rot T z.1 d₀).mpr (Or.inr (congrArg Subtype.val (congrArg Subtype.val h1))))⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun z => Subtype.ext rfl }
  have hconj : equiv.permCongr ψ₂ = phiE T E' := by
    apply Equiv.ext; intro z; apply Subtype.ext
    let y := equiv.symm z
    have hy_val : y.1.1.1 = z.1 := rfl
    have hψy : ψ y.1.1 = phiE T E y.1.1 := hψ_other y.1.1 y.1.2 (fun h => y.2 (Subtype.ext h))
    have hψ2_val : (equiv (ψ₂ y)).1 =
        if phiE T E y.1.1 = d₀' then (sigmaE T E d₀').1
        else if phiE T E y.1.1 = d₁' then (sigmaE T E d₁').1
        else (phiE T E y.1.1).1 := by
      change ((ψ₂ y).1.1).1 = _
      have h1 := splicePerm_apply_val ψ₁ d₁'' y
      change (ψ₂ y).1 = _ at h1
      have h2 := splicePerm_apply_val ψ d₀' y.1
      change (ψ₁ y.1).1 = _ at h2
      rw [h1]
      by_cases hA : phiE T E y.1.1 = d₀'
      · have hψ1_val : (ψ₁ y.1).1 = sigmaE T E d₀' := by rw [h2, hψy, if_pos hA, hψ_d0]
        have hne1 : ψ₁ y.1 ≠ d₁'' := by
          intro h
          have hf0 : (sigmaE T E d₀').1.1 = d₀.1 := by simp only [sigmaE, Equiv.coe_fn_mk]; split_ifs <;> rfl
          have := congrArg Prod.fst (congrArg Subtype.val (hψ1_val.symm.trans (congrArg Subtype.val h)))
          rw [hf0] at this; exact T.oppSpoke_ne_face d₀ this.symm
        rw [if_neg hne1, if_pos hA]
        exact congrArg Subtype.val hψ1_val
      · have hψ1_val : (ψ₁ y.1).1 = phiE T E y.1.1 := by rw [h2, hψy, if_neg hA]
        by_cases hB : phiE T E y.1.1 = d₁'
        · have heq1 : ψ₁ y.1 = d₁'' := Subtype.ext (hψ1_val.trans hB)
          rw [if_pos heq1, if_neg hA, if_pos hB]
          exact congrArg Subtype.val (hψ₁_d1.trans hψ_d1)
        · have hne1 : ψ₁ y.1 ≠ d₁'' := fun h => hB (hψ1_val.symm.trans (congrArg Subtype.val h))
          rw [if_neg hne1, if_neg hA, if_neg hB]
          exact congrArg Subtype.val hψ1_val
    change (equiv (ψ₂ y)).1 = (phiE T E' z).1
    rw [hψ2_val]
    set w := T.oppSpoke z.1
    have hw_in_E' : T.dualEdgeOfSpoke w ∈ E' := by
      have hz := (Finset.mem_filter.mp z.2).2
      have : T.dualEdgeOfSpoke w = T.dualEdgeOfSpoke z.1 :=
        (dualEdgeOfSpoke_eq_iff_rot T (T.oppSpoke z.1) z.1).mpr (Or.inr rfl)
      rwa [this]
    have hw_ne_e : T.dualEdgeOfSpoke w ≠ e := (Finset.mem_erase.mp hw_in_E').1
    have hw_in_E : T.dualEdgeOfSpoke w ∈ E := (Finset.mem_erase.mp hw_in_E').2
    have hphi_eq : (phiE T E y.1.1).1 =
        if T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ E then (w.1, w.2 + 1)
        else if T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E then (w.1, w.2 + 2)
        else w := by
      simp only [phiE, Equiv.Perm.mul_apply, sigmaE, alphaE, Equiv.coe_fn_mk, hy_val]
      split_ifs <;> rfl
    have hphi'_eq : (phiE T E' z).1 =
        if T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ E' then (w.1, w.2 + 1)
        else if T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E' then (w.1, w.2 + 2)
        else w := by
      simp only [phiE, Equiv.Perm.mul_apply, sigmaE, alphaE, Equiv.coe_fn_mk]
      split_ifs <;> rfl
    rw [hphi'_eq]
    by_cases h1E' : T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ E'
    · have h1E : T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ E := Finset.mem_of_mem_erase h1E'
      have h1ne : T.dualEdgeOfSpoke (w.1, w.2 + 1) ≠ e := (Finset.mem_erase.mp h1E').1
      have hneA : phiE T E y.1.1 ≠ d₀' := fun h => h1ne (by
        have := congrArg Subtype.val h; rw [hphi_eq, if_pos h1E] at this
        exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inl this))
      have hneB : phiE T E y.1.1 ≠ d₁' := fun h => h1ne (by
        have := congrArg Subtype.val h; rw [hphi_eq, if_pos h1E] at this
        exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inr this))
      simp [h1E', hneA, hneB, hphi_eq, h1E]
    · by_cases h1E : T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ E
      · have h1eq : T.dualEdgeOfSpoke (w.1, w.2 + 1) = e := by
          by_contra hne; exact h1E' (Finset.mem_erase.mpr ⟨hne, h1E⟩)
        have h2ne_e : T.dualEdgeOfSpoke (w.1, w.2 + 2) ≠ e := by
          intro h2eq
          have hne12 : w.2 + 1 ≠ w.2 + 2 := (by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) w.2
          rcases (dualEdgeOfSpoke_eq_iff_rot T (w.1, w.2 + 1) d₀).mp h1eq with ha | ha <;>
            rcases (dualEdgeOfSpoke_eq_iff_rot T (w.1, w.2 + 2) d₀).mp h2eq with hb | hb
          · exact hne12 ((Prod.mk.inj ha).2.trans (Prod.mk.inj hb).2.symm)
          · exact T.oppSpoke_ne_face d₀ ((Prod.mk.inj hb).1.symm.trans (Prod.mk.inj ha).1)
          · exact T.oppSpoke_ne_face d₀ ((Prod.mk.inj ha).1.symm.trans (Prod.mk.inj hb).1)
          · exact hne12 ((Prod.mk.inj ha).2.trans (Prod.mk.inj hb).2.symm)
        have h2iff : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E' ↔ T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E := by
          simp [E', h2ne_e]
        rcases (dualEdgeOfSpoke_eq_iff_rot T (w.1, w.2 + 1) d₀).mp h1eq with hA | hB
        · have hphiA : phiE T E y.1.1 = d₀' := Subtype.ext (by rw [hphi_eq, if_pos h1E]; exact hA)
          rw [if_pos hphiA, if_neg h1E', if_congr h2iff rfl rfl]
          have hd0_eq : d₀ = (w.1, w.2 + 1) := hA.symm
          have hstep1 : (d₀.1, d₀.2 + 1) = (w.1, w.2 + 2) := by
            rw [hd0_eq]; exact Prod.ext rfl ((by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) w.2)
          have hstep2 : (d₀.1, d₀.2 + 2) = w := by
            rw [hd0_eq]; exact Prod.ext rfl ((by decide : ∀ j : Fin 3, j + 1 + 2 = j) w.2)
          simp only [sigmaE, Equiv.coe_fn_mk, d₀', hstep1, hstep2, hw_in_E]
          split_ifs <;> rfl
        · have hphiB : phiE T E y.1.1 = d₁' := Subtype.ext (by rw [hphi_eq, if_pos h1E]; exact hB)
          have hneA : phiE T E y.1.1 ≠ d₀' := by rw [hphiB]; exact hne01.symm
          rw [if_neg hneA, if_pos hphiB, if_neg h1E', if_congr h2iff rfl rfl]
          have hd1_eq : T.oppSpoke d₀ = (w.1, w.2 + 1) := hB.symm
          have hstep1 : ((T.oppSpoke d₀).1, (T.oppSpoke d₀).2 + 1) = (w.1, w.2 + 2) := by
            rw [hd1_eq]; exact Prod.ext rfl ((by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) w.2)
          have hstep2 : ((T.oppSpoke d₀).1, (T.oppSpoke d₀).2 + 2) = w := by
            rw [hd1_eq]; exact Prod.ext rfl ((by decide : ∀ j : Fin 3, j + 1 + 2 = j) w.2)
          simp only [sigmaE, Equiv.coe_fn_mk, d₁', alphaE, d₀', hstep1, hstep2, hw_in_E]
          split_ifs <;> rfl
      · by_cases h2E' : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E'
        · have h2E : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E := Finset.mem_of_mem_erase h2E'
          have h2ne : T.dualEdgeOfSpoke (w.1, w.2 + 2) ≠ e := (Finset.mem_erase.mp h2E').1
          have hneA : phiE T E y.1.1 ≠ d₀' := fun h => h2ne (by
            have := congrArg Subtype.val h; rw [hphi_eq, if_neg h1E, if_pos h2E] at this
            exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inl this))
          have hneB : phiE T E y.1.1 ≠ d₁' := fun h => h2ne (by
            have := congrArg Subtype.val h; rw [hphi_eq, if_neg h1E, if_pos h2E] at this
            exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inr this))
          simp [h1E', h2E', hneA, hneB, hphi_eq, h1E, h2E]
        · by_cases h2E : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ E
          · have h2eq : T.dualEdgeOfSpoke (w.1, w.2 + 2) = e := by
              by_contra hne; exact h2E' (Finset.mem_erase.mpr ⟨hne, h2E⟩)
            rcases (dualEdgeOfSpoke_eq_iff_rot T (w.1, w.2 + 2) d₀).mp h2eq with hA | hB
            · have hphiA : phiE T E y.1.1 = d₀' := Subtype.ext (by rw [hphi_eq, if_neg h1E, if_pos h2E]; exact hA)
              rw [if_pos hphiA, if_neg h1E', if_neg h2E']
              have hd0_eq : d₀ = (w.1, w.2 + 2) := hA.symm
              have hstep1 : (d₀.1, d₀.2 + 1) = w := by
                rw [hd0_eq]; exact Prod.ext rfl ((by decide : ∀ j : Fin 3, j + 2 + 1 = j) w.2)
              simp only [sigmaE, Equiv.coe_fn_mk, d₀', hstep1, hw_in_E, ↓reduceDIte]
            · have hphiB : phiE T E y.1.1 = d₁' := Subtype.ext (by rw [hphi_eq, if_neg h1E, if_pos h2E]; exact hB)
              have hneA : phiE T E y.1.1 ≠ d₀' := by rw [hphiB]; exact hne01.symm
              rw [if_neg hneA, if_pos hphiB, if_neg h1E', if_neg h2E']
              have hd1_eq : T.oppSpoke d₀ = (w.1, w.2 + 2) := hB.symm
              have hstep1 : ((T.oppSpoke d₀).1, (T.oppSpoke d₀).2 + 1) = w := by
                rw [hd1_eq]; exact Prod.ext rfl ((by decide : ∀ j : Fin 3, j + 2 + 1 = j) w.2)
              simp only [sigmaE, Equiv.coe_fn_mk, d₁', alphaE, d₀', hstep1, hw_in_E, ↓reduceDIte]
          · have hneA : phiE T E y.1.1 ≠ d₀' := fun h => hw_ne_e (by
              have := congrArg Subtype.val h; rw [hphi_eq, if_neg h1E, if_neg h2E] at this
              exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inl this))
            have hneB : phiE T E y.1.1 ≠ d₁' := fun h => hw_ne_e (by
              have := congrArg Subtype.val h; rw [hphi_eq, if_neg h1E, if_neg h2E] at this
              exact (dualEdgeOfSpoke_eq_iff_rot T _ d₀).mpr (Or.inr this))
            simp [h1E', h2E', hneA, hneB, hphi_eq, h1E, h2E]
  have hcyc_eq : numCycles (phiE T E') = numCycles ψ₂ := by
    rw [← hconj]; exact numCycles_congr equiv ψ₂
  change numCycles (phiE T E') + numIsol T E' = numCycles ψ + numIsol T E
  omega

/-- If deleting edge `e = {d₀.1, d₁.1}` disconnects `d₀.1` from `d₁.1`, then `d₀'` and `d₁'`
lie in the SAME cycle of `phiE T E`. -/
lemma sameCycle_of_bridge (T : FiniteSphericalTriangulation) {E : Finset (Sym2 T.F)}
    {d₀ : T.F × Fin 3} (hd₀ : T.dualEdgeOfSpoke d₀ ∈ E)
    (hbridge : ¬ (SimpleGraph.fromEdgeSet ((E.erase (T.dualEdgeOfSpoke d₀)) : Set (Sym2 T.F))).Reachable
      d₀.1 (T.oppSpoke d₀).1) :
    let d₀' : dualDarts T E := ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
    sameCycleRel (phiE T E) d₀' (alphaE T E d₀') := by
  intro d₀'
  let e := T.dualEdgeOfSpoke d₀
  let E' := E.erase e
  let G' := SimpleGraph.fromEdgeSet (E' : Set (Sym2 T.F))
  let d₁' : dualDarts T E := alphaE T E d₀'
  have hstep_reach : ∀ x : dualDarts T E, G'.Reachable d₀.1 x.1.1 → x ≠ d₀' →
      G'.Reachable d₀.1 (phiE T E x).1.1 := by
    intro x hrx hne
    have hface : (phiE T E x).1.1 = (T.oppSpoke x.1).1 := by
      simp only [phiE, Equiv.Perm.mul_apply, sigmaE, alphaE, Equiv.coe_fn_mk]
      split_ifs <;> rfl
    rw [hface]
    have hx_ne_e : T.dualEdgeOfSpoke x.1 ≠ e := by
      intro heq
      rcases (dualEdgeOfSpoke_eq_iff_rot T x.1 d₀).mp heq with ha | hb
      · exact hne (Subtype.ext ha)
      · exact hbridge ((congrArg Prod.fst hb) ▸ hrx)
    have hadj : G'.Adj x.1.1 (T.oppSpoke x.1).1 := by
      refine ⟨?_, (T.oppSpoke_ne_face x.1).symm⟩
      exact Finset.mem_erase.mpr ⟨hx_ne_e, (Finset.mem_filter.mp x.2).2⟩
    exact hrx.trans hadj.reachable
  rcases exists_pos_pow_eq_self (phiE T E) d₁' with ⟨k, hk, hper⟩
  by_contra hnot
  have hnever : ∀ n : ℕ, ((phiE T E) ^ n) d₁' ≠ d₀' := fun n h =>
    hnot (sameCycleRel_symm ⟨n, h⟩)
  have hall : ∀ n : ℕ, 1 ≤ n → G'.Reachable d₀.1 (((phiE T E) ^ n) d₁').1.1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        have hα1 : (alphaE T E d₁').1 = d₀ := T.oppSpoke_invol d₀
        have hf : (phiE T E d₁').1.1 = d₀.1 := by
          have hsig : ∀ d : dualDarts T E, (sigmaE T E d).1.1 = d.1.1 := fun d => by
            simp only [sigmaE, Equiv.coe_fn_mk]; split_ifs <;> rfl
          exact (hsig (alphaE T E d₁')).trans (congrArg Prod.fst hα1)
        change G'.Reachable d₀.1 (((phiE T E) ^ 1) d₁').1.1
        rw [pow_one, hf]
      | succ n =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep_reach _ (ih (by omega)) (hnever (n + 1))
  have hreach_k := hall k hk
  rw [hper] at hreach_k
  exact hbridge hreach_k

/-- Deleting one edge `e ∈ E` changes `numComps` by `+1` if `e` is a bridge, and `0` otherwise. -/
lemma numComps_erase (T : FiniteSphericalTriangulation) {E : Finset (Sym2 T.F)}
    {d₀ : T.F × Fin 3} (hd₀ : T.dualEdgeOfSpoke d₀ ∈ E) :
    let e := T.dualEdgeOfSpoke d₀
    let G' := SimpleGraph.fromEdgeSet ((E.erase e) : Set (Sym2 T.F))
    numComps T (E.erase e) =
      if G'.Reachable d₀.1 (T.oppSpoke d₀).1 then numComps T E else numComps T E + 1 := by
  intro e G'
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 T.F))
  let compG : T.F → Finset T.F := fun t => Finset.univ.filter (fun u => G.Reachable t u)
  let compG' : T.F → Finset T.F := fun t => Finset.univ.filter (fun u => G'.Reachable t u)
  have hle : G' ≤ G := fun u v h => ⟨Finset.mem_of_mem_erase h.1, h.2⟩
  have hwalk_G : ∀ u v : T.F, G.Reachable u v →
      G'.Reachable u v ∨
      (G'.Reachable u d₀.1 ∧ G'.Reachable (T.oppSpoke d₀).1 v) ∨
      (G'.Reachable u (T.oppSpoke d₀).1 ∧ G'.Reachable d₀.1 v) := by
    intro u v h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      have hab' : G'.Adj a b ∨ (a = d₀.1 ∧ b = (T.oppSpoke d₀).1) ∨
          (a = (T.oppSpoke d₀).1 ∧ b = d₀.1) := by
        by_cases heq : s(a, b) = e
        · right
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · left; exact ⟨Finset.mem_erase.mpr ⟨heq, hab.1⟩, hab.2⟩
      rcases hab' with hG' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hG'.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨hG'.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hG'.reachable.trans h1, h2⟩)
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  by_cases hreach : G'.Reachable d₀.1 (T.oppSpoke d₀).1
  · rw [if_pos hreach]
    have hcomp_eq : compG' = compG := by
      ext t u
      simp only [compG', compG, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.mono hle
      · intro h
        rcases hwalk_G t u h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1
        · exact h1.trans (hreach.trans h2)
        · exact h1.trans (hreach.symm.trans h2)
    unfold numComps
    change (Finset.univ.image compG').card = (Finset.univ.image compG).card
    rw [hcomp_eq]
  · rw [if_neg hreach]
    let O := Finset.univ.image compG
    let O' := Finset.univ.image compG'
    have hmem_d0 : compG d₀.1 ∈ O := Finset.mem_image.mpr ⟨d₀.1, Finset.mem_univ _, rfl⟩
    have hneq_01 : compG' d₀.1 ≠ compG' (T.oppSpoke d₀).1 := by
      intro heq
      have : (T.oppSpoke d₀).1 ∈ compG' d₀.1 := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      exact hreach (Finset.mem_filter.mp this).2
    have hother : ∀ t : T.F, ¬ G.Reachable d₀.1 t → compG' t = compG t := by
      intro t ht
      ext u
      simp only [compG', compG, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.mono hle
      · intro h
        rcases hwalk_G t u h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact (ht (h1.symm.mono hle)).elim
        · have hadj : G.Adj d₀.1 (T.oppSpoke d₀).1 := ⟨hd₀, (T.oppSpoke_ne_face d₀).symm⟩
          exact (ht (hadj.reachable.trans (h1.symm.mono hle))).elim
    have hsplit : ∀ t : T.F, G.Reachable d₀.1 t →
        compG' t = compG' d₀.1 ∨ compG' t = compG' (T.oppSpoke d₀).1 := by
      intro t ht
      have heq_c : ∀ a b : T.F, G'.Reachable a b → compG' b = compG' a := by
        intro a b hab; ext u
        simp only [compG', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hab.trans h, fun h => hab.symm.trans h⟩
      rcases hwalk_G d₀.1 t ht with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl (heq_c d₀.1 t h1)
      · exact Or.inr (heq_c (T.oppSpoke d₀).1 t h2)
      · exact (hreach h1).elim
    have h0_notin : compG' d₀.1 ∉ O.erase (compG d₀.1) := by
      intro hmem
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hmem) with ⟨t, _, ht⟩
      have hd : d₀.1 ∈ compG t := by
        rw [ht]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      have hGt : compG t = compG d₀.1 := by
        ext u; simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdt := (Finset.mem_filter.mp hd).2
        exact ⟨fun h => hdt.symm.trans h, fun h => hdt.trans h⟩
      exact (Finset.mem_erase.mp hmem).1 (ht.symm.trans hGt)
    have h1_notin : compG' (T.oppSpoke d₀).1 ∉ O.erase (compG d₀.1) := by
      intro hmem
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hmem) with ⟨t, _, ht⟩
      have hd : (T.oppSpoke d₀).1 ∈ compG t := by
        rw [ht]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      have hadj : G.Adj d₀.1 (T.oppSpoke d₀).1 := ⟨hd₀, (T.oppSpoke_ne_face d₀).symm⟩
      have hGt : compG t = compG d₀.1 := by
        ext u; simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdt := hadj.reachable.trans (Finset.mem_filter.mp hd).2.symm
        exact ⟨fun h => hdt.trans h, fun h => hdt.symm.trans h⟩
      exact (Finset.mem_erase.mp hmem).1 (ht.symm.trans hGt)
    have hO'_eq : O' = insert (compG' d₀.1) (insert (compG' (T.oppSpoke d₀).1) (O.erase (compG d₀.1))) := by
      ext S
      simp only [O', O, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        by_cases ht : G.Reachable d₀.1 t
        · rcases hsplit t ht with h1 | h2
          · left; exact h1
          · right; left; exact h2
        · right; right
          refine ⟨?_, t, (hother t ht).symm⟩
          intro heq; rw [hother t ht] at heq
          have : t ∈ compG d₀.1 := by
            rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
          exact ht (Finset.mem_filter.mp this).2
      · rintro (rfl | rfl | ⟨hne, t, rfl⟩)
        · exact ⟨d₀.1, rfl⟩
        · exact ⟨(T.oppSpoke d₀).1, rfl⟩
        · have ht : ¬ G.Reachable d₀.1 t := by
            intro h
            apply hne; ext u
            simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hu => h.trans hu, fun hu => h.symm.trans hu⟩
          exact ⟨t, hother t ht⟩
    change O'.card = O.card + 1
    rw [hO'_eq, Finset.card_insert_of_notMem (by simp [hneq_01, h0_notin]),
        Finset.card_insert_of_notMem h1_notin, Finset.card_erase_of_mem hmem_d0]
    have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨compG d₀.1, hmem_d0⟩
    omega

/-- **Monotonicity of Euler excess under edge deletion**:
`eulerExcess T E ≤ eulerExcess T (E.erase e)` for every edge `e ∈ E`. -/
lemma eulerExcess_le_erase (T : FiniteSphericalTriangulation) {E : Finset (Sym2 T.F)}
    (hE : E ⊆ T.dualGraph.edgeFinset) {e : Sym2 T.F} (he : e ∈ E) :
    eulerExcess T E ≤ eulerExcess T (E.erase e) := by
  have heG : e ∈ T.dualGraph.edgeFinset := hE he
  rw [SimpleGraph.mem_edgeFinset] at heG
  induction e using Sym2.ind with
  | _ t u =>
    rw [SimpleGraph.mem_edgeSet] at heG
    rcases heG with ⟨j, rfl⟩
    let d₀ : T.F × Fin 3 := (t, j)
    have hd₀ : T.dualEdgeOfSpoke d₀ ∈ E := he
    have he_eq : s(t, (T.oppSpoke (t, j)).1) = T.dualEdgeOfSpoke d₀ := rfl
    rw [he_eq]
    have hcard : (E.erase (T.dualEdgeOfSpoke d₀)).card + 1 = E.card :=
      Finset.card_erase_add_one hd₀
    have hfaces := numFaces_erase T hd₀
    have hcomps := numComps_erase T hd₀
    dsimp only at hfaces hcomps
    let d₀' : dualDarts T E := ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
    let d₁' : dualDarts T E := alphaE T E d₀'
    have hne01 : d₀' ≠ d₁' := fun h =>
      T.oppSpoke_ne_face d₀ (congrArg Prod.fst (congrArg Subtype.val h)).symm
    unfold eulerExcess
    by_cases hreach : (SimpleGraph.fromEdgeSet ((E.erase (T.dualEdgeOfSpoke d₀)) : Set (Sym2 T.F))).Reachable
        d₀.1 (T.oppSpoke d₀).1
    · rw [if_pos hreach] at hcomps
      rw [hfaces, hcomps]
      by_cases hsame : sameCycleRel (phiE T E) d₀' d₁'
      · have hcyc := numCycles_mul_swap_of_sameCycle (phiE T E) hne01 hsame
        rw [hcyc]; omega
      · have hcyc := numCycles_mul_swap_of_not_sameCycle (phiE T E) hsame
        dsimp only [d₀', d₁'] at hcyc hfaces ⊢
        omega
    · rw [if_neg hreach] at hcomps
      rw [hfaces, hcomps]
      have hsame : sameCycleRel (phiE T E) d₀' d₁' := sameCycle_of_bridge T hd₀ hreach
      have hcyc := numCycles_mul_swap_of_sameCycle (phiE T E) hne01 hsame
      rw [hcyc]; omega

/-- Monotonicity for arbitrary inclusions `E₁ ⊆ E₂ ⊆ E(Γ_sph)`. -/
lemma eulerExcess_anti (T : FiniteSphericalTriangulation) {E₁ E₂ : Finset (Sym2 T.F)}
    (hsub : E₁ ⊆ E₂) (hE₂ : E₂ ⊆ T.dualGraph.edgeFinset) :
    eulerExcess T E₂ ≤ eulerExcess T E₁ := by
  have hdiff : ∀ k : ℕ, ∀ A B : Finset (Sym2 T.F), A ⊆ B → B ⊆ T.dualGraph.edgeFinset →
      (B \ A).card = k → eulerExcess T B ≤ eulerExcess T A := by
    intro k
    induction k with
    | zero =>
      intro A B hAB _ hk
      have hEq : B = A := by
        ext e; constructor
        · intro he; by_contra hna
          have : e ∈ B \ A := Finset.mem_sdiff.mpr ⟨he, hna⟩
          rw [Finset.card_eq_zero.mp hk] at this; exact Finset.notMem_empty e this
        · exact fun he => hAB he
      rw [hEq]
    | succ k ih =>
      intro A B hAB hB hk
      have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨e, he⟩
      rcases Finset.mem_sdiff.mp he with ⟨heB, heA⟩
      have h1 := eulerExcess_le_erase T hB heB
      have hsub' : A ⊆ B.erase e := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => heA (h ▸ hx), hAB hx⟩
      have hB' : B.erase e ⊆ T.dualGraph.edgeFinset :=
        Finset.Subset.trans (Finset.erase_subset e B) hB
      have hsdiff : (B.erase e) \ A = (B \ A).erase e := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hk' : ((B.erase e) \ A).card = k := by
        rw [hsdiff, Finset.card_erase_of_mem he, hk]; omega
      exact le_trans h1 (ih A (B.erase e) hsub' hB' hk')
  exact hdiff (E₂ \ E₁).card E₁ E₂ hsub hE₂ rfl

/-- Empty dual subgraph has `eulerExcess T ∅ = 0`. -/
lemma eulerExcess_empty (T : FiniteSphericalTriangulation) :
    eulerExcess T ∅ = 0 := by
  unfold eulerExcess
  have hisol : numIsol T ∅ = Fintype.card T.F := by unfold numIsol; simp
  have hcyc : numCycles (phiE T ∅) = 0 := by
    unfold numCycles
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun S hS => ?_)
    rcases Finset.mem_image.mp hS with ⟨⟨d, hd⟩, _, _⟩
    simp [dualDarts] at hd
  have hcomps : numComps T ∅ = Fintype.card T.F := by
    unfold numComps
    have hsing : ∀ t : T.F,
        Finset.univ.filter (fun u : T.F =>
          (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 T.F)) : Set (Sym2 T.F))).Reachable t u) = {t} := by
      intro t; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; obtain ⟨w⟩ := h
        cases w with
        | nil => rfl
        | cons hab _ => exact absurd hab.1 (by simp)
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hEq : Finset.univ.image (fun t : T.F =>
        Finset.univ.filter (fun u : T.F =>
          (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 T.F)) : Set (Sym2 T.F))).Reachable t u)) =
        Finset.univ.image (fun t : T.F => ({t} : Finset T.F)) := by
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact exists_congr fun t => by rw [hsing t]
    rw [hEq, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
        Finset.card_univ]
  rw [Finset.card_empty, hisol, hcyc, hcomps]
  omega

/-- Full dual graph `T.dualGraph.edgeFinset` has `0 ≤ eulerExcess T T.dualGraph.edgeFinset`. -/
lemma eulerExcess_full_nonneg (T : FiniteSphericalTriangulation) :
    0 ≤ eulerExcess T T.dualGraph.edgeFinset := by
  let E := T.dualGraph.edgeFinset
  have hisol : numIsol T E = 0 := by
    unfold numIsol
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ h
    exact h 0 (by
      rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
      exact ⟨0, rfl⟩)
  have hcomps : numComps T E = 1 := by
    unfold numComps
    have hgraph : SimpleGraph.fromEdgeSet (E : Set (Sym2 T.F)) = T.dualGraph := by
      ext t u; simp [E]
    have hconn : T.dualGraph.Connected := by
      have hrel : T.dualGraph = SimpleGraph.fromRel (fun t u : T.F => ∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u) := by
        ext t u
        simp only [SimpleGraph.fromRel_adj]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨(T.oppSpoke_ne_face (t, j)).symm, Or.inl ⟨j, rfl⟩⟩
        · rintro ⟨_, ⟨j, rfl⟩ | ⟨j, hj⟩⟩
          · exact ⟨j, rfl⟩
          · refine ⟨(T.oppSpoke (u, j)).2, ?_⟩
            rw [← hj, T.oppSpoke_invol]
      rw [hrel]; exact T.dual_connected
    have hall : ∀ t : T.F,
        Finset.univ.filter (fun u : T.F =>
          (SimpleGraph.fromEdgeSet (E : Set (Sym2 T.F))).Reachable t u) = Finset.univ := by
      intro t; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hgraph]
      exact hconn t u
    obtain ⟨f₀⟩ := T.nonemptyF
    have himg : Finset.univ.image (fun t : T.F =>
        Finset.univ.filter (fun u : T.F =>
          (SimpleGraph.fromEdgeSet (E : Set (Sym2 T.F))).Reachable t u)) = {Finset.univ} := by
      ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨t, rfl⟩; exact hall t
      · rintro rfl; exact ⟨f₀, hall f₀⟩
    rw [himg, Finset.card_singleton]
  let vtx : dualDarts T E → T.V := fun d => T.verts d.1.1 (d.1.2 + 1)
  have hvtx_inv : ∀ d : dualDarts T E, vtx (phiE T E d) = vtx d := by
    intro ⟨⟨t, j⟩, hd⟩
    have h1 : T.dualEdgeOfSpoke ((T.oppSpoke (t, j)).1, (T.oppSpoke (t, j)).2 + 1) ∈ E := by
      rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
      exact ⟨(T.oppSpoke (t, j)).2 + 1, rfl⟩
    have hphi : (phiE T E ⟨(t, j), hd⟩).1 = ((T.oppSpoke (t, j)).1, (T.oppSpoke (t, j)).2 + 1) := by
      simp only [phiE, Equiv.Perm.mul_apply, sigmaE, alphaE, Equiv.coe_fn_mk, h1, ↓reduceDIte]
    change T.verts (phiE T E ⟨(t, j), hd⟩).1.1 ((phiE T E ⟨(t, j), hd⟩).1.2 + 1) = T.verts t (j + 1)
    rw [hphi]
    have hadd : (T.oppSpoke (t, j)).2 + 1 + 1 = (T.oppSpoke (t, j)).2 + 2 := by
      generalize (T.oppSpoke (t, j)).2 = k; fin_cases k <;> decide
    rw [hadd, T.oppSpoke_verts_2]
  have hvtx_pow : ∀ (n : ℕ) (d : dualDarts T E), vtx (((phiE T E) ^ n) d) = vtx d := by
    intro n d
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hvtx_inv, ih]
  have hvtx_surj : Function.Surjective vtx := by
    intro v
    obtain ⟨f₀⟩ := T.nonemptyF
    have hex_adj : ∃ w : T.V, T.G.Adj v w := by
      by_cases hv : v = T.verts f₀ 0
      · exact ⟨T.verts f₀ 1, hv ▸ T.verts_adj f₀ 0 1 (by decide)⟩
      · obtain ⟨p⟩ := T.connectedG v (T.verts f₀ 0)
        cases p with
        | nil => exact (hv rfl).elim
        | cons hadj _ => exact ⟨_, hadj⟩
    rcases hex_adj with ⟨w, hadj⟩
    rcases T.edge_covered hadj with ⟨t, j, ht1, _⟩
    have hmem : (t, j) ∈ dualDarts T E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
      exact ⟨j, rfl⟩⟩
    exact ⟨⟨(t, j), hmem⟩, ht1⟩
  have hcyc_ge : Fintype.card T.V ≤ numCycles (phiE T E) := by
    let O := Finset.univ.image (orbitFinset (phiE T E))
    have hsurj_O : (Finset.univ : Finset T.V) ⊆ O.image (fun S =>
        if h : S.Nonempty then vtx (Classical.choose h) else vtx (Classical.choose (hvtx_surj (Classical.arbitrary T.V)))) := by
      intro v _
      rcases hvtx_surj v with ⟨d, rfl⟩
      let S := orbitFinset (phiE T E) d
      have hS_mem : S ∈ O := Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩
      have hS_ne : S.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, sameCycleRel_refl _ d⟩⟩
      refine Finset.mem_image.mpr ⟨S, hS_mem, ?_⟩
      simp only [hS_ne, ↓reduceDIte]
      have hch := (Finset.mem_filter.mp (Classical.choose_spec hS_ne)).2
      rcases hch with ⟨n, hn⟩
      rw [← hn, hvtx_pow]
    have hOeq : O.card = numCycles (phiE T E) := rfl
    calc Fintype.card T.V = (Finset.univ : Finset T.V).card := rfl
      _ ≤ (O.image _).card := Finset.card_le_card hsurj_O
      _ ≤ O.card := Finset.card_image_le
      _ = numCycles (phiE T E) := hOeq
  have hedge_eq : E.card = T.G.edgeFinset.card := by
    have hdual_fib : ∀ e ∈ E,
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ t u =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨j, rfl⟩
        have hset : Finset.univ.filter (fun d : T.F × Fin 3 =>
            T.dualEdgeOfSpoke d = s(t, (T.oppSpoke (t, j)).1)) = {(t, j), T.oppSpoke (t, j)} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          exact dualEdgeOfSpoke_eq_iff_rot T d (t, j)
        rw [hset, Finset.card_pair (fun h => T.oppSpoke_ne_face (t, j) (congrArg Prod.fst h).symm)]
    have hdual_sum := Finset.card_eq_sum_card_fiberwise
      (f := T.dualEdgeOfSpoke) (s := (Finset.univ : Finset (T.F × Fin 3)))
      (t := E) (fun d _ => by
        show T.dualEdgeOfSpoke d ∈ T.dualGraph.edgeFinset
        rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
        exact ⟨d.2, rfl⟩)
    rw [Finset.sum_congr rfl hdual_fib, Finset.sum_const, smul_eq_mul] at hdual_sum
    have hprim_mem : ∀ d : T.F × Fin 3, T.primalEdgeOfSpoke d ∈ T.G.edgeFinset := fun ⟨t, j⟩ => by
      rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.primalEdgeOfSpoke, SimpleGraph.mem_edgeSet]
      exact T.verts_adj t (j + 1) (j + 2) (by fin_cases j <;> decide)
    have hprim_fib : ∀ e ∈ T.G.edgeFinset,
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.primalEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases T.edge_covered he with ⟨t, j, hu, hv⟩
        have hset : Finset.univ.filter (fun d : T.F × Fin 3 =>
            T.primalEdgeOfSpoke d = s(u, v)) = {(t, j), T.oppSpoke (t, j)} := by
          ext ⟨t', j'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, FiniteSphericalTriangulation.primalEdgeOfSpoke, Sym2.eq_iff]
          rw [← hu, ← hv]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; rcases T.oriented_edge_unique h1 h2 with ⟨rfl, rfl⟩; rfl
            · right
              have h1' : T.verts t' (j' + 1) = T.verts (T.oppSpoke (t, j)).1 ((T.oppSpoke (t, j)).2 + 1) := by
                rw [T.oppSpoke_verts_1]; exact h1
              have h2' : T.verts t' (j' + 2) = T.verts (T.oppSpoke (t, j)).1 ((T.oppSpoke (t, j)).2 + 2) := by
                rw [T.oppSpoke_verts_2]; exact h2
              rcases T.oriented_edge_unique h1' h2' with ⟨ht, hj⟩
              exact Prod.ext ht hj
          · rintro (h | h)
            · left; cases h; exact ⟨rfl, rfl⟩
            · right
              have ht := congrArg Prod.fst h; have hj := congrArg Prod.snd h
              dsimp only at ht hj
              rw [ht, hj, T.oppSpoke_verts_1, T.oppSpoke_verts_2]
              exact ⟨rfl, rfl⟩
        rw [hset, Finset.card_pair (fun h => T.oppSpoke_ne_face (t, j) (congrArg Prod.fst h).symm)]
    have hprim_sum := Finset.card_eq_sum_card_fiberwise
      (f := T.primalEdgeOfSpoke) (s := (Finset.univ : Finset (T.F × Fin 3)))
      (t := T.G.edgeFinset) (fun d _ => hprim_mem d)
    rw [Finset.sum_congr rfl hprim_fib, Finset.sum_const, smul_eq_mul] at hprim_sum
    omega
  change 0 ≤ (Fintype.card T.F : ℤ) - (E.card : ℤ) +
    ((numCycles (phiE T E) + numIsol T E : ℕ) : ℤ) - 2 * (numComps T E : ℤ)
  have heuler := T.euler_sphere
  omega

/-- **Exact Genus-0 Euler Identity for Every Dual Subgraph**:
For every `H ⊆ T.dualGraph.edgeFinset`, `eulerExcess T H = 0`. -/
theorem eulerExcess_eq_zero (T : FiniteSphericalTriangulation) {H : Finset (Sym2 T.F)}
    (hH : H ⊆ T.dualGraph.edgeFinset) :
    eulerExcess T H = 0 := by
  have h1 : eulerExcess T T.dualGraph.edgeFinset ≤ eulerExcess T H :=
    eulerExcess_anti T hH (Finset.Subset.refl _)
  have h2 : eulerExcess T H ≤ eulerExcess T ∅ :=
    eulerExcess_anti T (Finset.empty_subset H) hH
  have h0 := eulerExcess_full_nonneg T
  rw [eulerExcess_empty] at h2
  omega

/-! ### 3. The 6-Element Theta Permutation (`Bool × Fin 3`) -/

/-- The induced 6-element face permutation on `Bool × Fin 3` for a theta-subgraph whose
three internally-vertex-disjoint paths match spoke `j` of `t` to spoke `π j` of `u`. -/
def thetaSixPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Bool × Fin 3) where
  toFun
    | (false, j) => (true, π j + 1)
    | (true, k) => (false, π.symm k + 1)
  invFun
    | (false, j) => (true, π (j + 2))
    | (true, k) => (false, π.symm (k + 2))
  left_inv := by
    rintro ⟨b, j⟩
    cases b <;> simp [show ∀ x : Fin 3, x + 1 + 2 = x by decide]
  right_inv := by
    rintro ⟨b, j⟩
    cases b <;> simp [show ∀ x : Fin 3, x + 2 + 1 = x by decide]

/-- **Pure finite check**: `numCycles (thetaSixPerm π) = 3` implies `π` is an odd
(orientation-reversing) permutation of `Fin 3`, i.e. `∃ l : Fin 3, ∀ j : Fin 3, π j = l - j`. -/
theorem thetaSixPerm_three_cycles_imp_odd (π : Equiv.Perm (Fin 3))
    (h3 : numCycles (thetaSixPerm π) = 3) :
    ∃ l : Fin 3, ∀ j : Fin 3, π j = l - j := by
  by_contra hnot
  -- Every permutation of `Fin 3` is either a shift `j ↦ j + c` (even) or a reflection `j ↦ c - j` (odd)!
  have heven : ∃ c : Fin 3, ∀ j : Fin 3, π j = j + c := by
    set c := π 0
    have h1ne : π 1 ≠ c := fun h => absurd (π.injective h) (by decide)
    have h2ne0 : π 2 ≠ c := fun h => absurd (π.injective h) (by decide)
    have h2ne1 : π 2 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
    have h1_cases : π 1 = c + 1 ∨ π 1 = c + 2 := by
      have : ∀ x y : Fin 3, y ≠ x → y = x + 1 ∨ y = x + 2 := by decide
      exact this c (π 1) h1ne
    rcases h1_cases with h1 | h1
    · have h2 : π 2 = c + 2 := by
        have : ∀ x y : Fin 3, y ≠ x → y ≠ x + 1 → y = x + 2 := by decide
        exact this c (π 2) h2ne0 (h1 ▸ h2ne1)
      refine ⟨c, fun j => ?_⟩
      fin_cases j
      · simp [c]
      · change π 1 = 1 + c; rw [h1]; exact (by decide : ∀ x : Fin 3, x + 1 = 1 + x) c
      · change π 2 = 2 + c; rw [h2]; exact (by decide : ∀ x : Fin 3, x + 2 = 2 + x) c
    · have h2 : π 2 = c + 1 := by
        have : ∀ x y : Fin 3, y ≠ x → y ≠ x + 2 → y = x + 1 := by decide
        exact this c (π 2) h2ne0 (h1 ▸ h2ne1)
      exfalso; apply hnot
      refine ⟨c, fun j => ?_⟩
      fin_cases j
      · simp [c]
      · change π 1 = c - 1; rw [h1]; exact (by decide : ∀ x : Fin 3, x + 2 = x - 1) c
      · change π 2 = c - 2; rw [h2]; exact (by decide : ∀ x : Fin 3, x + 1 = x - 2) c
  rcases heven with ⟨c, hc⟩
  have hsymm : ∀ k : Fin 3, π.symm k = k - c := by
    intro k; apply π.injective; rw [π.apply_symm_apply, hc]; abel
  let p := thetaSixPerm π
  have h1 : (p ^ 1) (false, 0) = (true, c + 1) := by simp [p, thetaSixPerm, hc]
  have h2 : (p ^ 2) (false, 0) = (false, 2) := by
    rw [pow_succ', Equiv.Perm.mul_apply, h1]
    simp only [p, thetaSixPerm, Equiv.coe_fn_mk, hsymm]
    exact Prod.ext rfl (by fin_cases c <;> decide)
  have h3' : (p ^ 3) (false, 0) = (true, c) := by
    rw [pow_succ', Equiv.Perm.mul_apply, h2]
    simp only [p, thetaSixPerm, Equiv.coe_fn_mk, hc]
    exact Prod.ext rfl (by fin_cases c <;> decide)
  have h4 : (p ^ 4) (false, 0) = (false, 1) := by
    rw [pow_succ', Equiv.Perm.mul_apply, h3']
    simp only [p, thetaSixPerm, Equiv.coe_fn_mk, hsymm]
    exact Prod.ext rfl (by fin_cases c <;> decide)
  have h5 : (p ^ 5) (false, 0) = (true, c + 2) := by
    rw [pow_succ', Equiv.Perm.mul_apply, h4]
    simp only [p, thetaSixPerm, Equiv.coe_fn_mk, hc]
    exact Prod.ext rfl (by fin_cases c <;> decide)
  have hall : ∀ x : Bool × Fin 3, sameCycleRel p (false, 0) x := by
    rintro ⟨b, j⟩
    cases b
    · fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨4, h4⟩
      · exact ⟨2, h2⟩
    · have hor : j = c ∨ j = c + 1 ∨ j = c + 2 := by fin_cases c <;> fin_cases j <;> decide
      rcases hor with rfl | rfl | rfl
      · exact ⟨3, h3'⟩
      · exact ⟨1, h1⟩
      · exact ⟨5, h5⟩
  have hcard1 : numCycles p = 1 := by
    unfold numCycles
    have himg : Finset.univ.image (orbitFinset p) = {orbitFinset p (false, 0)} := by
      ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩; exact ((orbitFinset_eq_iff p (false, 0) x).mpr (hall x)).symm
      · rintro rfl; exact ⟨(false, 0), rfl⟩
    rw [himg, Finset.card_singleton]
  change numCycles p = 3 at h3
  omega

end PercolationRSW
