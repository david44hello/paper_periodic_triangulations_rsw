-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorSwitch

@[expose] public section

/-!
# Arbitrary permutations of the bulk colors

It suffices to separate the gaps between consecutive slots in one linear
listing. No crosscut for the wrap-around pair is required.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open ArmSweep.Envelope ArmSweep.Envelope.Subdivision

variable {V : Type} {j : ℕ} {T : PeriodicTriangulation}
  {D : Fin j → Rectangle V}

/-- The access graphs and banks may be chosen separately for each gap. -/
def Consecutive (D : Fin j → Rectangle V) : Prop :=
  ∀ a b : Fin j, a.val + 1 = b.val →
    ∃ (R : Rectangle V) (B : Banks (board R)), Adjacent D a b B

section Words

variable {f : (Fin j → Bool) → ℝ}

def Invariant (f : (Fin j → Bool) → ℝ) (a b : Fin j) : Prop :=
  ∀ w, f w = f (w ∘ Equiv.swap a b)

theorem Invariant.trans {a b c : Fin j} (h : Invariant f a b) (g : Invariant f b c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Invariant f a c := by
  intro w
  have eq : ((w ∘ Equiv.swap a b) ∘ Equiv.swap b c) ∘ Equiv.swap a b =
      w ∘ Equiv.swap a c := by
    funext i
    by_cases ha : i = a
    · simp [ha,Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    by_cases hb : i = b
    · simp [hb,Equiv.swap_apply_of_ne_of_ne hab hac,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    by_cases hc : i = c
    · simp [hc,Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    simp [Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne hb hc,
      Equiv.swap_apply_of_ne_of_ne ha hc]
  exact (h w).trans ((g _).trans ((h _).trans (congrArg f eq)))

theorem invariant_all
    (h : ∀ a b : Fin j, a.val + 1 = b.val → Invariant f a b) :
    ∀ a b, Invariant f a b := by
  have inc (a b : Fin j) (lt : a < b) : Invariant f a b := by
    cases j with
    | zero => exact Fin.elim0 a
    | succ j =>
      induction b using Fin.inductionOn with
      | zero => exact (Nat.not_lt_zero a.val lt).elim
      | succ k ih =>
        by_cases eq : a = k.castSucc
        · exact h _ _ (by rw [eq]; rfl)
        have le : a ≤ k.castSucc := Nat.le_of_lt_succ (show a.val < k.val + 1 from lt)
        exact (ih (lt_of_le_of_ne le eq)).trans (h k.castSucc k.succ rfl)
          eq Fin.castSucc_lt_succ.ne lt.ne
  intro a b
  rcases lt_trichotomy a b with lt|eq|gt
  · exact inc a b lt
  · subst b
    intro w
    simp
  · rw [show Invariant f a b = Invariant f b a by unfold Invariant; rw [Equiv.swap_comm a b]]
    exact inc b a gt

theorem invariant_perm (h : ∀ a b, Invariant f a b) (w : Fin j → Bool)
    (π : Equiv.Perm (Fin j)) : f w = f (w ∘ π) := by
  have fix (k : ℕ) (hk : k ≤ j) :
      ∃ ρ : Equiv.Perm (Fin j), f w = f (w ∘ ρ) ∧
        ∀ i : Fin j, i.val < k → ρ i = π i := by
    induction k with
    | zero => exact ⟨Equiv.refl _,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨ρ,he,hfix⟩ := ih (by omega)
      let a : Fin j := ⟨k,hk⟩
      let b := ρ.symm (π a)
      refine ⟨(Equiv.swap a b).trans ρ,he.trans (h a b _),fun i hi => ?_⟩
      change ρ (Equiv.swap a b i) = π i
      by_cases ha : i = a
      · simp [ha,b]
      have hlt : i.val < k :=
        lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun h' => ha (Fin.ext h'))
      have hb : i ≠ b := by
        intro eq
        apply ha
        apply π.injective
        rw [← hfix i hlt,eq]
        exact ρ.apply_symm_apply _
      rw [Equiv.swap_apply_of_ne_of_ne ha hb,hfix i hlt]
  obtain ⟨ρ,he,hfix⟩ := fix j le_rfl
  have eq : ρ = π := Equiv.ext fun i => hfix i i.isLt
  rwa [eq] at he

end Words

variable [Fintype V]

theorem Consecutive.invariant (H : Consecutive D) (e : V ↪ T.V) (a b : Fin j) :
    Invariant (fun w => T.critMeasure.real (event e D w)) a b := by
  apply invariant_all _ a b
  intro i k hik
  obtain ⟨_,_,h⟩ := H i k hik
  exact prob_swap e h

theorem prob_perm (e : V ↪ T.V) (H : Consecutive D)
    (w : Fin j → Bool) (π : Equiv.Perm (Fin j)) :
    T.critMeasure.real (event e D w) =
      T.critMeasure.real (event e D (w ∘ π)) :=
  invariant_perm (H.invariant e) w π

end PercolationRSW.PairColor
