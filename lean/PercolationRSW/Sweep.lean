-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ReimerArms

@[expose] public section

/-!
# Finite rightmost-crossing sweep

Candidates are ordered once, before sampling. If two candidates intersect,
the right envelope can be followed by a path using just the chosen path
and the visible portion of the competitor. Disjoint later candidates are
beyond the visible region. These are deterministic properties of the
ordered path family. No assumption about the conditional law of the
successively revealed regions is used.
-/

namespace PercolationRSW.ArmSweep

open MeasureTheory

noncomputable section

/-- A priority order together with its geometric visibility properties.
The vertices used to disprove optimality can include just a portion of
the competing path. This matters even when two paths have the same color. -/
structure Family (V : Type) (n : ℕ) where
  path : Fin n → List V
  tip : Fin n → V
  seen : Fin n → Finset V
  onPath : ∀ i, tip i ∈ path i
  visible : ∀ i, ∀ v ∈ path i, v ∈ seen i
  away : ∀ {i k}, i < k → (∀ v ∈ path i, v ∉ path k) → ∀ v ∈ path k, v ∉ seen i
  earlier : ∀ {i k}, k < i → (∀ v ∈ path i, v ∉ path k) → ∀ v ∈ path k, v ∈ seen i
  envelope : ∀ {i k}, k < i → (∃ v ∈ path i, v ∈ path k) →
    ∃ b < i, ∀ v ∈ path b, v ∈ path i ∨ (v ∈ path k ∧ v ∈ seen i)

namespace Family

variable {V : Type} {n : ℕ} {F : Family V n} {ω σ : V → Bool} {i k : Fin n}

def Monochrome (F : Family V n) (ω : V → Bool) (i : Fin n) : Prop :=
  ∀ v ∈ F.path i, ω v = ω (F.tip i)

def Avoids (F : Family V n) (B : Set V) (i : Fin n) : Prop :=
  ∀ v ∈ F.path i, v ∉ B

def First (F : Family V n) (ω : V → Bool) (B : Set V) (i : Fin n) : Prop :=
  F.Monochrome ω i ∧ F.Avoids B i ∧
    ∀ k : Fin n, F.Monochrome ω k → F.Avoids B k → i ≤ k

variable {B : Set V}

theorem first_of_nonempty (h : ∃ i, F.Monochrome ω i ∧ F.Avoids B i) :
    ∃ i, F.First ω B i := by
  classical
  let X := Finset.univ.filter fun i => F.Monochrome ω i ∧ F.Avoids B i
  have ne : X.Nonempty := by simpa [X, Finset.Nonempty] using h
  obtain ⟨hm, ha⟩ := (Finset.mem_filter.mp (X.min'_mem ne)).2
  exact ⟨_, hm, ha, fun k hk hb => X.min'_le _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hk, hb⟩)⟩

theorem First.unique (h : F.First ω B i) (g : F.First ω B k) : i = k :=
  le_antisymm (h.2.2 _ g.1 g.2.1) (g.2.2 _ h.1 h.2.1)

/-- Earlier competitors after resampling can be replaced by visible
competitors avoiding every previously selected site. -/
theorem First.stable (h : F.First ω B i) (he : ∀ v ∈ F.seen i, ω v = σ v) :
    F.First σ B i := by
  have ha : F.Monochrome σ i := by
    intro v hv
    rw [← he v (F.visible i v hv), ← he _ (F.visible i _ (F.onPath i))]
    exact h.1 v hv
  refine ⟨ha, h.2.1, ?_⟩
  intro k hk hb
  by_contra! hki
  by_cases hit : ∃ v ∈ F.path i, v ∈ F.path k
  · obtain ⟨b, hbi, hsub⟩ := F.envelope hki hit
    obtain ⟨v, hv, hv'⟩ := hit
    have eq : σ (F.tip k) = σ (F.tip i) := (hk v hv').symm.trans (ha v hv)
    have col : ∀ z ∈ F.path b, ω z = σ (F.tip i) := by
      intro z hz
      rcases hsub z hz with hi | ⟨hk', hs⟩
      · exact (he z (F.visible i z hi)).trans (ha z hi)
      · exact (he z hs).trans ((hk z hk').trans eq)
    apply hbi.not_ge
    refine h.2.2 b (fun z hz => (col z hz).trans (col _ (F.onPath b)).symm) ?_
    intro z hz
    exact (hsub z hz).elim (h.2.1 z) (fun h => hb z h.1)
  · have hvis := F.earlier hki (by simpa using hit)
    apply hki.not_ge
    refine h.2.2 k ?_ hb
    intro v hv
    rw [he v (hvis v hv), he _ (hvis _ (F.onPath k))]
    exact hk v hv

end Family
end

end PercolationRSW.ArmSweep
