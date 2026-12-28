-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PlanarGeometry

@[expose] public section

/-!
# Arm defects and measurable annular blocks

A defect is a site whose color can be changed. The arms are vertex-disjoint,
so two arms never impose incompatible changes. The events after changing at
most d sites still depend only on the original support. For a wide annulus
the support includes a one-edge collar at either end.
-/

namespace PercolationRSW

open MeasureTheory

noncomputable section

variable {V : Type*} {T : PeriodicTriangulation} {U : Set ℂ} {x : ℂ}
  {j d : ℕ} {word : Fin j → Bool} {r R : ℝ} {ω : T.V → Bool}

def faults (A : Set (V → Bool)) (d : ℕ) : Set (V → Bool) :=
  {ω | ∃ D : Finset V, D.card ≤ d ∧ ∃ σ ∈ A, ∀ v, v ∉ D → ω v = σ v}

@[simp] theorem faults_zero (A : Set (V → Bool)) : faults A 0 = A := by
  ext ω
  constructor
  · rintro ⟨D, h, σ, hσ, he⟩
    have hD := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have : ω = σ := funext fun v => he v (by simp [hD])
    exact this.symm ▸ hσ
  · exact fun h => ⟨∅, by simp, ω, h, fun _ _ => rfl⟩

theorem faults_mono {A B : Set (V → Bool)} (h : A ⊆ B) : faults A d ⊆ faults B d := by
  rintro _ ⟨D, hd, σ, hσ, he⟩
  exact ⟨D, hd, σ, h hσ, he⟩

theorem DependsOnFinset.faults_dep {A : Set (V → Bool)} {S : Finset V}
    (h : DependsOnFinset A S) (d : ℕ) : DependsOnFinset (faults A d) S := by
  classical
  have imp : ∀ ω ω' : V → Bool, (∀ v ∈ S, ω v = ω' v) → ω ∈ faults A d → ω' ∈ faults A d := by
    rintro ω ω' he ⟨D, hd, σ, hσ, hag⟩
    let σ' := fun v => if v ∈ S then σ v else ω' v
    refine ⟨D, hd, σ', (h σ σ' (fun v hv => by simp [σ', hv])).mp hσ, ?_⟩
    intro v hv
    by_cases hs : v ∈ S
    · simpa [σ', hs] using (he v hs).symm.trans (hag v hv)
    · simp [σ', hs]
  exact fun ω ω' he => ⟨imp ω ω' he, imp ω' ω fun v hv => (he v hv).symm⟩

private theorem repair_arms {D : Finset T.V} {a : Fin j → List T.V}
    (ha : ∀ i, IsArmInWithDefects T U (word i) x r R ω D (a i))
    (hdis : ∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) :
    ∃ σ : T.V → Bool, (∀ i, IsArmIn T U (word i) x r R σ (a i)) ∧
      ∀ v, v ∉ D → ω v = σ v := by
  classical
  let σ := fun v => if h : ∃ i, v ∈ a i then word (Classical.choose h) else ω v
  refine ⟨σ, ?_, ?_⟩
  · intro i
    obtain ⟨hl, hn, hw, hc, hint, hfirst, hlast⟩ := ha i
    refine ⟨hl, hn, hw, fun v hv => ⟨?_, (hc v hv).2⟩, hint, hfirst, hlast⟩
    have h : ∃ k, v ∈ a k := ⟨i, hv⟩
    have he : i = Classical.choose h :=
      Classical.byContradiction fun hne => hdis _ _ hne v hv (Classical.choose_spec h)
    exact (dite_eq_left h).trans (congrArg word he.symm)
  · intro v hv
    dsimp [σ]
    split
    next h => exact ((ha (Classical.choose h)).choose_spec.2.2.1 v
      (Classical.choose_spec h)).1.resolve_right hv
    next => rfl

private theorem use_defects {D : Finset T.V} {σ : T.V → Bool} {l : List T.V} {c : Bool}
    (h : IsArmIn T U c x r R σ l) (he : ∀ v, v ∉ D → ω v = σ v) :
    IsArmInWithDefects T U c x r R ω D l := by
  obtain ⟨hl, hn, hw, hc, hint, hf, he'⟩ := h
  refine ⟨hl, hn, hw, fun v hv => ⟨?_, (hc v hv).2⟩, hint, hf, he'⟩
  exact or_iff_not_imp_right.mpr fun hv' => (he v hv').trans (hc v hv).1

theorem armEventWithDefects_eq_faults :
    armEventWithDefects T word d x r R = faults (armEvent T word x r R) d := by
  ext ω
  constructor
  · rintro ⟨D, a, shift, hd, ha, hs, ho⟩
    obtain ⟨σ, hσ, he⟩ := repair_arms (word := fun i => word (i + shift)) ha hs
    exact ⟨D, hd, σ, ⟨a, shift, hσ, hs, ho⟩, he⟩
  · rintro ⟨D, hd, σ, ⟨a, shift, ha, hs, ho⟩, he⟩
    exact ⟨D, a, shift, hd, fun i => use_defects (ha i) he, hs, ho⟩

theorem halfPlaneArmEventWithDefects_eq_faults {φ : ℝ} :
    halfPlaneArmEventWithDefects T φ word d x r R =
      faults (halfPlaneArmEvent T φ word x r R) d := by
  ext ω
  constructor
  · rintro ⟨D, a, hd, ha, hs, ho⟩
    obtain ⟨σ, hσ, he⟩ := repair_arms ha hs
    exact ⟨D, hd, σ, ⟨a, hσ, hs, ho⟩, he⟩
  · rintro ⟨D, hd, σ, ⟨a, ha, hs, ho⟩, he⟩
    exact ⟨D, a, hd, fun i => use_defects (ha i) he, hs, ho⟩


end

end PercolationRSW
