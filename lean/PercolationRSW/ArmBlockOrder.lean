-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.AnnularBlocks
public import PercolationRSW.ArmLanding

@[expose] public section

/-!
# Ordered arm events and their restrictions

The cut retains a possible continuation of the original endpoints. It implies
unordered arms in the smaller annulus. For a single arm this loses nothing.
-/

namespace PercolationRSW.Annular

variable {T : PeriodicTriangulation} {x : ℂ} {φ : ℝ} {j : ℕ}
  {word : Fin j → Bool} {r R : ℝ}

theorem block_bulk_subset (hr : 4 * T.dMax ≤ r) (hR : 2 * r ≤ R) :
    block x (armEvent T word x) r R ⊆ unorderedArmEvent T Set.univ word x r R := by
  intro ω h
  obtain ⟨a, b, ha, hb, σ, hσ, he⟩ := h hR
  have hw : r + T.dMax ≤ R := by linarith [T.dMax_nonneg]
  exact (ArmLanding.depends_unordered hw _ _ he).mpr
    (unorderedArmEvent_subset ha hb (armEvent_subset_unorderedArmEvent hσ))

theorem block_halfPlane_subset (hr : 4 * T.dMax ≤ r) (hR : 2 * r ≤ R) :
    block x (halfPlaneArmEvent T φ word x) r R ⊆
      unorderedArmEvent T (rotHalfPlane φ) word x r R := by
  intro ω h
  obtain ⟨a, b, ha, hb, σ, hσ, he⟩ := h hR
  have hw : r + T.dMax ≤ R := by linarith [T.dMax_nonneg]
  exact (ArmLanding.depends_unordered hw _ _ he).mpr
    (unorderedArmEvent_subset ha hb (halfPlaneArmEvent_subset_unorderedArmEvent hσ))

theorem block_one_subset {word : Fin 1 → Bool} (hr : 4 * T.dMax ≤ r) (hR : 2 * r ≤ R) :
    block x (armEvent T word x) r R ⊆ armEvent T word x r R := by
  exact (block_bulk_subset hr hR).trans armEvent_one_eq_unordered.ge

theorem block_halfPlane_one_subset {word : Fin 1 → Bool}
    (hr : 4 * T.dMax ≤ r) (hR : 2 * r ≤ R) :
    block x (halfPlaneArmEvent T φ word x) r R ⊆ halfPlaneArmEvent T φ word x r R := by
  exact (block_halfPlane_subset hr hR).trans halfPlaneArmEvent_one_eq_unordered.ge

end PercolationRSW.Annular
