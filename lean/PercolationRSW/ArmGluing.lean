-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BlockDefects

@[expose] public section

/-!
# Extension and quasi-multiplicativity from bounded-cost gluing

Use the same gluing inequality at the two ends of an annulus to compare the
probabilities of shortened blocks to those of the original events. Apply it
at the middle scale for the lower product bound. For the upper bound the
two shortened blocks depend on disjoint sites.
-/

namespace PercolationRSW.Annular

open MeasureTheory

variable {T : PeriodicTriangulation} {x : ℂ} {A : Family T} {p : unitInterval}
  {r R m s K : ℝ}

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)

private theorem prob_mono {E F : Event T} (h : E ⊆ F) : P E ≤ P F := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  exact measureReal_mono h

theorem Join.shorten_outer (h : Join p x A s K) (hs : 4 * T.dMax ≤ s)
    (hr : s ≤ r) (hR : 2 * r ≤ R) :
    P (block x A r (R / 2)) ≤ K * P (A r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hd := T.dMax_pos
  have ht := h r R R hr hR (by linarith) (by linarith)
  rwa [block_short (show R < 2 * (4 * R) by linarith), probReal_univ, mul_one] at ht

theorem Join.shorten_inner (h : Join p x A s K) (hs : 4 * T.dMax ≤ s)
    (hr : s ≤ r) (hR : 2 * r ≤ R) :
    P (block x A (4 * r) R) ≤ K * P (A r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hd := T.dMax_pos
  have ht := h r R r hr hR (by linarith) (by linarith)
  rwa [block_short (show r / 2 < 2 * r by linarith), probReal_univ, one_mul] at ht

theorem Join.extend (h : Join p x A s K) (hs : 4 * T.dMax ≤ s) (hK : 1 ≤ K)
    (hr : 2 * s ≤ r) (hR : 2 * r ≤ R) :
    (K ^ 2)⁻¹ * P (A r R) ≤ P (A (r / 2) (2 * R)) ∧
      P (A (r / 2) (2 * R)) ≤ K ^ 2 * P (A r R) := by
  have hd := T.dMax_pos
  have hK' : 0 < K := by linarith
  constructor
  · rw [inv_mul_le_iff₀ (by positivity : 0 < K ^ 2), sq, mul_assoc]
    have hinner := h.shorten_inner hs (show s ≤ r / 2 by linarith)
      (show 2 * (r / 2) ≤ R by linarith)
    have houter := h.shorten_outer hs (show s ≤ r / 2 by linarith)
      (show 2 * (r / 2) ≤ 2 * R by linarith)
    have h₁ : A r R ⊆ block x A (4 * (r / 2)) R := subset_block (by linarith) le_rfl
    have h₂ : A (r / 2) R ⊆ block x A (r / 2) (2 * R / 2) :=
      subset_block le_rfl (by linarith)
    exact ((prob_mono h₁).trans hinner).trans
      (mul_le_mul_of_nonneg_left ((prob_mono h₂).trans houter) hK'.le)
  · have h₁ : A (r / 2) (2 * R) ⊆ block x A r R :=
      subset_block (by linarith) (by linarith)
    exact ((prob_mono h₁).trans (h.compare hs (by linarith) hR)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg)

theorem Join.product (h : Join p x A s K) (hs : 4 * T.dMax ≤ s) (hK : 1 ≤ K)
    (hr : s ≤ r) (hm : 2 * r ≤ m) (hR : 2 * m ≤ R) :
    (K ^ 2)⁻¹ * P (A r m) * P (A m R) ≤ P (A r R) ∧
      P (A r R) ≤ K ^ 2 * P (A r m) * P (A m R) := by
  have hd := T.dMax_pos
  have hK' : 0 < K := by linarith
  have h₁ : A r m ⊆ block x A r (m / 2) := subset_block le_rfl (by linarith)
  have h₂ : A m R ⊆ block x A (4 * m) R := subset_block (by linarith) le_rfl
  constructor
  · rw [mul_assoc, inv_mul_le_iff₀ (by positivity : 0 < K ^ 2)]
    refine (mul_le_mul (prob_mono h₁) (prob_mono h₂) measureReal_nonneg
      measureReal_nonneg).trans ?_
    refine (h r R m hr (by linarith) (by linarith) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg
  · have hsub : A r R ⊆ block x A r R := subset_block le_rfl le_rfl
    refine ((prob_mono hsub).trans
      (prob_split p (m := m) (by linarith) (by linarith) (by linarith))).trans ?_
    have hlo := h.shorten_outer hs hr hm
    have hhi := h.shorten_inner hs (by linarith) hR
    refine (mul_le_mul hlo hhi measureReal_nonneg
      (mul_nonneg hK'.le measureReal_nonneg)).trans_eq ?_
    ring

/-- On bounded ratios the same hypothesis supplies the lower bound
directly, as both restricted blocks are empty. -/
theorem Join.short_lower (h : Join p x A s K) (hs : 4 * T.dMax ≤ s)
    (hr : s ≤ r) (hR : 2 * r ≤ R) (hu : R < 16 * r) : 1 ≤ K * P (A r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hd := T.dMax_pos
  have ht := h r R (2 * r) hr hR (by linarith) (by linarith)
  rwa [block_short (show 2 * r / 2 < 2 * r by linarith), block_short (by linarith :
    R < 2 * (4 * (2 * r))), probReal_univ, one_mul] at ht

end PercolationRSW.Annular
