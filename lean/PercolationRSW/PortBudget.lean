-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PortSpec
public import PercolationRSW.ArmReductions

@[expose] public section

/-!
# Counting the exceptional four-arm landings

There are n possible positions per arm. The conflicts are indexed by
one arm and one position, so the loss is linear in n. We pay the full
n^4 only for the good extensions, where it is a constant. No estimate
here needs a lower bound on the separation constant as a function of
window width. We choose that width after fixing four macroscopic arcs.
-/

namespace PercolationRSW.Garban.Grid.Ports

open MeasureTheory PeriodicTriangulation
open scoped Classical

variable {T : PeriodicTriangulation} {u C η b q K r R : ℝ} {n : ℕ}
  {A E D : Set (T.V → Bool)}

local notation "P" => Measure.real (PeriodicTriangulation.critMeasure T)

theorem choose_port_width (hu : 0 < u) (hC : 0 < C) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8192 ∧ 8*C*η^u ≤ b/2 := by
  have hv : 0 < b / 2 / (8*C) := by positivity
  obtain ⟨d, hd, hl⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ) < 1/8192) (Real.rpow_pos_of_pos hv u⁻¹))
  refine ⟨d, hd, ((lt_min_iff.mp hl).1).le, ?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 8*C),
    ← Real.le_rpow_inv_iff_of_pos hd.le hv.le hu]
  exact (lt_min_iff.mp hl).2.le

private theorem finite_union {ι : Type} [Fintype ι] (G : ι → Set (T.V → Bool))
    {p : ℝ} (h : ∀ i, P (G i) ≤ p) : P (⋃ i, G i) ≤ Fintype.card ι * p := by
  have h₀ := measureReal_biUnion_finset_le (μ := T.critMeasure) Finset.univ G
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa using h₀.trans h₁

theorem conflict_union (G : Fin 4 → Fin n → Set (T.V → Bool))
    (hη : 0 < η) (hC : 0 < C) (hn : (n : ℝ)*η ≤ 2)
    (hsmall : 8*C*η^u ≤ b/2)
    (h : ∀ i k, P (G i k) ≤ C * η^(1+u) * P A) :
    P (⋃ i, ⋃ k, G i k) ≤ b/2 * P A := by
  have hsum := finite_union (fun i => ⋃ k, G i k) (fun i => finite_union (G i) (h i))
  rw [Fintype.card_fin, Fintype.card_fin, Real.rpow_add hη, Real.rpow_one] at hsum
  push_cast at hsum
  refine hsum.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsmall measureReal_nonneg))
  have hle := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 4*C*η^u*P A by positivity)
  linarith only [hle]

/-- An average bound over all the good positions. The large union is
allowed to overlap. Only the conflict term needs to be small. -/
theorem cost (G : Fin 4 → Fin n → Set (T.V → Bool))
    (H : (Fin 4 → Fin n) → Set (T.V → Bool))
    (hη : 0 < η) (hC : 0 < C) (hn : (n : ℝ)*η ≤ 2) (hn' : 0 < n)
    (hsmall : 8*C*η^u ≤ b/2) (hq : 0 < q)
    (hA : b * P A ≤ P E) (hsub : E ⊆ (⋃ i, H i) ∪ (⋃ i, ⋃ k, G i k))
    (hG : ∀ i k, P (G i k) ≤ C * η^(1+u) * P A)
    (hH : ∀ i, q * P (H i) ≤ P D) :
    (q * (b/2) / (n : ℝ)^4) * P A ≤ P D := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hg := conflict_union G hη hC hn hsmall hG
  have hh := finite_union H (fun i => (le_div_iff₀ hq).mpr
    (show P (H i) * q ≤ P D by rw [mul_comm]; exact hH i))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hh
  push_cast at hh
  have hl := ((hA.trans (measureReal_mono hsub)).trans
    (measureReal_union_le _ _)).trans (add_le_add hh hg)
  have hl' : b/2 * P A ≤ (n:ℝ)^4 * (P D/q) := by linarith
  rw [← mul_div_assoc] at hl'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (P D)]
  exact (by linarith only [(le_div_iff₀ hq).mp hl'])

/-- Compare the actual ordered events at the two scales without
asserting order after an outer cut. -/
theorem smaller_annulus {s : ℝ} (h : OuterJoin T s K) (hs : s ≤ r/8)
    (hR : 256*r ≤ R) (x : ℂ) :
    P (armEvent T word4Alt x r R) ≤ K^2 * P (armEvent T word4Alt x (r/8) (R/8)) := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  have hd := T.dMax_pos
  have hr : 0 < r := by linarith [h.1]
  let A := armEvent T word4Alt x
  have h₁ : A r R ⊆ Annular.block x A (4 * (r / 4)) (R / 8) :=
    Annular.subset_block (by linarith) (by linarith)
  have h₂ : A (r / 4) (R / 8) ⊆ Annular.block x A (4 * (r / 8)) (R / 8) :=
    Annular.subset_block (by linarith) le_rfl
  have hg := h.2.2 x
  have hh := hg.shorten_inner h.1 (by linarith : s ≤ r / 4)
    (by linarith : 2 * (r / 4) ≤ R / 8)
  have hl := hg.shorten_inner h.1 hs (by linarith : 2 * (r / 8) ≤ R / 8)
  rw [sq, mul_assoc]
  exact ((measureReal_mono h₁).trans hh).trans
    (mul_le_mul_of_nonneg_left ((measureReal_mono h₂).trans hl) (zero_le_one.trans h.2.1))

end PercolationRSW.Garban.Grid.Ports
