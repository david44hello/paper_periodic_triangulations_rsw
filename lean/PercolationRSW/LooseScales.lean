-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Choosing the corner and flat-side scales in the Garban grid -/

namespace PercolationRSW.Garban.Grid

@[simp] theorem side_power {δ t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    3 * δ * r / (t * r / 2) = 6 * δ / t := by
  field_simp
  ring

@[simp] theorem corner_power {t r : ℝ} (hr : 0 < r) :
    2 * t * r / (r / 4) = 8 * t := by
  field_simp
  ring

private theorem small_scaled_power {c A D u : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hD : 0 < D) (hu : 0 < u) :
    ∃ x : ℝ, 0 < x ∧ x < u ∧ A * (D * x) ^ c ≤ 1 / 8 := by
  have hv : 0 < (1 / 8 : ℝ) / A := by positivity
  obtain ⟨x, hx, h⟩ := exists_between (lt_min hu (div_pos (Real.rpow_pos_of_pos hv c⁻¹) hD))
  obtain ⟨hxu, hxv⟩ := lt_min_iff.mp h
  refine ⟨x, hx, hxu, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hA, ← Real.le_rpow_inv_iff_of_pos (mul_pos hD hx).le hv.le hc,
    mul_comm]
  exact (le_div_iff₀ hD).mp hxv.le

/-- First bound the four corner tests by choosing `t`. With `t` fixed, the factor
`1 / δ` counting flat-side tests leaves a power `δ ^ c` in their total cost. -/
theorem choose_loose {c C B K : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (hK : 0 < K) :
    ∃ t δ : ℝ, 0 < t ∧ t ≤ 1 / 9 ∧ 0 < δ ∧ δ < (2 : ℝ) ^ (-(13 : ℤ)) ∧ 48 * δ ≤ t ∧
      (4 * C * (8 * t) ^ c + 4 * B * (6 * δ / t) ^ (1 + c) / δ) * K ≤ 1 / 4 := by
  obtain ⟨t, ht, ht9, hcorner⟩ :=
    small_scaled_power (A := 4 * C * K) (D := 8) (u := 1 / 9) hc
      (by positivity) (by positivity) (by positivity)
  obtain ⟨δ, hδ, hsmall, hside⟩ :=
    small_scaled_power (A := 4 * B * (6 / t) * K) (D := 6 / t)
      (u := min ((2 : ℝ) ^ (-(13 : ℤ))) (t / 48)) hc
      (by positivity) (by positivity) (by positivity)
  obtain ⟨hδ13, hδt⟩ := lt_min_iff.mp hsmall
  refine ⟨t, δ, ht, ht9.le, hδ, hδ13, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 48)).mp hδt.le
  calc
    _ = 4 * C * K * (8 * t) ^ c + 4 * B * (6 / t) * K * (6 / t * δ) ^ c := by
      rw [show 6 * δ / t = 6 / t * δ by ring, Real.rpow_add (by positivity), Real.rpow_one]
      field_simp
    _ ≤ 1 / 8 + 1 / 8 := add_le_add hcorner hside
    _ = 1 / 4 := by norm_num

end PercolationRSW.Garban.Grid
