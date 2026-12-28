-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.QuadRays
public import PercolationRSW.ArmRecoding
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Ordering the four exterior continuations

Beyond a large circle the left and right exits are confined to a thin
horizontal strip, and conversely for the vertical exits. Reference rays
at the same distances and along the coordinate axes certify cyclic order.
-/

namespace PercolationRSW.Garban.Grid.QuadDisk

open Real (pi)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {v : T.V} {x z : ℂ} {R r : ℝ}

def direction : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem direction_gap (b : Fin 4 → ℂ) (hb : ∀ i, 0 < ‖b i‖) :
    ArmRecoding.Spaced 1 (fun i => (‖b i‖ : ℂ) * direction i) := by
  have he (i : Fin 4) : posAngle ((‖b i‖ : ℂ) * direction i) = (i.val : ℝ) * (pi/2) := by
    unfold posAngle
    rw [Complex.arg_ofReal_mul (hb i)]
    fin_cases i <;> norm_num [direction, Complex.arg_I, Complex.arg_neg_I,
      Complex.arg_neg_one, Real.pi_pos, Real.pi_pos.le] <;>
      (try split_ifs) <;> linarith [Real.pi_gt_three]
  intro i j hij
  simp only [he]
  have hj : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have hh : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  have h₁ := mul_le_mul_of_nonneg_right hj Real.pi_pos.le
  have h₂ := mul_le_mul_of_nonneg_right hh Real.pi_pos.le
  have h₃ : 0 ≤ (i.val : ℝ) * pi := by positivity
  constructor <;> linarith [Real.pi_gt_three]

private lemma axis_bound {w : ℂ} (hz : 16*R ≤ ‖z‖)
    (hx : w.re = ‖z‖) (hy : w.im = 0) (h : |z.im| ≤ R) (hp : 0 < z.re) :
    ‖w - z‖ ≤ 1 * ‖z‖ / 8 := by
  have h₁ := Complex.norm_le_abs_re_add_abs_im (w-z)
  rw [Complex.sub_re, Complex.sub_im, hx, hy, zero_sub, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (Complex.re_le_norm z))] at h₁
  have h₂ := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hp] at h₂
  linarith

private lemma close_axis {i : Fin 4} (hz : 16*R ≤ ‖z‖)
    (h : (![0 < z.re ∧ |z.im| ≤ R, 0 < z.im ∧ |z.re| ≤ R,
      z.re < 0 ∧ |z.im| ≤ R, z.im < 0 ∧ |z.re| ≤ R] : Fin 4 → Prop) i) :
    ‖(‖z‖ : ℂ) * direction i - z‖ ≤ 1 * ‖z‖ / 8 := by
  fin_cases i
  · exact axis_bound hz (by simp [direction]) (by simp [direction]) h.2 h.1
  · have hu := Complex.norm_le_abs_re_add_abs_im ((‖z‖ : ℂ)*Complex.I - z)
    have hp : 0 < z.im := h.1
    have ht : |z.re| ≤ R := h.2
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hp] at hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_sub, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (Complex.im_le_norm z))] at hu
    change ‖(‖z‖ : ℂ) * Complex.I - z‖ ≤ _
    linarith
  · have hu := Complex.norm_le_abs_re_add_abs_im (-(‖z‖ : ℂ) - z)
    have hp : z.re < 0 := h.1
    have ht : |z.im| ≤ R := h.2
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_neg hp] at hn
    have hh := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_sub, abs_neg] at hu
    rw [abs_of_nonpos (show -‖z‖ - z.re ≤ 0 by linarith)] at hu
    change ‖(‖z‖ : ℂ) * (-1) - z‖ ≤ _
    rw [mul_neg_one]
    linarith
  · have hu := Complex.norm_le_abs_re_add_abs_im (-((‖z‖ : ℂ)*Complex.I) - z)
    have hp : z.im < 0 := h.1
    have ht : |z.re| ≤ R := h.2
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_neg hp] at hn
    have hh := (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      zero_sub, abs_neg] at hu
    rw [abs_of_nonpos (show -‖z‖ - z.im ≤ 0 by linarith)] at hu
    change ‖(‖z‖ : ℂ) * (-Complex.I) - z‖ ≤ _
    rw [mul_neg]
    linarith

theorem center_small (hr : 0 < r) (hR : 0 ≤ R) (j : Fin (size r R)) :
    |(center r R j).re| ≤ R/6 ∧ |(center r R j).im| ≤ R/6 :=
  by
    let ij : Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm j
    rw [abs_le, abs_le, ← neg_div]
    exact ⟨coord_bounds hr hR ij.1, coord_bounds hr hR ij.2⟩

theorem outlet_order (hR : 20 * T.dMax ≤ R) (hx : |x.re| ≤ R/6) (hy : |x.im| ≤ R/6)
    {v : Fin 4 → T.V} (hv : ∀ i, outlet T (R/2) i (v i))
    (hfar : ∀ i, 16*R ≤ ‖T.pos (v i) - x‖) :
    ∃ k : Fin 4, StrictMono fun i : Fin 4 => posAngle (T.pos (v (i+k)) - x) := by
  let b (i : Fin 4) := T.pos (v (i+2)) - x
  have hd := T.dMax_pos
  have hb (i) : 0 < ‖b i‖ := (show 0 < 16*R by linarith).trans_le (hfar _)
  have hnear (i : Fin 4) : ‖(‖b i‖ : ℂ) * direction i - b i‖ ≤ 1 * ‖b i‖ / 8 := by
    apply close_axis (hfar _)
    rw [abs_le] at hx hy
    fin_cases i
    · have h : lateral T (R/2) 1 (v (0+2)) := hv (0+2)
      change 0 < (T.pos (v (0+2)) - x).re ∧ |(T.pos (v (0+2)) - x).im| ≤ R
      rw [Complex.sub_re, Complex.sub_im, abs_le]
      exact ⟨by linarith [h.1], by constructor <;> linarith [(abs_le.mp h.2).1, (abs_le.mp h.2).2]⟩
    · have h := axial_far (show axial T (R/2) 1 (v (1+2)) from hv (1+2))
      change 0 < (T.pos (v (1+2)) - x).im ∧ |(T.pos (v (1+2)) - x).re| ≤ R
      rw [Complex.sub_im, Complex.sub_re, abs_le]
      exact ⟨by linarith [h.1], by constructor <;> linarith [(abs_le.mp h.2).1, (abs_le.mp h.2).2]⟩
    · have h : lateral T (R/2) (-1) (v (2+2)) := hv (2+2)
      change (T.pos (v (2+2)) - x).re < 0 ∧ |(T.pos (v (2+2)) - x).im| ≤ R
      rw [Complex.sub_re, Complex.sub_im, abs_le]
      exact ⟨by linarith [h.1], by constructor <;> linarith [(abs_le.mp h.2).1, (abs_le.mp h.2).2]⟩
    · have h := axial_far (show axial T (R/2) (-1) (v (3+2)) from hv (3+2))
      change (T.pos (v (3+2)) - x).im < 0 ∧ |(T.pos (v (3+2)) - x).re| ≤ R
      rw [Complex.sub_im, Complex.sub_re, abs_le]
      exact ⟨by linarith [h.1], by constructor <;> linarith [(abs_le.mp h.2).1, (abs_le.mp h.2).2]⟩
  obtain ⟨k, hk⟩ := ArmRecoding.cyclic_of_close zero_lt_one le_rfl (direction_gap b hb) hb hnear
  exact ⟨k + 2, by simpa only [b, add_assoc] using hk⟩

end
end PercolationRSW.Garban.Grid.QuadDisk
