-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Lemma 2.5: Complex Triangle Area Identity and Microscopic Density Identity

Lemma 2.5 concerns a positively oriented triangle `t` with vertices `v : Fin 3 → ℂ`.
1. `‖p_t‖^2 - ‖q_t‖^2 = (4 / √3) * Area(t) > 0`,
2. `‖p_t‖ + ‖q_t‖ ≤ 2 * diam(t)`,
3. `‖p_t‖^2 + ‖q_t‖^2 ≤ 4 * diam(t)^2`,
4. `d_{t,j} = p_t ω^j + q_t ω^{-j}` for all `j : Fin 3`,
These imply the periodic density identity `A_p - A_q = √3` (eq. (2.11)).
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate

lemma omega3_re : omega3.re = -(1 / 2 : ℝ) := rfl
lemma omega3_im : omega3.im = Real.sqrt 3 / 2 := rfl

lemma omega3_normSq : Complex.normSq omega3 = 1 := by
  rw [Complex.normSq_apply, omega3_re, omega3_im]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma omega3_norm : ‖omega3‖ = 1 := by
  have h := omega3_normSq
  rw [Complex.normSq_eq_norm_sq] at h
  have hn : 0 ≤ ‖omega3‖ := norm_nonneg _
  nlinarith

lemma omega3_conj_norm : ‖starRingEnd ℂ omega3‖ = 1 := by
  rw [Complex.norm_conj]
  exact omega3_norm

lemma omega3_sq : omega3 ^ 2 = starRingEnd ℂ omega3 := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.conj_re, omega3_re, omega3_im]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · simp only [sq, Complex.mul_im, Complex.conj_im, omega3_re, omega3_im]
    ring

lemma omega3_cube : omega3 ^ 3 = 1 := by
  have hsq := omega3_sq
  calc omega3 ^ 3 = omega3 ^ 2 * omega3 := by ring
    _ = starRingEnd ℂ omega3 * omega3 := by rw [hsq]
    _ = (Complex.normSq omega3 : ℂ) := by rw [mul_comm, Complex.mul_conj]
    _ = 1 := by rw [omega3_normSq]; norm_num

lemma one_add_omega3_add_sq : 1 + omega3 + starRingEnd ℂ omega3 = 0 := by
  apply Complex.ext
  · simp [omega3_re]; ring
  · simp [omega3_im]

lemma clockwiseSide_sum (v : Fin 3 → ℂ) :
    clockwiseSide v 0 + clockwiseSide v 1 + clockwiseSide v 2 = 0 := by
  simp only [clockwiseSide]
  change (v 1 - v 2) + (v 2 - v 0) + (v 0 - v 1) = 0
  ring

/-- Fourier reconstruction `d_{t,j} = p_t ω^j + q_t ω^{-j}` for every `j : Fin 3`. -/
theorem clockwiseSide_eq_fourier (v : Fin 3 → ℂ) (j : Fin 3) :
    clockwiseSide v j = pCoeff v * omega3 ^ (j.val : ℕ) +
      qCoeff v * (starRingEnd ℂ omega3) ^ (j.val : ℕ) := by
  have hsum := clockwiseSide_sum v
  have h1 := one_add_omega3_add_sq
  have hsq := omega3_sq
  have hmul : omega3 * starRingEnd ℂ omega3 = 1 := by
    rw [Complex.mul_conj, omega3_normSq]; norm_num
  have hcsq : (starRingEnd ℂ omega3) ^ 2 = omega3 := by
    calc (starRingEnd ℂ omega3) ^ 2 = starRingEnd ℂ (omega3 ^ 2) := by rw [map_pow]
      _ = starRingEnd ℂ (starRingEnd ℂ omega3) := by rw [hsq]
      _ = omega3 := Complex.conj_conj omega3
  have hcmul : starRingEnd ℂ omega3 * omega3 = 1 := by rw [mul_comm]; exact hmul
  fin_cases j
  · simp only [Fin.zero_eta, pow_zero, mul_one, pCoeff, qCoeff]
    linear_combination (1 / 3 : ℂ) * hsum - (1 / 3 : ℂ) * (clockwiseSide v 1 + clockwiseSide v 2) * h1
  · simp only [Fin.mk_one, pow_one, pCoeff, qCoeff]
    have hRHS :
        1 / 3 * (clockwiseSide v 0 + clockwiseSide v 1 * starRingEnd ℂ omega3 +
          clockwiseSide v 2 * omega3) * omega3 +
        1 / 3 * (clockwiseSide v 0 + clockwiseSide v 1 * omega3 +
          clockwiseSide v 2 * starRingEnd ℂ omega3) * starRingEnd ℂ omega3 =
        (1 / 3 : ℂ) * clockwiseSide v 0 * (omega3 + starRingEnd ℂ omega3) +
        (1 / 3 : ℂ) * clockwiseSide v 1 * (starRingEnd ℂ omega3 * omega3 + omega3 * starRingEnd ℂ omega3) +
        (1 / 3 : ℂ) * clockwiseSide v 2 * (omega3 ^ 2 + (starRingEnd ℂ omega3) ^ 2) := by ring
    rw [hRHS, hcmul, hmul, hsq, hcsq]
    linear_combination (1 / 3 : ℂ) * hsum - (1 / 3 : ℂ) * (clockwiseSide v 0 + clockwiseSide v 2) * h1
  · simp only [Fin.reduceFinMk, hsq, hcsq, pCoeff, qCoeff]
    have hRHS :
        1 / 3 * (clockwiseSide v 0 + clockwiseSide v 1 * starRingEnd ℂ omega3 +
          clockwiseSide v 2 * omega3) * starRingEnd ℂ omega3 +
        1 / 3 * (clockwiseSide v 0 + clockwiseSide v 1 * omega3 +
          clockwiseSide v 2 * starRingEnd ℂ omega3) * omega3 =
        (1 / 3 : ℂ) * clockwiseSide v 0 * (starRingEnd ℂ omega3 + omega3) +
        (1 / 3 : ℂ) * clockwiseSide v 1 * ((starRingEnd ℂ omega3) ^ 2 + omega3 ^ 2) +
        (1 / 3 : ℂ) * clockwiseSide v 2 * (omega3 * starRingEnd ℂ omega3 + starRingEnd ℂ omega3 * omega3) := by
      ring
    rw [hRHS, hcmul, hmul, hsq, hcsq]
    linear_combination (1 / 3 : ℂ) * hsum - (1 / 3 : ℂ) * (clockwiseSide v 0 + clockwiseSide v 1) * h1

/-- **Lemma 2.5 (`lem:triangle-area`), exact complex identity**:
`‖p_t‖^2 - ‖q_t‖^2 = (4 / √3) * signedArea(t)` for every triangle `v : Fin 3 → ℂ`. -/
theorem norm_pCoeff_sq_sub_norm_qCoeff_sq (v : Fin 3 → ℂ) :
    ‖pCoeff v‖ ^ 2 - ‖qCoeff v‖ ^ 2 = (4 / Real.sqrt 3) * triSignedArea v := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt hpos3
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, pCoeff, qCoeff, clockwiseSide, triSignedArea,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    omega3_re, omega3_im]
  change (((1 / 3 : ℂ).re * _ - (1 / 3 : ℂ).im * _) * ((1 / 3 : ℂ).re * _ - (1 / 3 : ℂ).im * _) +
      ((1 / 3 : ℂ).re * _ + (1 / 3 : ℂ).im * _) * ((1 / 3 : ℂ).re * _ + (1 / 3 : ℂ).im * _)) -
    (((1 / 3 : ℂ).re * _ - (1 / 3 : ℂ).im * _) * ((1 / 3 : ℂ).re * _ - (1 / 3 : ℂ).im * _) +
      ((1 / 3 : ℂ).re * _ + (1 / 3 : ℂ).im * _) * ((1 / 3 : ℂ).re * _ + (1 / 3 : ℂ).im * _)) = _
  have hre : (1 / 3 : ℂ).re = 1 / 3 := by norm_num
  have him : (1 / 3 : ℂ).im = 0 := by norm_num
  rw [hre, him]
  have hfin01 : ((0 : Fin 3) + 1) = 1 := rfl
  have hfin02 : ((0 : Fin 3) + 2) = 2 := rfl
  have hfin11 : ((1 : Fin 3) + 1) = 2 := rfl
  have hfin12 : ((1 : Fin 3) + 2) = 0 := rfl
  have hfin21 : ((2 : Fin 3) + 1) = 0 := rfl
  have hfin22 : ((2 : Fin 3) + 2) = 1 := rfl
  rw [hfin01, hfin02, hfin11, hfin12, hfin21, hfin22]
  field_simp [hne3]
  nlinarith [hsq3]

/-- **Lemma 2.5 (`lem:triangle-area`), positive-area form**:
if `triSignedArea v > 0`, then `‖p_t‖^2 - ‖q_t‖^2 = (4 / √3) * triArea v > 0`. -/
theorem triangle_area_identity {v : Fin 3 → ℂ} (hpos : 0 < triSignedArea v) :
    ‖pCoeff v‖ ^ 2 - ‖qCoeff v‖ ^ 2 = (4 / Real.sqrt 3) * triArea v ∧
      0 < ‖pCoeff v‖ ^ 2 - ‖qCoeff v‖ ^ 2 := by
  have harea : triArea v = triSignedArea v := abs_of_pos hpos
  rw [harea, norm_pCoeff_sq_sub_norm_qCoeff_sq]
  refine ⟨rfl, ?_⟩
  positivity

/-- Each clockwise side length is bounded by `triDiam v`. -/
lemma norm_clockwiseSide_le_triDiam (v : Fin 3 → ℂ) (j : Fin 3) :
    ‖clockwiseSide v j‖ ≤ triDiam v := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma norm_pCoeff_le_triDiam (v : Fin 3 → ℂ) : ‖pCoeff v‖ ≤ triDiam v := by
  unfold pCoeff
  rw [norm_mul]
  have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  rw [h13]
  have htri := norm_add_le (clockwiseSide v 0 + clockwiseSide v 1 * starRingEnd ℂ omega3)
    (clockwiseSide v 2 * omega3)
  have htri2 := norm_add_le (clockwiseSide v 0) (clockwiseSide v 1 * starRingEnd ℂ omega3)
  rw [norm_mul, omega3_conj_norm, mul_one] at htri2
  rw [norm_mul, omega3_norm, mul_one] at htri
  have h0 := norm_clockwiseSide_le_triDiam v 0
  have h1 := norm_clockwiseSide_le_triDiam v 1
  have h2 := norm_clockwiseSide_le_triDiam v 2
  linarith

lemma norm_qCoeff_le_triDiam (v : Fin 3 → ℂ) : ‖qCoeff v‖ ≤ triDiam v := by
  unfold qCoeff
  rw [norm_mul]
  have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  rw [h13]
  have htri := norm_add_le (clockwiseSide v 0 + clockwiseSide v 1 * omega3)
    (clockwiseSide v 2 * starRingEnd ℂ omega3)
  have htri2 := norm_add_le (clockwiseSide v 0) (clockwiseSide v 1 * omega3)
  rw [norm_mul, omega3_norm, mul_one] at htri2
  rw [norm_mul, omega3_conj_norm, mul_one] at htri
  have h0 := norm_clockwiseSide_le_triDiam v 0
  have h1 := norm_clockwiseSide_le_triDiam v 1
  have h2 := norm_clockwiseSide_le_triDiam v 2
  linarith

/-- **Lemma 2.5 (`lem:triangle-area`), diameter bound**:
`‖p_t‖ + ‖q_t‖ ≤ 2 * diam(t)`. -/
theorem norm_pCoeff_add_norm_qCoeff_le (v : Fin 3 → ℂ) :
    ‖pCoeff v‖ + ‖qCoeff v‖ ≤ 2 * triDiam v := by
  linarith [norm_pCoeff_le_triDiam v, norm_qCoeff_le_triDiam v]

/-- Immediate squared-norm bound used in Lemma 2.12: `‖p_t‖^2 + ‖q_t‖^2 ≤ 4 * diam(t)^2`. -/
theorem norm_pCoeff_sq_add_norm_qCoeff_sq_le (v : Fin 3 → ℂ) :
    ‖pCoeff v‖ ^ 2 + ‖qCoeff v‖ ^ 2 ≤ 4 * triDiam v ^ 2 := by
  have hp := norm_pCoeff_le_triDiam v
  have hq := norm_qCoeff_le_triDiam v
  have hp0 : 0 ≤ ‖pCoeff v‖ := norm_nonneg _
  have hq0 : 0 ≤ ‖qCoeff v‖ := norm_nonneg _
  have hd0 : 0 ≤ triDiam v := le_trans hp0 hp
  nlinarith

/-- Positivity of fundamental-domain area `|ℂ/Λ| > 0`. -/
theorem PeriodicTriangulation.fundArea_pos (T : PeriodicTriangulation) : 0 < T.fundArea := by
  unfold PeriodicTriangulation.fundArea
  apply Finset.sum_pos
  · intro t _
    have h := T.tri_pos_area t
    unfold triArea
    exact abs_pos.mpr (ne_of_gt h)
  · exact T.fundFaces_nonempty

/-- **Section 2.3 density identity**: `A_p - A_q = √3` identically for every periodic planar
triangulation `T`. -/
theorem PeriodicTriangulation.Ap_sub_Aq (T : PeriodicTriangulation) :
    T.Ap - T.Aq = Real.sqrt 3 := by
  unfold PeriodicTriangulation.Ap PeriodicTriangulation.Aq
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : ∑ t ∈ T.fundFaces,
      (‖pCoeff (T.triPos t)‖ ^ 2 - ‖qCoeff (T.triPos t)‖ ^ 2) =
      (4 / Real.sqrt 3) * T.fundArea := by
    rw [PeriodicTriangulation.fundArea, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (triangle_area_identity (T.tri_pos_area t)).1
  rw [hsum]
  have hA : T.fundArea ≠ 0 := ne_of_gt T.fundArea_pos
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hA, h3]
  nlinarith

end PercolationRSW
