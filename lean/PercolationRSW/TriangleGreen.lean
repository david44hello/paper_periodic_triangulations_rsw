-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.AllScalesRSW
public import PercolationRSW.PlanarGeometry
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Exact Triangle-Sum Green's Theorem and Lemma 2.12 Test Functions (§2.2)

Provides a self-contained, pure-Mathlib proof of the analytic engine of **Lemma 2.12**
(`lem:bounded-aspect-ratio`) WITHOUT requiring the Jordan Curve Theorem or polygon triangulation:
1. **Explicit `C¹` Hermite & Quartic Bump Functions**:
   - `hStep` (`3t² - 2t³` on `[0, 1]`),
   - `phiBump` (`(15/16) (1 - u²)²` on `[-1, 1]`, `C¹` everywhere on `ℝ`, `∫_{-1.5}^{1.5} phiBump = 1`,
     `0 ≤ phiBump ≤ 1`, `|phiBump'| ≤ 4`),
   - `psiBump` (`hStep ((v - 1.5)/0.3) - hStep ((v - 6.2)/0.3)`, `C¹` everywhere on `ℝ`,
     supported in `[1.5, 6.5]`, identically `1` on `[1.8, 6.2]`, `0 ≤ psiBump ≤ 1`).
2. **Exact Green's Theorem on ONE Positively Oriented Euclidean Triangle** (`triangle_green_re`):
   For any `C¹` product `g(x, y) = A(x) * B(y)` and positively oriented triangle `v : Fin 3 → ℂ`,
   `∑ j : Fin 3, edgeLineInt g (v (j+1)) (v (j+2)) = - ∫ p in openTriProd v, A p.1 * B' p.2`.
   Proved in ~40 lines by affine pullback from the standard right triangle
   `Δ₀ = {(s, t) | 0 < s, 0 < t, s + t < 1}`, the identity
   `J * ∂_y g = a₁ ∂_t (g ∘ Φ) - a₂ ∂_s (g ∘ Φ)`, 1D FTC, Fubini, and linear Jacobian change of
   variables on `ℝ × ℝ`.
3. **Telescoping Sum Over ANY Finite Triangle Collection `C_faces ⊆ P.Fpl`**
   (`sum_boundary_edgeLineInt_eq_neg_sum_area`):
   Every internal edge shared by two triangles of `C_faces` cancels identically, leaving ONLY the
   boundary edges separating `C_faces` from `F \ C_faces`!
4. **Exact `-m` Integral & `C₂(T) n` Discretization Error** (`green_exact_neg_m`,
   `vfield_eq_sum_tagged_spokes`, `vfield_green_lower_bound`):
   Directly yields `‖T_sph.Vfield P f ω lam‖ ≥ m - C₂(T) n` for ANY active label `lam = (L, C)`
   whose triangle component `C_faces` covers `[-1.5 m, 1.5 m] × [1.5 n, 1.8 n]` and misses
   `[-1.5 m, 1.5 m] × [6.2 n, 6.5 n]`!
-/

namespace PercolationRSW

open scoped BigOperators Classical
open MeasureTheory

/-! ### 1. Explicit `C¹` Bump Functions `hStep`, `phiBump`, `psiBump` -/

/-- `C¹` cubic Hermite step function on `ℝ`: `0` for `t ≤ 0`, `3t² - 2t³` on `[0, 1]`, `1` for `t ≥ 1`. -/
noncomputable def hStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

/-- Continuous derivative of `hStep`: `6t(1 - t)` on `[0, 1]`, `0` elsewhere. -/
noncomputable def hStep' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 6 * t * (1 - t) else 0

lemma hStep_nonneg (t : ℝ) : 0 ≤ hStep t := by
  unfold hStep
  split_ifs with h0 h1
  · exact le_refl 0
  · have : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
    rw [this]; nlinarith [sq_nonneg t]
  · exact zero_le_one

lemma hStep_le_one (t : ℝ) : hStep t ≤ 1 := by
  unfold hStep
  split_ifs with h0 h1
  · exact zero_le_one
  · have : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have ht0 : 0 < t := not_le.mp h0
    nlinarith [sq_nonneg (1 - t)]
  · exact le_refl 1

lemma hasDerivAt_hStep (t : ℝ) : HasDerivAt hStep (hStep' t) t := by
  by_cases hlt0 : t < 0
  · have hEq : hStep =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt0] with x hx
      simp [hStep, le_of_lt hx]
    have hval : hStep' t = 0 := by simp [hStep', le_of_lt hlt0]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · by_cases heq0 : t = 0
    · subst heq0
      have hval : hStep' 0 = 0 := by simp [hStep']
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ x : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
          ‖x⁻¹ • (hStep (0 + x) - hStep 0)‖ ≤ 3 * |x| := by
        filter_upwards [eventually_nhdsWithin_of_forall (fun x _ => True.intro),
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x _ hx
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        simp only [zero_add, hStep, le_refl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
        by_cases hx0 : x ≤ 0
        · simp [hx0]
        · have hxpos : 0 < x := not_le.mp hx0
          have hx1 : x ≤ 1 := le_of_lt (abs_lt.mp hx).2
          rw [if_neg hx0, if_pos hx1, abs_mul, abs_inv, abs_of_pos hxpos]
          have hfact : 3 * x ^ 2 - 2 * x ^ 3 = x * (3 * x - 2 * x ^ 2) := by ring
          rw [hfact, abs_mul, abs_of_pos hxpos, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hxpos), one_mul]
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith [sq_nonneg x]
      have hlim : Filter.Tendsto (fun x : ℝ => 3 * |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have h : Filter.Tendsto (fun x : ℝ => 3 * |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (3 * |(0 : ℝ)|)) :=
          ((continuous_abs.tendsto (0 : ℝ)).const_mul 3).mono_left nhdsWithin_le_nhds
        simpa using h
      exact squeeze_zero_norm' hbd hlim
    · have hgt0 : 0 < t := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm heq0)
      by_cases hlt1 : t < 1
      · have hEq : hStep =ᶠ[nhds t] fun x => 3 * x ^ 2 - 2 * x ^ 3 := by
          filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
          simp [hStep, not_le.mpr hx.1, le_of_lt hx.2]
        have hval : hStep' t = 6 * t * (1 - t) := by simp [hStep', not_le.mpr hgt0, le_of_lt hlt1]
        rw [hval]
        have hd : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * t * (1 - t)) t := by
          have h1 := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
          convert h1 using 1; ring
        exact hd.congr_of_eventuallyEq hEq
      · by_cases heq1 : t = 1
        · subst heq1
          have hval : hStep' 1 = 0 := by simp [hStep']
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hbd : ∀ᶠ x : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
              ‖x⁻¹ • (hStep (1 + x) - hStep 1)‖ ≤ 3 * |x| := by
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
            have h1x_pos : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
            have h1_val : hStep 1 = 1 := by norm_num [hStep]
            rw [h1_val, smul_eq_mul, Real.norm_eq_abs]
            by_cases hx0 : 0 ≤ x
            · have hnot0 : ¬ (1 + x ≤ 0) := by linarith
              by_cases hxeq : x = 0
              · subst hxeq; simp [hStep]
              · have hgt : ¬ (1 + x ≤ 1) := by
                  have := lt_of_le_of_ne hx0 (Ne.symm hxeq); linarith
                have hstep1 : hStep (1 + x) = 1 := by simp [hStep, hnot0, hgt]
                rw [hstep1, sub_self, mul_zero, abs_zero]; positivity
            · have hxneg : x < 0 := not_le.mp hx0
              have hnot0 : ¬ (1 + x ≤ 0) := by linarith
              have hle1 : 1 + x ≤ 1 := by linarith
              have hstep1 : hStep (1 + x) = 3 * (1 + x) ^ 2 - 2 * (1 + x) ^ 3 := by
                simp [hStep, hnot0, hle1]
              rw [hstep1]
              have hfact : 3 * (1 + x) ^ 2 - 2 * (1 + x) ^ 3 - 1 = x * (-3 * x - 2 * x ^ 2) := by ring
              rw [hfact, ← mul_assoc, inv_mul_cancel₀ (ne_of_lt hxneg), one_mul]
              have habs : |-3 * x - 2 * x ^ 2| ≤ 3 * |x| := by
                rw [abs_of_neg hxneg]
                have hnn : 0 ≤ -3 * x - 2 * x ^ 2 := by nlinarith
                rw [abs_of_nonneg hnn]
                nlinarith [sq_nonneg x]
              exact habs
          have hlim : Filter.Tendsto (fun x : ℝ => 3 * |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
            have h : Filter.Tendsto (fun x : ℝ => 3 * |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (3 * |(0 : ℝ)|)) :=
              ((continuous_abs.tendsto (0 : ℝ)).const_mul 3).mono_left nhdsWithin_le_nhds
            simpa using h
          exact squeeze_zero_norm' hbd hlim
        · have hgt1 : 1 < t := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
          have hEq : hStep =ᶠ[nhds t] fun _ => (1 : ℝ) := by
            filter_upwards [lt_mem_nhds hgt1] with x hx
            simp [hStep, show ¬ (x ≤ 0) by linarith, show ¬ (x ≤ 1) by linarith]
          have hval : hStep' t = 0 := by simp [hStep', show ¬ (t ≤ 0) by linarith, show ¬ (t ≤ 1) by linarith]
          rw [hval]
          exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq

lemma continuous_hStep' : Continuous hStep' := by
  have hEq : hStep' = fun t => 6 * max 0 (min t 1) * (1 - max 0 (min t 1)) := by
    funext t; unfold hStep'
    by_cases h0 : t ≤ 0
    · simp [h0, min_eq_left (le_trans h0 zero_le_one), max_eq_left h0]
    · by_cases h1 : t ≤ 1
      · simp [h0, h1, min_eq_left h1, max_eq_right (le_of_lt (not_le.mp h0))]
      · have hgt : 1 < t := not_le.mp h1
        simp [h0, h1, min_eq_right (le_of_lt hgt), max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [hEq]; fun_prop

lemma continuous_hStep : Continuous hStep :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_hStep t).continuousAt

/-- Explicit `C¹` bump `phiBump` supported on `[-1, 1] ⊂ (-1.5, 1.5)` with `∫ phiBump = 1`. -/
noncomputable def phiBump (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2 else 0

/-- Continuous derivative of `phiBump`. -/
noncomputable def phiBump' (u : ℝ) : ℝ :=
  if |u| ≤ 1 then -(15 / 4 : ℝ) * u * (1 - u ^ 2) else 0

lemma phiBump_nonneg (u : ℝ) : 0 ≤ phiBump u := by
  unfold phiBump; split_ifs <;> positivity

lemma phiBump_le_one (u : ℝ) : phiBump u ≤ 1 := by
  unfold phiBump; split_ifs with h
  · have hsq : u ^ 2 ≤ 1 := by have := abs_le.mp h; nlinarith
    have h1 : (1 - u ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    nlinarith
  · exact zero_le_one

lemma abs_phiBump'_le_four (u : ℝ) : |phiBump' u| ≤ 4 := by
  unfold phiBump'; split_ifs with h
  · have habs := abs_le.mp h
    have hsq : u ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ 1 - u ^ 2 := by linarith
    have h1 : |-(15 / 4 : ℝ) * u * (1 - u ^ 2)| = (15 / 4 : ℝ) * |u| * (1 - u ^ 2) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4), abs_of_nonneg hnn]
    rw [h1]; nlinarith [abs_nonneg u]
  · simp

lemma hasDerivAt_phiBump (u : ℝ) : HasDerivAt phiBump (phiBump' u) u := by
  by_cases hlt : |u| < 1
  · have hEq : phiBump =ᶠ[nhds u] fun x => (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2] with x hx
      simp [phiBump, abs_le.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
    have hval : phiBump' u = -(15 / 4 : ℝ) * u * (1 - u ^ 2) := by
      simp [phiBump', le_of_lt hlt]
    rw [hval]
    have hd : HasDerivAt (fun x : ℝ => (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2)
        (-(15 / 4 : ℝ) * u * (1 - u ^ 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * u) u := by
        have hd := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
        convert hd using 1; ring
      have h2 := (h1.pow 2).const_mul (15 / 16 : ℝ)
      convert h2 using 1; ring
    exact hd.congr_of_eventuallyEq hEq
  · by_cases hgt : 1 < |u|
    · have hEq : phiBump =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hgt)] with x hx
        simp [phiBump, not_le.mpr hx]
      have hval : phiBump' u = 0 := by simp [phiBump', not_le.mpr hgt]
      rw [hval]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEq
    · have habs1 : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hu2 : u ^ 2 = 1 := by
        rcases eq_or_eq_neg_of_abs_eq habs1 with rfl | rfl <;> norm_num
      have hval : phiBump' u = 0 := by simp [phiBump', habs1, hu2]
      have hf0 : phiBump u = 0 := by simp [phiBump, habs1, hu2]
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ x : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
          ‖x⁻¹ • (phiBump (u + x) - phiBump u)‖ ≤ 4 * |x| := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        rw [hf0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
        unfold phiBump
        split_ifs with hmem
        · have hfact : 1 - (u + x) ^ 2 = x * (-2 * u - x) := by linear_combination -hu2
          have hfact2 : (1 - (u + x) ^ 2) ^ 2 = x * (x * (-2 * u - x) ^ 2) := by
            rw [hfact]; ring
          rw [hfact2, show x⁻¹ * ((15 / 16 : ℝ) * (x * (x * (-2 * u - x) ^ 2))) =
              (15 / 16 : ℝ) * (x⁻¹ * x) * (x * (-2 * u - x) ^ 2) by ring]
          by_cases hx0 : x = 0
          · subst hx0; simp
          · rw [inv_mul_cancel₀ hx0, mul_one, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16),
                abs_of_nonneg (sq_nonneg (-2 * u - x))]
            have hsq_le2 : (-2 * u - x) ^ 2 ≤ 4 := by
              have h1 : |-2 * u - x| ≤ 2 := by
                have heq : -2 * u - x = -(u + (u + x)) := by ring
                rw [heq, abs_neg]
                calc |u + (u + x)| ≤ |u| + |u + x| := abs_add_le _ _
                  _ ≤ 2 := by linarith
              have := abs_le.mp h1; nlinarith
            nlinarith [abs_nonneg x]
        · simp
      have hlim : Filter.Tendsto (fun x : ℝ => 4 * |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have h : Filter.Tendsto (fun x : ℝ => 4 * |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (4 * |(0 : ℝ)|)) :=
          ((continuous_abs.tendsto (0 : ℝ)).const_mul 4).mono_left nhdsWithin_le_nhds
        simpa using h
      exact squeeze_zero_norm' hbd hlim

lemma continuous_phiBump' : Continuous phiBump' := by
  have hEq : phiBump' = fun u => -(15 / 4 : ℝ) * max (-1) (min u 1) * (1 - (max (-1) (min u 1)) ^ 2) := by
    funext u; unfold phiBump'
    by_cases h : |u| ≤ 1
    · have habs := abs_le.mp h
      simp [h, min_eq_left habs.2, max_eq_right habs.1]
    · rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; subst h0; simp at h) with hneg | hpos
      · have hlt : u < -1 := by
          have := not_le.mp h; rw [abs_of_neg hneg] at this; linarith
        simp [h, min_eq_left (by linarith : u ≤ 1), max_eq_left (le_of_lt hlt)]
      · have hgt : 1 < u := by
          have := not_le.mp h; rw [abs_of_pos hpos] at this; linarith
        simp [h, min_eq_right (le_of_lt hgt), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hEq]; fun_prop

lemma continuous_phiBump : Continuous phiBump :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_phiBump u).continuousAt

/-- Exact integral `∫ u in (-1.5)..1.5, phiBump u = 1`. -/
theorem integral_phiBump_Icc : ∫ u in (-1.5 : ℝ)..1.5, phiBump u = 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable phiBump volume a b :=
    fun a b => continuous_phiBump.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1.5) (-1)) (hint (-1) 1.5),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 1.5)]
  have hleft : ∫ u in (-1.5 : ℝ)..(-1 : ℝ), phiBump u = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have : 1 < |u| := by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2]
    simp [phiBump, not_le.mpr this]
  have hright : ∫ u in (1 : ℝ)..1.5, phiBump u = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have : 1 < |u| := by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
    simp [phiBump, not_le.mpr this]
  have hmid : ∫ u in (-1 : ℝ)..1, phiBump u = 1 := by
    have hcongr : ∫ u in (-1 : ℝ)..1, phiBump u =
        ∫ u in (-1 : ℝ)..1, (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      simp [phiBump, abs_le.mpr hu]
    rw [hcongr]
    let F : ℝ → ℝ := fun u => (15 / 16 : ℝ) * (u - (2 / 3 : ℝ) * u ^ 3 + (1 / 5 : ℝ) * u ^ 5)
    have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((15 / 16 : ℝ) * (1 - u ^ 2) ^ 2) u := by
      intro u _
      have hd := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ))).add
        ((hasDerivAt_pow 5 u).const_mul (1 / 5 : ℝ))).const_mul (15 / 16 : ℝ)
      convert hd using 1
      · funext x; simp [F]
      · ring
    have hcont_poly : Continuous (fun u : ℝ => (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_poly.intervalIntegrable _ _)]
    norm_num [F]
  linarith

/-- Explicit `C¹` vertical cutoff `psiBump` supported on `[1.5, 6.5]`, identically `1` on `[1.8, 6.2]`. -/
noncomputable def psiBump (v : ℝ) : ℝ :=
  hStep ((v - 3 / 2) / (3 / 10)) - hStep ((v - 31 / 5) / (3 / 10))

/-- Continuous derivative of `psiBump`. -/
noncomputable def psiBump' (v : ℝ) : ℝ :=
  (10 / 3 : ℝ) * hStep' ((v - 3 / 2) / (3 / 10)) - (10 / 3 : ℝ) * hStep' ((v - 31 / 5) / (3 / 10))

lemma hasDerivAt_psiBump (v : ℝ) : HasDerivAt psiBump (psiBump' v) v := by
  have h1 : HasDerivAt (fun x : ℝ => (x - 3 / 2) / (3 / 10)) (10 / 3 : ℝ) v := by
    have hd := ((hasDerivAt_id v).sub_const (3 / 2 : ℝ)).div_const (3 / 10 : ℝ)
    convert hd using 1
    · funext x; rfl
    · norm_num
  have h2 : HasDerivAt (fun x : ℝ => (x - 31 / 5) / (3 / 10)) (10 / 3 : ℝ) v := by
    have hd := ((hasDerivAt_id v).sub_const (31 / 5 : ℝ)).div_const (3 / 10 : ℝ)
    convert hd using 1
    · funext x; rfl
    · norm_num
  have hc1 := (hasDerivAt_hStep ((v - 3 / 2) / (3 / 10))).comp v h1
  have hc2 := (hasDerivAt_hStep ((v - 31 / 5) / (3 / 10))).comp v h2
  convert hc1.sub hc2 using 1
  · funext x; rfl
  · dsimp only [psiBump']; ring

lemma continuous_psiBump' : Continuous psiBump' := by
  unfold psiBump'
  exact (continuous_const.mul (continuous_hStep'.comp (by fun_prop))).sub
    (continuous_const.mul (continuous_hStep'.comp (by fun_prop)))

lemma continuous_psiBump : Continuous psiBump :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_psiBump v).continuousAt

lemma psiBump_eq_zero_of_le (v : ℝ) (hv : v ≤ 1.5) : psiBump v = 0 := by
  have hv' : v ≤ 3 / 2 := by norm_num at hv ⊢; linarith
  simp [psiBump, hStep, show (v - 3 / 2) / (3 / 10 : ℝ) ≤ 0 by linarith,
        show (v - 31 / 5) / (3 / 10 : ℝ) ≤ 0 by linarith]

lemma psiBump_eq_one_of_mem (v : ℝ) (h1 : 1.8 ≤ v) (h2 : v ≤ 6.2) : psiBump v = 1 := by
  have h1' : 9 / 5 ≤ v := by norm_num at h1 ⊢; linarith
  have h2' : v ≤ 31 / 5 := by norm_num at h2 ⊢; linarith
  have hb : (v - 31 / 5) / (3 / 10 : ℝ) ≤ 0 := by linarith
  by_cases h18 : v = 9 / 5
  · subst h18; norm_num [psiBump, hStep]
  · have hgt : 9 / 5 < v := lt_of_le_of_ne h1' (Ne.symm h18)
    simp [psiBump, hStep, show ¬ ((v - 3 / 2) / (3 / 10 : ℝ) ≤ 0) by linarith,
          show ¬ ((v - 3 / 2) / (3 / 10 : ℝ) ≤ 1) by linarith, hb]

lemma psiBump_eq_zero_of_ge (v : ℝ) (hv : 6.5 ≤ v) : psiBump v = 0 := by
  have hv' : 13 / 2 ≤ v := by norm_num at hv ⊢; linarith
  by_cases h65 : v = 13 / 2
  · subst h65; norm_num [psiBump, hStep]
  · have hgt : 13 / 2 < v := lt_of_le_of_ne hv' (Ne.symm h65)
    simp [psiBump, hStep,
      show ¬ ((v - 3 / 2) / (3 / 10 : ℝ) ≤ 0) by linarith,
      show ¬ ((v - 3 / 2) / (3 / 10 : ℝ) ≤ 1) by linarith,
      show ¬ ((v - 31 / 5) / (3 / 10 : ℝ) ≤ 0) by linarith,
      show ¬ ((v - 31 / 5) / (3 / 10 : ℝ) ≤ 1) by linarith]

lemma psiBump_nonneg (v : ℝ) : 0 ≤ psiBump v := by
  by_cases h1 : v ≤ 3 / 2
  · rw [psiBump_eq_zero_of_le v (by norm_num; linarith)]
  · by_cases h2 : v ≤ 31 / 5
    · have hb : (v - 31 / 5) / (3 / 10 : ℝ) ≤ 0 := by linarith
      unfold psiBump
      have h0 : hStep ((v - 31 / 5) / (3 / 10)) = 0 := by simp [hStep, hb]
      rw [h0, sub_zero]
      exact hStep_nonneg _
    · have ha_eq : hStep ((v - 3 / 2) / (3 / 10)) = 1 := by
        simp [hStep, show ¬ ((v - 3 / 2) / (3 / 10 : ℝ) ≤ 0) by linarith,
              show ¬ ((v - 3 / 2) / (3 / 10 : ℝ) ≤ 1) by linarith]
      unfold psiBump; rw [ha_eq]
      linarith [hStep_le_one ((v - 31 / 5) / (3 / 10))]

lemma psiBump_le_one (v : ℝ) : psiBump v ≤ 1 := by
  unfold psiBump
  linarith [hStep_le_one ((v - 3 / 2) / (3 / 10)), hStep_nonneg ((v - 31 / 5) / (3 / 10))]

lemma psiBump'_eq_zero_of_not_strips (v : ℝ)
    (h1 : ¬ (1.5 ≤ v ∧ v ≤ 1.8)) (h2 : ¬ (6.2 ≤ v ∧ v ≤ 6.5)) : psiBump' v = 0 := by
  have hz : ∀ t : ℝ, (t ≤ 0 ∨ 1 ≤ t) → hStep' t = 0 := by
    intro t ht
    rcases ht with hle | hge
    · simp [hStep', hle]
    · by_cases heq : t = 1
      · subst heq; norm_num [hStep']
      · have hgt : 1 < t := lt_of_le_of_ne hge (Ne.symm heq)
        simp [hStep', show ¬ (t ≤ 0) by linarith, show ¬ (t ≤ 1) by linarith]
  have ha : (v - 3 / 2) / (3 / 10 : ℝ) ≤ 0 ∨ 1 ≤ (v - 3 / 2) / (3 / 10 : ℝ) := by
    by_contra hc; push Not at hc
    exact h1 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hb : (v - 31 / 5) / (3 / 10 : ℝ) ≤ 0 ∨ 1 ≤ (v - 31 / 5) / (3 / 10 : ℝ) := by
    by_contra hc; push Not at hc
    exact h2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp [psiBump', hz _ ha, hz _ hb]

/-! ### 2. Exact Green's Theorem on ONE Positively Oriented Euclidean Triangle -/

/-- Oriented real line integral `∫_{a → b} g(x, y) dx` along the straight segment `a → b`. -/
noncomputable def edgeLineInt (g : ℝ × ℝ → ℝ) (a b : ℂ) : ℝ :=
  (b - a).re * ∫ u in (0 : ℝ)..1, g ((((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b).re,
                                      (((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b).im)

/-- Reversing the edge negates `edgeLineInt`. -/
lemma edgeLineInt_rev (g : ℝ × ℝ → ℝ) (a b : ℂ) :
    edgeLineInt g b a = -edgeLineInt g a b := by
  unfold edgeLineInt
  have hre : (a - b).re = -(b - a).re := by simp
  rw [hre, neg_mul]
  congr 1; congr 1
  let Fseg : ℝ → ℝ := fun u => g ((((1 - u : ℝ) : ℂ) * b + (u : ℂ) * a).re,
                                   (((1 - u : ℝ) : ℂ) * b + (u : ℂ) * a).im)
  have hsub : ∫ x in (0 : ℝ)..1, Fseg (1 - x) = ∫ x in (1 - 1 : ℝ)..(1 - 0), Fseg x :=
    intervalIntegral.integral_comp_sub_left Fseg (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  change ∫ u in (0 : ℝ)..1, Fseg u = _
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ => ?_
  dsimp only [Fseg]
  have hpt : ((1 - (1 - u) : ℝ) : ℂ) * b + ((1 - u : ℝ) : ℂ) * a =
      ((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b := by push_cast; ring
  rw [hpt]

/-- Open Euclidean triangle viewed as a subset of `ℝ × ℝ`. -/
def openTriProd (v : Fin 3 → ℂ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ openTriangle v}

/-- Standard open right triangle `Δ₀ = {(s, t) | 0 < s ∧ 0 < t ∧ s + t < 1}` in `ℝ × ℝ`. -/
def stdOpenTri : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}

/-- Affine parametrization `Φ v (s, t) = v 0 + s (v 1 - v 0) + t (v 2 - v 0)` on `ℝ × ℝ`. -/
def triAffineMap (v : Fin 3 → ℂ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((v 0).re + q.1 * (v 1 - v 0).re + q.2 * (v 2 - v 0).re,
   (v 0).im + q.1 * (v 1 - v 0).im + q.2 * (v 2 - v 0).im)

private lemma triAffineMap_image_stdOpenTri (v : Fin 3 → ℂ) :
    triAffineMap v '' stdOpenTri = openTriProd v := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, stdOpenTri, openTriProd, openTriangle, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    dsimp only [triAffineMap] at hx hy
    refine ⟨1 - s - t, s, t, by linarith, hs, ht, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, Complex.sub_re] at hx ⊢
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, Complex.sub_im] at hy ⊢
      linarith
  · rintro ⟨a, b, c, ha, hb, hc, hsum, hz⟩
    refine ⟨(b, c), ⟨hb, hc, by linarith⟩, ?_⟩
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, mul_one, sub_zero, add_zero] at hre him
    have ha_eq : a = 1 - b - c := by linarith
    rw [ha_eq] at hre him
    apply Prod.ext <;> simp only [triAffineMap, Complex.sub_re, Complex.sub_im] <;> linarith

/-- Change of variables from `stdOpenTri` to `openTriProd v` (`0 < triSignedArea v`):
`∫ p in openTriProd v, h p = (2 * triSignedArea v) * ∫ q in stdOpenTri, h (triAffineMap v q)`. -/
lemma setIntegral_openTriProd (v : Fin 3 → ℂ) (harea : 0 < triSignedArea v)
    (h : ℝ × ℝ → ℝ) :
    ∫ p in openTriProd v, h p =
      (2 * triSignedArea v) * ∫ q in stdOpenTri, h (triAffineMap v q) := by
  let a₁ := (v 1 - v 0).re
  let b₁ := (v 1 - v 0).im
  let a₂ := (v 2 - v 0).re
  let b₂ := (v 2 - v 0).im
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod
      (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdet : L.det = 2 * triSignedArea v := by
    have hmat : LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = a₁ * b₂ - b₁ * a₂ := by
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun p => ![p.1, p.2]
            invFun := fun f => (f 0, f 1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun f => by ext i; fin_cases i <;> rfl
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      simp [b, L, LinearMap.toMatrix_apply]
      ring
    change LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 2 * triSignedArea v
    rw [hmat]; simp only [triSignedArea, a₁, b₁, a₂, b₂]; ring
  have hJpos : 0 < 2 * triSignedArea v := by linarith
  have hΦ_eq : ∀ q, triAffineMap v q = ((v 0).re, (v 0).im) + L q := fun q => by
    ext <;> simp [triAffineMap, L, a₁, b₁, a₂, b₂] <;> ring
  have hderiv : ∀ q ∈ stdOpenTri, HasFDerivWithinAt (triAffineMap v) L stdOpenTri q := by
    intro q _
    have hfd : HasFDerivAt (fun x : ℝ × ℝ => ((v 0).re, (v 0).im) + L x) L q := by
      have h1 := (hasFDerivAt_const (((v 0).re, (v 0).im) : ℝ × ℝ) q).add L.hasFDerivAt
      rw [zero_add] at h1
      exact h1
    exact (hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ_eq)).hasFDerivWithinAt
  have hinj : Set.InjOn (triAffineMap v) stdOpenTri := by
    intro q₁ _ q₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [triAffineMap] at h1 h2
    have hd1 : (q₁.1 - q₂.1) * a₁ + (q₁.2 - q₂.2) * a₂ = 0 := by simp only [a₁, a₂]; linarith
    have hd2 : (q₁.1 - q₂.1) * b₁ + (q₁.2 - q₂.2) * b₂ = 0 := by simp only [b₁, b₂]; linarith
    have hdet_ne : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
      have : a₁ * b₂ - b₁ * a₂ = 2 * triSignedArea v := by simp [triSignedArea, a₁, b₁, a₂, b₂]; ring
      linarith
    have hfst : q₁.1 - q₂.1 = 0 := by
      apply mul_right_cancel₀ hdet_ne
      linear_combination b₂ * hd1 - a₂ * hd2
    have hsnd : q₁.2 - q₂.2 = 0 := by
      apply mul_right_cancel₀ hdet_ne
      linear_combination -b₁ * hd1 + a₁ * hd2
    exact Prod.ext (sub_eq_zero.mp hfst) (sub_eq_zero.mp hsnd)
  have hmeas : MeasurableSet stdOpenTri := by
    unfold stdOpenTri
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
       (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [← triAffineMap_image_stdOpenTri v,
      integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hderiv hinj h]
  simp_rw [hdet, abs_of_pos hJpos, smul_eq_mul]
  rw [integral_const_mul]

/-- Fubini evaluation of `∫ q in stdOpenTri, F q` in both orders `(ds dt)` and `(dt ds)`. -/
private lemma setIntegral_stdOpenTri_eq_iterated (F : ℝ × ℝ → ℝ)
    (hF : Continuous F) :
    (∫ q in stdOpenTri, F q = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), F (s, t)) ∧
    (∫ q in stdOpenTri, F q = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), F (s, t)) := by
  have hmeas : MeasurableSet stdOpenTri := by
    unfold stdOpenTri
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
       (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hsub : stdOpenTri ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun q ⟨h1, h2, h3⟩ =>
    ⟨⟨le_of_lt h1, by linarith⟩, ⟨le_of_lt h2, by linarith⟩⟩
  have hint_box : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_ind : Integrable (stdOpenTri.indicator F) (volume.prod volume) := by
    rw [integrable_indicator_iff hmeas]
    exact hint_box.mono_set hsub
  have hLHS : ∫ q in stdOpenTri, F q = ∫ q, stdOpenTri.indicator F q ∂(volume.prod volume) := by
    rw [integral_indicator hmeas]; rfl
  constructor
  · rw [hLHS, integral_prod _ hint_ind]
    have houter : ∫ s, (∫ t, stdOpenTri.indicator F (s, t)) =
        ∫ s in Set.Ioc (0 : ℝ) 1, (∫ t, stdOpenTri.indicator F (s, t)) := by
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
      have hnot : (s, t) ∉ stdOpenTri := by
        intro ⟨h1, h2, h3⟩; exact hs ⟨h1, by linarith⟩
      simp [Set.indicator_of_notMem hnot]
    rw [houter, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hinner : ∫ t, stdOpenTri.indicator F (s, t) =
        ∫ t in Set.Ioo (0 : ℝ) (1 - s), F (s, t) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (1 - s)
      · have hmem : (s, t) ∈ stdOpenTri := ⟨hs.1, ht.1, by linarith [ht.2]⟩
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ht]
      · have hnot : (s, t) ∉ stdOpenTri := fun ⟨_, h2, h3⟩ => ht ⟨h2, by linarith⟩
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
    rw [hinner, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hs.2])]
  · rw [hLHS, integral_prod_symm _ hint_ind]
    have houter : ∫ t, (∫ s, stdOpenTri.indicator F (s, t)) =
        ∫ t in Set.Ioc (0 : ℝ) 1, (∫ s, stdOpenTri.indicator F (s, t)) := by
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
      have hnot : (s, t) ∉ stdOpenTri := by
        intro ⟨h1, h2, h3⟩; exact ht ⟨h2, by linarith⟩
      simp [Set.indicator_of_notMem hnot]
    rw [houter, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hinner : ∫ s, stdOpenTri.indicator F (s, t) =
        ∫ s in Set.Ioo (0 : ℝ) (1 - t), F (s, t) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) (1 - t)
      · have hmem : (s, t) ∈ stdOpenTri := ⟨hs.1, ht.1, by linarith [hs.2]⟩
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
      · have hnot : (s, t) ∉ stdOpenTri := fun ⟨h1, _, h3⟩ => hs ⟨h1, by linarith⟩
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
    rw [hinner, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [ht.2])]

/-- **Exact Green's Theorem on ONE Positively Oriented Euclidean Triangle (`triangle_green_re`)**:
For any `C¹` functions `A, B : ℝ → ℝ` (`g(x, y) = A(x) * B(y)`) and any positively oriented
triangle `v : Fin 3 → ℂ` (`0 < triSignedArea v`),
`∑ j : Fin 3, edgeLineInt g (v (j + 1)) (v (j + 2)) = - ∫ p in openTriProd v, A p.1 * B' p.2`. -/
theorem triangle_green_re (v : Fin 3 → ℂ) (harea : 0 < triSignedArea v)
    (A A' B B' : ℝ → ℝ)
    (hA : ∀ x, HasDerivAt A (A' x) x) (hB : ∀ y, HasDerivAt B (B' y) y)
    (hA'_cont : Continuous A') (hB'_cont : Continuous B') :
    let g : ℝ × ℝ → ℝ := fun p => A p.1 * B p.2
    ∑ j : Fin 3, edgeLineInt g (v (j + 1)) (v (j + 2)) =
      - ∫ p in openTriProd v, A p.1 * B' p.2 := by
  intro g
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun y => (hB y).continuousAt
  let a₁ := (v 1 - v 0).re
  let b₁ := (v 1 - v 0).im
  let a₂ := (v 2 - v 0).re
  let b₂ := (v 2 - v 0).im
  let Φ := triAffineMap v
  have hΦ_cont : Continuous Φ := by unfold Φ triAffineMap; fun_prop
  -- Pullback `F(s, t) = g(Φ(s, t))` and its partial derivatives `F_s, F_t`!
  let F : ℝ × ℝ → ℝ := fun q => g (Φ q)
  let F_s : ℝ × ℝ → ℝ := fun q => a₁ * A' (Φ q).1 * B (Φ q).2 + b₁ * A (Φ q).1 * B' (Φ q).2
  let F_t : ℝ × ℝ → ℝ := fun q => a₂ * A' (Φ q).1 * B (Φ q).2 + b₂ * A (Φ q).1 * B' (Φ q).2
  have hFs_cont : Continuous F_s := by
    unfold F_s
    exact ((continuous_const.mul (hA'_cont.comp (continuous_fst.comp hΦ_cont))).mul
            (hB_cont.comp (continuous_snd.comp hΦ_cont))).add
          ((continuous_const.mul (hA_cont.comp (continuous_fst.comp hΦ_cont))).mul
            (hB'_cont.comp (continuous_snd.comp hΦ_cont)))
  have hFt_cont : Continuous F_t := by
    unfold F_t
    exact ((continuous_const.mul (hA'_cont.comp (continuous_fst.comp hΦ_cont))).mul
            (hB_cont.comp (continuous_snd.comp hΦ_cont))).add
          ((continuous_const.mul (hA_cont.comp (continuous_fst.comp hΦ_cont))).mul
            (hB'_cont.comp (continuous_snd.comp hΦ_cont)))
  have hderiv_s : ∀ s t : ℝ, HasDerivAt (fun x => F (x, t)) (F_s (s, t)) s := by
    intro s t
    have h1 : HasDerivAt (fun x : ℝ => (Φ (x, t)).1) a₁ s := by
      have hd := (((hasDerivAt_const s (v 0).re).add ((hasDerivAt_id s).mul_const a₁)).add
          (hasDerivAt_const s (t * a₂)))
      convert hd using 1
      · funext x; rfl
      · ring
    have h2 : HasDerivAt (fun x : ℝ => (Φ (x, t)).2) b₁ s := by
      have hd := (((hasDerivAt_const s (v 0).im).add ((hasDerivAt_id s).mul_const b₁)).add
          (hasDerivAt_const s (t * b₂)))
      convert hd using 1
      · funext x; rfl
      · ring
    have hd := ((hA (Φ (s, t)).1).comp s h1).mul ((hB (Φ (s, t)).2).comp s h2)
    convert hd using 1
    · funext x; simp only [F, g, Function.comp_apply, Pi.mul_apply]
    · simp only [F_s, Function.comp_apply]; ring
  have hderiv_t : ∀ s t : ℝ, HasDerivAt (fun y => F (s, y)) (F_t (s, t)) t := by
    intro s t
    have h1 : HasDerivAt (fun y : ℝ => (Φ (s, y)).1) a₂ t := by
      have hd := (((hasDerivAt_const t (v 0).re).add (hasDerivAt_const t (s * a₁))).add
          ((hasDerivAt_id t).mul_const a₂))
      convert hd using 1
      · funext y; rfl
      · ring
    have h2 : HasDerivAt (fun y : ℝ => (Φ (s, y)).2) b₂ t := by
      have hd := (((hasDerivAt_const t (v 0).im).add (hasDerivAt_const t (s * b₁))).add
          ((hasDerivAt_id t).mul_const b₂))
      convert hd using 1
      · funext y; rfl
      · ring
    have hd := ((hA (Φ (s, t)).1).comp t h1).mul ((hB (Φ (s, t)).2).comp t h2)
    convert hd using 1
    · funext y; simp only [F, g, Function.comp_apply, Pi.mul_apply]
    · simp only [F_t, Function.comp_apply]; ring
  -- Key algebraic identity: `(2 * triSignedArea v) * (A (Φ q).1 * B' (Φ q).2) = a₁ * F_t q - a₂ * F_s q`!
  have hkey : ∀ q : ℝ × ℝ,
      (2 * triSignedArea v) * (A (Φ q).1 * B' (Φ q).2) = a₁ * F_t q - a₂ * F_s q := by
    intro q
    simp only [triSignedArea, F_t, F_s, a₁, b₁, a₂, b₂]
    ring
  -- Integrate `a₁ * F_t` and `a₂ * F_s` over `stdOpenTri` via Fubini + 1D FTC!
  have hInt_Ft : ∫ q in stdOpenTri, F_t q =
      (∫ s in (0 : ℝ)..1, F (s, 1 - s)) - (∫ s in (0 : ℝ)..1, F (s, 0)) := by
    rw [(setIntegral_stdOpenTri_eq_iterated F_t hFt_cont).1]
    have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), F_t (s, t) = F (s, 1 - s) - F (s, 0) := fun s =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_t s t)
        ((hFt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    simp_rw [hinner]
    exact intervalIntegral.integral_sub
      ((hA_cont.comp (continuous_fst.comp (hΦ_cont.comp (continuous_id.prodMk (by fun_prop))))).mul
       (hB_cont.comp (continuous_snd.comp (hΦ_cont.comp (continuous_id.prodMk (by fun_prop))))) |>.intervalIntegrable _ _)
      ((hA_cont.comp (continuous_fst.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)))).mul
       (hB_cont.comp (continuous_snd.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)))) |>.intervalIntegrable _ _)
  have hInt_Fs : ∫ q in stdOpenTri, F_s q =
      (∫ t in (0 : ℝ)..1, F (1 - t, t)) - (∫ t in (0 : ℝ)..1, F (0, t)) := by
    rw [(setIntegral_stdOpenTri_eq_iterated F_s hFs_cont).2]
    have hinner : ∀ t : ℝ, ∫ s in (0 : ℝ)..(1 - t), F_s (s, t) = F (1 - t, t) - F (0, t) := fun t =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_s s t)
        ((hFs_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    simp_rw [hinner]
    exact intervalIntegral.integral_sub
      ((hA_cont.comp (continuous_fst.comp (hΦ_cont.comp ((by fun_prop : Continuous fun t : ℝ => 1 - t).prodMk continuous_id)))).mul
       (hB_cont.comp (continuous_snd.comp (hΦ_cont.comp ((by fun_prop : Continuous fun t : ℝ => 1 - t).prodMk continuous_id)))) |>.intervalIntegrable _ _)
      ((hA_cont.comp (continuous_fst.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id)))).mul
       (hB_cont.comp (continuous_snd.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id)))) |>.intervalIntegrable _ _)
  -- Rewrite the RHS via `setIntegral_openTriProd` and `hkey`!
  have hRHS : ∫ p in openTriProd v, A p.1 * B' p.2 =
      a₁ * (∫ q in stdOpenTri, F_t q) - a₂ * (∫ q in stdOpenTri, F_s q) := by
    rw [setIntegral_openTriProd v harea (fun p => A p.1 * B' p.2), ← integral_const_mul]
    have hsub : stdOpenTri ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun q ⟨h1, h2, h3⟩ =>
      ⟨⟨le_of_lt h1, by linarith⟩, ⟨le_of_lt h2, by linarith⟩⟩
    have hint_Ft : IntegrableOn F_t stdOpenTri volume :=
      (hFt_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    have hint_Fs : IntegrableOn F_s stdOpenTri volume :=
      (hFs_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    have hcongr : ∫ q in stdOpenTri, (2 * triSignedArea v) * (A (Φ q).1 * B' (Φ q).2) =
        ∫ q in stdOpenTri, (a₁ * F_t q - a₂ * F_s q) := by
      refine setIntegral_congr_fun (by
        unfold stdOpenTri
        exact (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
           (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)))
        fun q _ => hkey q
    rw [hcongr, integral_sub (hint_Ft.const_mul a₁) (hint_Fs.const_mul a₂),
        integral_const_mul, integral_const_mul]
  -- Evaluate the 3 boundary edges on the LHS!
  have hdiag : ∫ s in (0 : ℝ)..1, F (s, 1 - s) = ∫ u in (0 : ℝ)..1, F (1 - u, u) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => F (1 - u, u)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self, sub_sub_cancel] at h
    exact h
  have hedge2 : edgeLineInt g (v 0) (v 1) = a₁ * ∫ s in (0 : ℝ)..1, F (s, 0) := by
    unfold edgeLineInt
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hpt : (((1 - s : ℝ) : ℂ) * v 0 + (s : ℂ) * v 1).re = (Φ (s, 0)).1 ∧
               (((1 - s : ℝ) : ℂ) * v 0 + (s : ℂ) * v 1).im = (Φ (s, 0)).2 := by
      simp only [Φ, triAffineMap, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im, zero_mul, add_zero]
      constructor <;> ring
    simp only [F, hpt.1, hpt.2]
  have hedge0 : edgeLineInt g (v 1) (v 2) = (a₂ - a₁) * ∫ u in (0 : ℝ)..1, F (1 - u, u) := by
    unfold edgeLineInt
    have hre : (v 2 - v 1).re = a₂ - a₁ := by simp [a₁, a₂]
    rw [hre]; congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hpt : (((1 - u : ℝ) : ℂ) * v 1 + (u : ℂ) * v 2).re = (Φ (1 - u, u)).1 ∧
               (((1 - u : ℝ) : ℂ) * v 1 + (u : ℂ) * v 2).im = (Φ (1 - u, u)).2 := by
      simp only [Φ, triAffineMap, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
      constructor <;> ring
    simp only [F, hpt.1, hpt.2]
  have hedge1 : edgeLineInt g (v 2) (v 0) = (-a₂) * ∫ t in (0 : ℝ)..1, F (0, t) := by
    unfold edgeLineInt
    have hre : (v 0 - v 2).re = -a₂ := by simp [a₂]
    rw [hre]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (fun t : ℝ => F (0, t)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hpt : (((1 - u : ℝ) : ℂ) * v 2 + (u : ℂ) * v 0).re = (Φ (0, 1 - u)).1 ∧
               (((1 - u : ℝ) : ℂ) * v 2 + (u : ℂ) * v 0).im = (Φ (0, 1 - u)).2 := by
      simp only [Φ, triAffineMap, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im, zero_mul, add_zero]
      constructor <;> ring
    simp only [F, hpt.1, hpt.2]
  rw [Fin.sum_univ_three]
  simp only [Fin.reduceAdd, hedge0, hedge1, hedge2, hRHS, hInt_Ft, hInt_Fs, hdiag]
  ring

/-! ### 3. Telescoping Triangle-Sum Green's Theorem on `FiniteSphericalTriangulation` -/

/-- **Telescoping Sum Over ANY Finite Set of Planar Triangles `C_faces ⊆ P.Fpl`**:
All internal shared edges cancel identically, leaving ONLY boundary spokes `(t, j)` with
`t ∉ C_faces` and `(T.oppSpoke (t, j)).1 ∈ C_faces` (each oriented along `clockwiseSide t j`, i.e.,
from `verts t (j + 2)` to `verts t (j + 1)`!). -/
theorem sum_boundary_edgeLineInt_eq_neg_sum_area
    (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (C_faces : Finset T.F) (hC_sub : C_faces ⊆ P.Fpl)
    (A A' B B' : ℝ → ℝ)
    (hA : ∀ x, HasDerivAt A (A' x) x) (hB : ∀ y, HasDerivAt B (B' y) y)
    (hA'_cont : Continuous A') (hB'_cont : Continuous B') :
    let g : ℝ × ℝ → ℝ := fun p => A p.1 * B p.2
    let bdrySpokes : Finset (T.F × Fin 3) :=
      Finset.univ.filter fun d : T.F × Fin 3 => d.1 ∉ C_faces ∧ (T.oppSpoke d).1 ∈ C_faces
    ∑ d ∈ bdrySpokes,
        edgeLineInt g (P.embed (T.verts d.1 (d.2 + 2))) (P.embed (T.verts d.1 (d.2 + 1))) =
      - ∑ t' ∈ C_faces, ∫ p in openTriProd (fun j => P.embed (T.verts t' j)), A p.1 * B' p.2 := by
  intro g bdrySpokes
  -- Sum `triangle_green_re` over all `t' ∈ C_faces`!
  have hsum_tri :
      ∑ t' ∈ C_faces, ∑ j : Fin 3,
        edgeLineInt g (P.embed (T.verts t' (j + 1))) (P.embed (T.verts t' (j + 2))) =
      - ∑ t' ∈ C_faces, ∫ p in openTriProd (fun j => P.embed (T.verts t' j)), A p.1 * B' p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    exact triangle_green_re (fun j => P.embed (T.verts t' j)) (P.pos_area t' (hC_sub ht'))
      A A' B B' hA hB hA'_cont hB'_cont
  rw [← hsum_tri]
  -- Convert double sum over `C_faces × Fin 3` to sum over `allSpokes = C_faces ×ˢ Finset.univ`!
  let allSpokes : Finset (T.F × Fin 3) := C_faces ×ˢ (Finset.univ : Finset (Fin 3))
  let term : T.F × Fin 3 → ℝ := fun d =>
    edgeLineInt g (P.embed (T.verts d.1 (d.2 + 1))) (P.embed (T.verts d.1 (d.2 + 2)))
  have hprod_sum : ∑ t' ∈ C_faces, ∑ j : Fin 3,
      edgeLineInt g (P.embed (T.verts t' (j + 1))) (P.embed (T.verts t' (j + 2))) =
      ∑ d ∈ allSpokes, term d := (Finset.sum_product' C_faces Finset.univ (fun t' j => term (t', j))).symm
  rw [hprod_sum]
  -- Split `allSpokes` into interior spokes (`(oppSpoke d).1 ∈ C_faces`) and outward boundary spokes!
  rw [← Finset.sum_filter_add_sum_filter_not allSpokes (fun d => (T.oppSpoke d).1 ∈ C_faces) term]
  -- Interior spokes cancel identically under the involution `T.oppSpoke`!
  have hint_zero : ∑ d ∈ allSpokes.filter (fun d => (T.oppSpoke d).1 ∈ C_faces), term d = 0 := by
    let I := allSpokes.filter (fun d => (T.oppSpoke d).1 ∈ C_faces)
    have hbij : ∑ d ∈ I, term (T.oppSpoke d) = ∑ d ∈ I, term d := by
      refine Finset.sum_bij (fun d _ => T.oppSpoke d)
        (fun d hd => by
          simp only [I, allSpokes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true] at hd ⊢
          exact ⟨hd.2, by rw [T.oppSpoke_invol]; exact hd.1⟩)
        (fun d₁ _ d₂ _ h => by
          have := congrArg T.oppSpoke h
          rwa [T.oppSpoke_invol, T.oppSpoke_invol] at this)
        (fun d hd => ⟨T.oppSpoke d, by
          simp only [I, allSpokes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true] at hd ⊢
          exact ⟨hd.2, by rw [T.oppSpoke_invol]; exact hd.1⟩, T.oppSpoke_invol d⟩)
        (fun _ _ => rfl)
    have hneg : ∀ d, term (T.oppSpoke d) = -term d := by
      intro d
      simp only [term, T.oppSpoke_verts_1, T.oppSpoke_verts_2]
      exact edgeLineInt_rev g _ _
    have hsum_neg : ∑ d ∈ I, term (T.oppSpoke d) = -∑ d ∈ I, term d := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith
  rw [hint_zero, zero_add]
  -- Reindex outward boundary spokes by `T.oppSpoke`!
  refine Finset.sum_bij (fun d _ => T.oppSpoke d)
    (fun d hd => by
      simp only [bdrySpokes, allSpokes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true] at hd ⊢
      exact ⟨hd.2, by rw [T.oppSpoke_invol]; exact hd.1⟩)
    (fun d₁ _ d₂ _ h => by
      have := congrArg T.oppSpoke h
      rwa [T.oppSpoke_invol, T.oppSpoke_invol] at this)
    (fun d hd => ⟨T.oppSpoke d, by
      simp only [bdrySpokes, allSpokes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true] at hd ⊢
      exact ⟨hd.2, by rw [T.oppSpoke_invol]; exact hd.1⟩, T.oppSpoke_invol d⟩)
    (fun d _ => by
      simp only [term, T.oppSpoke_verts_1, T.oppSpoke_verts_2])

/-! ### 4. Algebraic `Vfield` Expansion on Tagged Spokes & Exact `-m` Evaluation -/

/-- For ANY active label `lam = (L, C) ∈ T.labelsOf ω` on a `FiniteSphericalTriangulation` whose
component `C` contains a dual vertex `u₀ ∉ V(L)`, letting `C_faces := {t' | ¬ vertexOnDualSet L t' ∧ ∃ j, (t', j) ∈ C}`:
1. The boundary spokes `{d | d.1 ∉ C_faces ∧ (oppSpoke d).1 ∈ C_faces}` are **EXACTLY** the tagged
   spokes of `lam`: `{d | T.vertexOnDualSet L d.1 ∧ T.dualEdgeOfSpoke d ∉ L ∧ d ∈ C}`.
2. If every tagged triangle `t ∈ V(L)` with a spoke in `C` lies in `P.Fpl`, then
   `T.Vfield P g ω lam = ∑ d ∈ bdrySpokes, g d.1 * clockwiseSide (P.embed ∘ T.verts d.1) d.2`! -/
theorem Vfield_eq_sum_bdrySpokes (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (ω : T.V → Bool) (L : Finset (Sym2 T.F)) (C : Finset (T.F × Fin 3))
    (hL_circ : T.IsSimpleDualCircuit L) (hL_occ : L ⊆ T.occupiedDualEdges ω)
    (d₀ : T.F × Fin 3) (hd₀_notL : T.dualEdgeOfSpoke d₀ ∉ L)
    (hC_eq : C = Finset.univ.filter (fun d' => T.spokeInSameComp L d₀ d'))
    (hu₀ : ∃ u₀ : T.F, ¬ T.vertexOnDualSet L u₀ ∧ (u₀ = d₀.1 ∨ u₀ = (T.oppSpoke d₀).1))
    (g : T.F → ℂ)
    (hbdry_in_Fpl : ∀ d : T.F × Fin 3,
      d.1 ∉ (Finset.univ.filter fun t' : T.F => ¬ T.vertexOnDualSet L t' ∧ ∃ j : Fin 3, (t', j) ∈ C) →
      (T.oppSpoke d).1 ∈ (Finset.univ.filter fun t' : T.F => ¬ T.vertexOnDualSet L t' ∧ ∃ j : Fin 3, (t', j) ∈ C) →
      d.1 ∈ P.Fpl) :
    let C_faces : Finset T.F :=
      Finset.univ.filter fun t' : T.F => ¬ T.vertexOnDualSet L t' ∧ ∃ j : Fin 3, (t', j) ∈ C
    let bdrySpokes : Finset (T.F × Fin 3) :=
      Finset.univ.filter fun d : T.F × Fin 3 => d.1 ∉ C_faces ∧ (T.oppSpoke d).1 ∈ C_faces
    T.Vfield P g ω (L, C) =
      ∑ d ∈ bdrySpokes, g d.1 * clockwiseSide (fun j => P.embed (T.verts d.1 j)) d.2 := by
  intro C_faces bdrySpokes
  rcases hu₀ with ⟨u₀, hu₀_notL, hu₀_end⟩
  -- Symmetry & transitivity helper for `spokeInSameComp L`!
  have hdual_opp : ∀ d : T.F × Fin 3, T.dualEdgeOfSpoke (T.oppSpoke d) = T.dualEdgeOfSpoke d := by
    intro d; simp only [FiniteSphericalTriangulation.dualEdgeOfSpoke, T.oppSpoke_invol, Sym2.eq_swap]
  -- Characterize `d ∈ C` via reachability of an endpoint outside `V(L)` to `u₀`!
  have hmem_C_iff : ∀ d : T.F × Fin 3, d ∈ C ↔
      T.dualEdgeOfSpoke d ∉ L ∧
      ∃ (u : T.F) (hu : ¬ T.vertexOnDualSet L u),
        (u = d.1 ∨ u = (T.oppSpoke d).1) ∧
        (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable ⟨u₀, hu₀_notL⟩ ⟨u, hu⟩ := by
    intro d
    rw [hC_eq, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, FiniteSphericalTriangulation.spokeInSameComp]
    constructor
    · rintro ⟨_, hd_notL, hsame | ⟨w₁, w₂, hw₁, hw₂, h1end, h2end, hreach⟩⟩
      · refine ⟨hd_notL, u₀, hu₀_notL, ?_, SimpleGraph.Reachable.refl _⟩
        have hsym := Sym2.eq_iff.mp hsame
        rcases hsym with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · rcases hu₀_end with rfl | rfl
          · exact Or.inl he1
          · exact Or.inr he2
        · rcases hu₀_end with rfl | rfl
          · exact Or.inr he1
          · exact Or.inl he2
      · refine ⟨hd_notL, w₂, hw₂, h2end, ?_⟩
        by_cases hwu : w₁ = u₀
        · subst hwu; exact hreach
        · -- Both `u₀` and `w₁` are endpoints of `d₀`, hence adjacent in `dualGraph` and both outside `V(L)`!
          have hadj : T.dualGraph.Adj u₀ w₁ := by
            rcases hu₀_end with rfl | rfl <;> rcases h1end with rfl | rfl
            · exact absurd rfl hwu
            · exact ⟨d₀.2, rfl⟩
            · exact ⟨(T.oppSpoke d₀).2, congrArg Prod.fst (T.oppSpoke_invol d₀)⟩
            · exact absurd rfl hwu
          exact (SimpleGraph.Adj.reachable (show (T.dualGraph.induce _).Adj ⟨u₀, hu₀_notL⟩ ⟨w₁, hw₁⟩ from hadj)).trans hreach
    · rintro ⟨hd_notL, u, hu, hu_end, hreach⟩
      exact ⟨hd₀_notL, hd_notL, Or.inr ⟨u₀, u, hu₀_notL, hu, hu₀_end, hu_end, hreach⟩⟩
  -- For any `t ∉ V(L)`, either ALL 3 spokes of `t` are in `C` or NONE are -> `Zval = 0`!
  have hZ_off_L : ∀ t : T.F, ¬ T.vertexOnDualSet L t →
      T.Zval ω L (C : Set (T.F × Fin 3)) t = 0 := by
    intro t ht_notL
    have hnotL : ∀ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ L := fun j hj => ht_notL ⟨j, hj⟩
    by_cases hreach : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable
        ⟨u₀, hu₀_notL⟩ ⟨t, ht_notL⟩
    · have hall : ∀ j : Fin 3, (t, j) ∈ C := fun j =>
        (hmem_C_iff (t, j)).mpr ⟨hnotL j, t, ht_notL, Or.inl rfl, hreach⟩
      unfold FiniteSphericalTriangulation.Zval
      trans (∑ j : Fin 3, omega3 ^ j.val)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos ⟨hnotL j, Finset.mem_coe.mpr (hall j), hL_circ, hL_occ⟩, mul_one]
      · rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, omega3_sq]
        exact one_add_omega3_add_sq
    · have hnone : ∀ j : Fin 3, (t, j) ∉ C := by
        intro j hj
        obtain ⟨_, u, hu, hu_end, hru⟩ := (hmem_C_iff (t, j)).mp hj
        rcases hu_end with rfl | rfl
        · exact hreach hru
        · have hadj : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Adj
              ⟨(T.oppSpoke (t, j)).1, hu⟩ ⟨t, ht_notL⟩ :=
            ⟨(T.oppSpoke (t, j)).2, congrArg Prod.fst (T.oppSpoke_invol (t, j))⟩
          exact hreach (hru.trans hadj.reachable)
      unfold FiniteSphericalTriangulation.Zval
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (fun h => hnone j h.2.1), mul_zero]
  -- Exact equivalence: `d ∈ bdrySpokes ↔ T.vertexOnDualSet L d.1 ∧ T.dualEdgeOfSpoke d ∉ L ∧ d ∈ C`!
  have hbdry_iff : ∀ d : T.F × Fin 3, d ∈ bdrySpokes ↔
      T.vertexOnDualSet L d.1 ∧ T.dualEdgeOfSpoke d ∉ L ∧ d ∈ C := by
    intro d
    simp only [bdrySpokes, C_faces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hd_notC, ⟨hopp_notL, j', hj'_C⟩⟩
      have hd_notL : T.dualEdgeOfSpoke d ∉ L := by
        rw [← hdual_opp d]; intro h; exact hopp_notL ⟨(T.oppSpoke d).2, h⟩
      have hd_inC : d ∈ C := by
        obtain ⟨_, u, hu, hu_end, hru⟩ := (hmem_C_iff ((T.oppSpoke d).1, j')).mp hj'_C
        have hreach_opp : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable
            ⟨u₀, hu₀_notL⟩ ⟨(T.oppSpoke d).1, hopp_notL⟩ := by
          rcases hu_end with rfl | rfl
          · exact hru
          · have hadj : T.dualGraph.Adj (T.oppSpoke ((T.oppSpoke d).1, j')).1 (T.oppSpoke d).1 := by
              refine ⟨(T.oppSpoke ((T.oppSpoke d).1, j')).2, ?_⟩
              have hinv := congrArg Prod.fst (T.oppSpoke_invol ((T.oppSpoke d).1, j'))
              simpa [Prod.mk.eta] using hinv
            exact hru.trans (SimpleGraph.Adj.reachable
              (show (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Adj
                ⟨(T.oppSpoke ((T.oppSpoke d).1, j')).1, hu⟩ ⟨(T.oppSpoke d).1, hopp_notL⟩ from hadj))
        exact (hmem_C_iff d).mpr ⟨hd_notL, (T.oppSpoke d).1, hopp_notL, Or.inr rfl, hreach_opp⟩
      have hd_onL : T.vertexOnDualSet L d.1 := by
        by_contra hnotL
        exact hd_notC ⟨hnotL, d.2, hd_inC⟩
      exact ⟨hd_onL, hd_notL, hd_inC⟩
    · rintro ⟨hd_onL, hd_notL, hd_inC⟩
      obtain ⟨_, u, hu, hu_end, hru⟩ := (hmem_C_iff d).mp hd_inC
      have hu_opp : u = (T.oppSpoke d).1 := by
        rcases hu_end with rfl | rfl
        · exact absurd hd_onL hu
        · rfl
      subst hu_opp
      refine ⟨fun h => h.1 hd_onL, hu, (T.oppSpoke d).2, ?_⟩
      exact (hmem_C_iff (T.oppSpoke d)).mpr ⟨by rw [hdual_opp]; exact hd_notL,
        (T.oppSpoke d).1, hu, Or.inl rfl, hru⟩
  -- For `t ∈ V(L)`, `L` has degree 2 at `t`, so AT MOST ONE spoke `j` has `dualEdgeOfSpoke (t, j) ∉ L`!
  have huniq_open : ∀ t : T.F, T.vertexOnDualSet L t →
      ∀ j₁ j₂ : Fin 3, T.dualEdgeOfSpoke (t, j₁) ∉ L → T.dualEdgeOfSpoke (t, j₂) ∉ L → j₁ = j₂ := by
    intro t ht j₁ j₂ h1 h2
    have hdeg := hL_circ.2.2.1 t
    have hdeg_pos : 0 < (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card := by
      rcases ht with ⟨j₀, hj₀⟩
      exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hdeg2 : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card = 2 := by
      rcases hdeg with h0 | h2'
      · omega
      · exact h2'
    by_contra hne
    have hsub : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)) ⊆
        (Finset.univ : Finset (Fin 3)) \ {j₁, j₂} := by
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (rfl | rfl)
      · exact h1 (Finset.mem_filter.mp hj).2
      · exact h2 (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsub
    have hcard_rhs : ((Finset.univ : Finset (Fin 3)) \ {j₁, j₂}).card = 1 := by
      fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
    omega
  -- Expand `Vfield = Ufield + Qfield` and evaluate each triangle `t ∈ P.Fpl`!
  unfold FiniteSphericalTriangulation.Vfield FiniteSphericalTriangulation.Ufield
    FiniteSphericalTriangulation.Qfield
  rw [← Finset.sum_add_distrib]
  have hterm_t : ∀ t ∈ P.Fpl,
      g t * pCoeff (fun j => P.embed (T.verts t j)) * T.Zval ω L (C : Set (T.F × Fin 3)) t +
      g t * qCoeff (fun j => P.embed (T.verts t j)) *
        starRingEnd ℂ (T.Zval ω L (C : Set (T.F × Fin 3)) t) =
      ∑ j : Fin 3, if (t, j) ∈ bdrySpokes then
        g t * clockwiseSide (fun k => P.embed (T.verts t k)) j else 0 := by
    intro t _
    by_cases htL : T.vertexOnDualSet L t
    · by_cases hex : ∃ j₀ : Fin 3, (t, j₀) ∈ bdrySpokes
      · rcases hex with ⟨j₀, hj₀⟩
        have hj₀_spec := (hbdry_iff (t, j₀)).mp hj₀
        have honly : ∀ j : Fin 3, (t, j) ∈ bdrySpokes ↔ j = j₀ := fun j =>
          ⟨fun hj => huniq_open t htL j j₀ ((hbdry_iff (t, j)).mp hj).2.1 hj₀_spec.2.1,
           fun h => h ▸ hj₀⟩
        have hZ : T.Zval ω L (C : Set (T.F × Fin 3)) t = omega3 ^ j₀.val := by
          unfold FiniteSphericalTriangulation.Zval
          trans (∑ j : Fin 3, if j = j₀ then omega3 ^ j.val else 0)
          · refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjj : j = j₀
            · subst hjj; simp [hj₀_spec.2.1, hj₀_spec.2.2, hL_circ, hL_occ]
            · have hnot : ¬ (T.dualEdgeOfSpoke (t, j) ∉ L) := by
                intro hn; exact hjj (huniq_open t htL j j₀ hn hj₀_spec.2.1)
              simp [hjj, hnot]
          · simp
        rw [hZ]
        have hRHS_sum : ∑ j : Fin 3, (if (t, j) ∈ bdrySpokes then
            g t * clockwiseSide (fun k => P.embed (T.verts t k)) j else 0) =
            g t * clockwiseSide (fun k => P.embed (T.verts t k)) j₀ := by
          simp_rw [honly]; simp
        rw [hRHS_sum, clockwiseSide_eq_fourier (fun k => P.embed (T.verts t k)) j₀]
        have hconj : starRingEnd ℂ (omega3 ^ j₀.val) = (starRingEnd ℂ omega3) ^ j₀.val :=
          map_pow (starRingEnd ℂ) omega3 j₀.val
        rw [hconj]
        ring
      · push Not at hex
        have hZ : T.Zval ω L (C : Set (T.F × Fin 3)) t = 0 := by
          unfold FiniteSphericalTriangulation.Zval
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ (T.dualEdgeOfSpoke (t, j) ∉ L ∧ (t, j) ∈ (C : Set (T.F × Fin 3))) := by
            rintro ⟨hnL, hC⟩
            exact hex j ((hbdry_iff (t, j)).mpr ⟨htL, hnL, hC⟩)
          split_ifs with h
          · exact absurd ⟨h.1, h.2.1⟩ hnot
          · simp
        rw [hZ, map_zero, mul_zero, mul_zero, add_zero]
        symm; exact Finset.sum_eq_zero fun j _ => by simp [hex j]
    · rw [hZ_off_L t htL, map_zero, mul_zero, mul_zero, add_zero]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : (t, j) ∉ bdrySpokes := fun h => htL ((hbdry_iff (t, j)).mp h).1
      simp [hnot]
  rw [Finset.sum_congr rfl hterm_t, ← Finset.sum_product']
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨t, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨fun h => h.2, fun h => ⟨hbdry_in_Fpl (t, j) (Finset.mem_filter.mp h).2.1
    (Finset.mem_filter.mp h).2.2, h⟩⟩

/-! ### 5. Exact `-m` Area Integral & Discretization Bound for Lemma 2.12 -/

/-- A single affine line `{(x, y) | c₁ x + c₂ y = c₃}` (`c₁ ≠ 0 ∨ c₂ ≠ 0`) has 2D Lebesgue measure `0`. -/
private lemma volume_line_eq_zero {c₁ c₂ c₃ : ℝ} (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    volume ({p : ℝ × ℝ | c₁ * p.1 + c₂ * p.2 = c₃}) = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | c₁ * p.1 + c₂ * p.2 = c₃} :=
    measurableSet_eq_fun ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
      measurable_const
  rcases hne with h1 | h2
  · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        Measure.prod_apply_symm hmeas]
    trans (∫⁻ _y : ℝ, (0 : ENNReal))
    · refine lintegral_congr fun y => ?_
      have hslice : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | c₁ * p.1 + c₂ * p.2 = c₃} =
          {(c₃ - c₂ * y) / c₁} := by
        ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [h1]; linarith
        · intro h; rw [h]; field_simp [h1]; ring
      rw [hslice, Real.volume_singleton]
    · simp
  · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        Measure.prod_apply hmeas]
    trans (∫⁻ _x : ℝ, (0 : ENNReal))
    · refine lintegral_congr fun x => ?_
      have hslice : (fun y => (x, y)) ⁻¹' {p : ℝ × ℝ | c₁ * p.1 + c₂ * p.2 = c₃} =
          {(c₃ - c₁ * x) / c₂} := by
        ext y; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [h2]; linarith
        · intro h; rw [h]; field_simp [h2]; ring
      rw [hslice, Real.volume_singleton]
    · simp

/-- Closed triangle minus open triangle has 2D Lebesgue measure `0` (contained in 3 nondegenerate lines). -/
lemma volume_closedTri_diff_openTri_eq_zero (v : Fin 3 → ℂ) (harea : 0 < triSignedArea v) :
    volume ({p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ closedTriangle v} \ openTriProd v) = 0 := by
  -- Any point in `closedTriangle v \ openTriangle v` lies on one of the 3 sideline equations!
  let L : Fin 3 → Set (ℝ × ℝ) := fun j =>
    let u := v (j + 1)
    let w := v (j + 2)
    {p : ℝ × ℝ | (w.im - u.im) * p.1 + (u.re - w.re) * p.2 = w.im * u.re - w.re * u.im}
  have hL_zero : ∀ j : Fin 3, volume (L j) = 0 := by
    intro j
    apply volume_line_eq_zero
    by_contra h0; push Not at h0
    have hveq : v (j + 2) = v (j + 1) := Complex.ext (by linarith [h0.2]) (by linarith [h0.1])
    have harea0 : triSignedArea v = 0 := by
      unfold triSignedArea
      fin_cases j
      · change v 2 = v 1 at hveq; simp only [hveq, Complex.sub_re, Complex.sub_im]; ring
      · change v 0 = v 2 at hveq; simp only [hveq, Complex.sub_re, Complex.sub_im]; ring
      · change v 1 = v 0 at hveq; simp only [hveq, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hsub : ({p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ closedTriangle v} \ openTriProd v) ⊆
      L 0 ∪ (L 1 ∪ L 2) := by
    rintro ⟨x, y⟩ ⟨⟨a, b, c, ha, hb, hc, hsum, hz⟩, hnot⟩
    have hzero : a = 0 ∨ b = 0 ∨ c = 0 := by
      by_contra hpos; push Not at hpos
      exact hnot ⟨a, b, c, lt_of_le_of_ne ha (Ne.symm hpos.1),
        lt_of_le_of_ne hb (Ne.symm hpos.2.1), lt_of_le_of_ne hc (Ne.symm hpos.2.2), hsum, hz⟩
    have hre : x = a * (v 0).re + b * (v 1).re + c * (v 2).re := by
      have := congrArg Complex.re hz
      simpa [Complex.add_re, Complex.mul_re] using this
    have him : y = a * (v 0).im + b * (v 1).im + c * (v 2).im := by
      have := congrArg Complex.im hz
      simpa [Complex.add_im, Complex.mul_im] using this
    rcases hzero with rfl | rfl | rfl
    · left; simp only [L, Set.mem_setOf_eq, Fin.reduceAdd]
      have hc' : c = 1 - b := by linarith
      rw [hc'] at hre him; rw [hre, him]; ring
    · right; left; simp only [L, Set.mem_setOf_eq, Fin.reduceAdd]
      have ha' : a = 1 - c := by linarith
      rw [ha'] at hre him; rw [hre, him]; ring
    · right; right; simp only [L, Set.mem_setOf_eq, Fin.reduceAdd]
      have hb' : b = 1 - a := by linarith
      rw [hb'] at hre him; rw [hre, him]; ring
  exact measure_mono_null hsub (measure_union_null (hL_zero 0) (measure_union_null (hL_zero 1) (hL_zero 2)))

/-- **Exact `+m` Integral of `∂_y (phiBump (x/m) * psiBump (y/n))`**. For positive `m, n`, take
finitely many positively oriented triangles with pairwise disjoint interiors. If their closures
cover `[-1.5 m, 1.5 m] × [1.5 n, 1.8 n]` and their interiors miss `[-1.5 m, 1.5 m] × [6.2 n, 6.5 n]`,
the area integrals sum to `+m`. The boundary value `-m` uses the minus sign in `triangle_green_re`. -/
theorem exact_green_area_integral_eq_m {ι : Type*} (C_faces : Finset ι)
    (tri : ι → Fin 3 → ℂ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (harea : ∀ t' ∈ C_faces, 0 < triSignedArea (tri t'))
    (hdisj : ∀ t₁ ∈ C_faces, ∀ t₂ ∈ C_faces, t₁ ≠ t₂ →
      Disjoint (openTriProd (tri t₁)) (openTriProd (tri t₂)))
    (hcover_bot : ∀ p : ℝ × ℝ,
      p.1 ∈ Set.Icc (-1.5 * m) (1.5 * m) → p.2 ∈ Set.Icc (1.5 * n) (1.8 * n) →
      ∃ t' ∈ C_faces, (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ closedTriangle (tri t'))
    (hmiss_top : ∀ t' ∈ C_faces, ∀ p ∈ openTriProd (tri t'),
      ¬ (p.1 ∈ Set.Icc (-1.5 * m) (1.5 * m) ∧ p.2 ∈ Set.Icc (6.2 * n) (6.5 * n))) :
    ∑ t' ∈ C_faces,
      ∫ p in openTriProd (tri t'),
        phiBump (p.1 / m) * ((1 / n) * psiBump' (p.2 / n)) = m := by
  let h : ℝ × ℝ → ℝ := fun p => phiBump (p.1 / m) * ((1 / n) * psiBump' (p.2 / n))
  have hh_cont : Continuous h :=
    (continuous_phiBump.comp (continuous_fst.div_const m)).mul
      (continuous_const.mul (continuous_psiBump'.comp (continuous_snd.div_const n)))
  let Q_bot : Set (ℝ × ℝ) := Set.Icc (-1.5 * m) (1.5 * m) ×ˢ Set.Icc (1.5 * n) (1.8 * n)
  have hQ_meas : MeasurableSet Q_bot := measurableSet_Icc.prod measurableSet_Icc
  have hopen_meas : ∀ t' ∈ C_faces, MeasurableSet (openTriProd (tri t')) := fun t' ht' => by
    -- `openTriProd = triAffineMap '' stdOpenTri`, or simply `IsOpen.measurableSet`!
    have hEq : openTriProd (tri t') = {p : ℝ × ℝ |
        0 < ((tri t' 1 - tri t' 0).re * (p.2 - (tri t' 0).im) -
             (tri t' 1 - tri t' 0).im * (p.1 - (tri t' 0).re)) ∧
        0 < ((tri t' 2 - tri t' 1).re * (p.2 - (tri t' 1).im) -
             (tri t' 2 - tri t' 1).im * (p.1 - (tri t' 1).re)) ∧
        0 < ((tri t' 0 - tri t' 2).re * (p.2 - (tri t' 2).im) -
             (tri t' 0 - tri t' 2).im * (p.1 - (tri t' 2).re))} := by
      ext ⟨x, y⟩
      simp only [openTriProd, openTriangle, Set.mem_setOf_eq]
      have hD : 0 < 2 * triSignedArea (tri t') := by linarith [harea t' ht']
      constructor
      · rintro ⟨a, b, c, ha, hb, hc, hsum, hz⟩
        have hre : x = a * (tri t' 0).re + b * (tri t' 1).re + c * (tri t' 2).re := by
          have := congrArg Complex.re hz; simpa [Complex.add_re, Complex.mul_re] using this
        have him : y = a * (tri t' 0).im + b * (tri t' 1).im + c * (tri t' 2).im := by
          have := congrArg Complex.im hz; simpa [Complex.add_im, Complex.mul_im] using this
        have h1 : (tri t' 1 - tri t' 0).re * (y - (tri t' 0).im) -
            (tri t' 1 - tri t' 0).im * (x - (tri t' 0).re) = c * (2 * triSignedArea (tri t')) := by
          simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
          have ha' : a = 1 - b - c := by linarith
          rw [ha'] at hre him; rw [hre, him]; ring
        have h2 : (tri t' 2 - tri t' 1).re * (y - (tri t' 1).im) -
            (tri t' 2 - tri t' 1).im * (x - (tri t' 1).re) = a * (2 * triSignedArea (tri t')) := by
          simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
          have hb' : b = 1 - a - c := by linarith
          rw [hb'] at hre him; rw [hre, him]; ring
        have h3 : (tri t' 0 - tri t' 2).re * (y - (tri t' 2).im) -
            (tri t' 0 - tri t' 2).im * (x - (tri t' 2).re) = b * (2 * triSignedArea (tri t')) := by
          simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
          have hc' : c = 1 - a - b := by linarith
          rw [hc'] at hre him; rw [hre, him]; ring
        exact ⟨by rw [h1]; positivity, by rw [h2]; positivity, by rw [h3]; positivity⟩
      · rintro ⟨hc, ha, hb⟩
        let D := 2 * triSignedArea (tri t')
        let a := ((tri t' 2 - tri t' 1).re * (y - (tri t' 1).im) -
                  (tri t' 2 - tri t' 1).im * (x - (tri t' 1).re)) / D
        let b := ((tri t' 0 - tri t' 2).re * (y - (tri t' 2).im) -
                  (tri t' 0 - tri t' 2).im * (x - (tri t' 2).re)) / D
        let c := ((tri t' 1 - tri t' 0).re * (y - (tri t' 0).im) -
                  (tri t' 1 - tri t' 0).im * (x - (tri t' 0).re)) / D
        refine ⟨a, b, c, div_pos ha hD, div_pos hb hD, div_pos hc hD, ?_, ?_⟩
        · simp only [a, b, c]; rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hD)]
          simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
        · apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
            apply mul_right_cancel₀ (ne_of_gt hD)
            have haD : a * D = (tri t' 2 - tri t' 1).re * (y - (tri t' 1).im) -
                (tri t' 2 - tri t' 1).im * (x - (tri t' 1).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hbD : b * D = (tri t' 0 - tri t' 2).re * (y - (tri t' 2).im) -
                (tri t' 0 - tri t' 2).im * (x - (tri t' 2).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hcD : c * D = (tri t' 1 - tri t' 0).re * (y - (tri t' 0).im) -
                (tri t' 1 - tri t' 0).im * (x - (tri t' 0).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hDval : D = ((tri t' 1).re - (tri t' 0).re) * ((tri t' 2).im - (tri t' 0).im) -
                ((tri t' 1).im - (tri t' 0).im) * ((tri t' 2).re - (tri t' 0).re) := by
              simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
            simp only [Complex.sub_re, Complex.sub_im] at haD hbD hcD
            linear_combination -((tri t' 0).re * haD + (tri t' 1).re * hbD + (tri t' 2).re * hcD) + x * hDval
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero]
            apply mul_right_cancel₀ (ne_of_gt hD)
            have haD : a * D = (tri t' 2 - tri t' 1).re * (y - (tri t' 1).im) -
                (tri t' 2 - tri t' 1).im * (x - (tri t' 1).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hbD : b * D = (tri t' 0 - tri t' 2).re * (y - (tri t' 2).im) -
                (tri t' 0 - tri t' 2).im * (x - (tri t' 2).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hcD : c * D = (tri t' 1 - tri t' 0).re * (y - (tri t' 0).im) -
                (tri t' 1 - tri t' 0).im * (x - (tri t' 0).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hDval : D = ((tri t' 1).re - (tri t' 0).re) * ((tri t' 2).im - (tri t' 0).im) -
                ((tri t' 1).im - (tri t' 0).im) * ((tri t' 2).re - (tri t' 0).re) := by
              simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
            simp only [Complex.sub_re, Complex.sub_im] at haD hbD hcD
            linear_combination -((tri t' 0).im * haD + (tri t' 1).im * hbD + (tri t' 2).im * hcD) + y * hDval
    rw [hEq]
    have hc1 : Continuous fun p : ℝ × ℝ =>
        (tri t' 1 - tri t' 0).re * (p.2 - (tri t' 0).im) -
        (tri t' 1 - tri t' 0).im * (p.1 - (tri t' 0).re) := by fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ =>
        (tri t' 2 - tri t' 1).re * (p.2 - (tri t' 1).im) -
        (tri t' 2 - tri t' 1).im * (p.1 - (tri t' 1).re) := by fun_prop
    have hc3 : Continuous fun p : ℝ × ℝ =>
        (tri t' 0 - tri t' 2).re * (p.2 - (tri t' 2).im) -
        (tri t' 0 - tri t' 2).im * (p.1 - (tri t' 2).re) := by fun_prop
    exact ((isOpen_lt continuous_const hc1).inter
      ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))).measurableSet
  -- Every triangle is bounded, so `h` is integrable on `openTriProd (tri t')`!
  have hint_tri : ∀ t' ∈ C_faces, IntegrableOn h (openTriProd (tri t')) volume := by
    intro t' ht'
    let M : ℝ := ‖tri t' 0‖ + ‖tri t' 1‖ + ‖tri t' 2‖ + 1
    have hsub : openTriProd (tri t') ⊆ Set.Icc (-M) M ×ˢ Set.Icc (-M) M := by
      rintro ⟨x, y⟩ ⟨a, b, c, ha, hb, hc, hsum, hz⟩
      have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ M := by
        rw [hz]
        calc ‖(a : ℂ) * tri t' 0 + (b : ℂ) * tri t' 1 + (c : ℂ) * tri t' 2‖
            ≤ ‖(a : ℂ) * tri t' 0 + (b : ℂ) * tri t' 1‖ + ‖(c : ℂ) * tri t' 2‖ := norm_add_le _ _
          _ ≤ ‖(a : ℂ) * tri t' 0‖ + ‖(b : ℂ) * tri t' 1‖ + ‖(c : ℂ) * tri t' 2‖ := by
              linarith [norm_add_le ((a : ℂ) * tri t' 0) ((b : ℂ) * tri t' 1)]
          _ = a * ‖tri t' 0‖ + b * ‖tri t' 1‖ + c * ‖tri t' 2‖ := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
          _ ≤ M := by
              have h1 : a ≤ 1 := by linarith
              have h2 : b ≤ 1 := by linarith
              have h3 : c ≤ 1 := by linarith
              simp only [M]
              nlinarith [norm_nonneg (tri t' 0), norm_nonneg (tri t' 1), norm_nonneg (tri t' 2)]
      have hx : |x| ≤ M := by
        simpa using le_trans (Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)) hnorm
      have hy : |y| ≤ M := by
        simpa using le_trans (Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)) hnorm
      exact ⟨abs_le.mp hx, abs_le.mp hy⟩
    exact (hh_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  -- Combine finite sum of integrals over disjoint open triangles into integral over `U = ⋃ t' ∈ C_faces, openTriProd (tri t')`!
  let U : Set (ℝ × ℝ) := ⋃ t' ∈ C_faces, openTriProd (tri t')
  have hsum_eq_U : ∑ t' ∈ C_faces, ∫ p in openTriProd (tri t'), h p = ∫ p in U, h p := by
    rw [integral_biUnion_finset C_faces hopen_meas (fun t₁ ht₁ t₂ ht₂ hne => hdisj t₁ ht₁ t₂ ht₂ hne) hint_tri]
  rw [hsum_eq_U]
  -- Show `U.indicator h =ᵐ[volume] Q_bot.indicator h`!
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion C_faces hopen_meas
  have hnull_bdry : volume (⋃ t' ∈ C_faces,
      ({p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ closedTriangle (tri t')} \ openTriProd (tri t'))) = 0 :=
    measure_biUnion_null_iff C_faces.countable_toSet |>.mpr fun t' ht' =>
      volume_closedTri_diff_openTri_eq_zero (tri t') (harea t' ht')
  have hae_eq : U.indicator h =ᵐ[volume] Q_bot.indicator h := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ⋃ t' ∈ C_faces,
      ({p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ closedTriangle (tri t')} \ openTriProd (tri t')))
      ?_ hnull_bdry
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    by_cases hpQ : p ∈ Q_bot
    · -- `p ∈ Q_bot`, so `p ∈ closedTriangle (tri t')` for some `t' ∈ C_faces`.
      -- If `p ∈ U`, indicators agree (contradicting `hp`), so `p ∉ openTriProd (tri t')`!
      obtain ⟨t', ht', hcl⟩ := hcover_bot p hpQ.1 hpQ.2
      have hp_notU : p ∉ U := by
        intro hpU; exact hp (by simp [Set.indicator_of_mem hpU, Set.indicator_of_mem hpQ])
      exact Set.mem_biUnion ht' ⟨hcl, fun ho => hp_notU (Set.mem_biUnion ht' ho)⟩
    · -- `p ∉ Q_bot`: if `p ∈ U`, then `p ∉ Q_top` by `hmiss_top`, so `h p = 0`!
      exfalso
      apply hp
      rw [Set.indicator_of_notMem hpQ]
      by_cases hpU : p ∈ U
      · rw [Set.indicator_of_mem hpU]
        rcases Set.mem_iUnion₂.mp hpU with ⟨t', ht', hpo⟩
        -- Show `h p = 0`!
        by_cases hx : p.1 ∈ Set.Icc (-1.5 * m) (1.5 * m)
        · have hy1 : ¬ (1.5 * n ≤ p.2 ∧ p.2 ≤ 1.8 * n) := fun hy => hpQ ⟨hx, hy⟩
          have hy2 : ¬ (6.2 * n ≤ p.2 ∧ p.2 ≤ 6.5 * n) := fun hy => hmiss_top t' ht' p hpo ⟨hx, hy⟩
          have hps : psiBump' (p.2 / n) = 0 := psiBump'_eq_zero_of_not_strips (p.2 / n)
            (fun h => hy1 ⟨(le_div_iff₀ hn).mp h.1, (div_le_iff₀ hn).mp h.2⟩)
            (fun h => hy2 ⟨(le_div_iff₀ hn).mp h.1, (div_le_iff₀ hn).mp h.2⟩)
          simp [h, hps]
        · have hx_out : 1 < |p.1 / m| := by
            rw [abs_div, abs_of_pos hm, one_lt_div hm]
            by_contra hle; push Not at hle
            have := abs_le.mp hle
            exact hx ⟨by linarith, by linarith⟩
          simp [h, phiBump, not_le.mpr hx_out]
      · rw [Set.indicator_of_notMem hpU]
  rw [← integral_indicator hU_meas, integral_congr_ae hae_eq]
  -- Evaluate `∫ p, Q_bot.indicator h p = m` via `integral_prod_mul`!
  have hQ_ind : Q_bot.indicator h = fun p : ℝ × ℝ =>
      (Set.Icc (-1.5 * m) (1.5 * m)).indicator (fun x => phiBump (x / m)) p.1 *
      (Set.Icc (1.5 * n) (1.8 * n)).indicator (fun y => (1 / n) * psiBump' (y / n)) p.2 := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ Set.Icc (-1.5 * m) (1.5 * m) <;> by_cases hy : y ∈ Set.Icc (1.5 * n) (1.8 * n)
    · have hmem : (x, y) ∈ Q_bot := ⟨hx, hy⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have hmem : (x, y) ∉ Q_bot := fun hm => hy hm.2
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy, mul_zero]
    · have hmem : (x, y) ∉ Q_bot := fun hm => hx hm.1
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx, zero_mul]
    · have hmem : (x, y) ∉ Q_bot := fun hm => hx hm.1
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx, zero_mul]
  rw [hQ_ind, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod_mul, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Icc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hIx : ∫ x in (-1.5 * m)..(1.5 * m), phiBump (x / m) = m := by
    have hsub := intervalIntegral.integral_comp_div (a := -1.5 * m) (b := 1.5 * m)
      (f := phiBump) (c := m) (ne_of_gt hm)
    have h1 : (-1.5 * m) / m = -1.5 := mul_div_cancel_right₀ (-1.5 : ℝ) (ne_of_gt hm)
    have h2 : (1.5 * m) / m = 1.5 := mul_div_cancel_right₀ (1.5 : ℝ) (ne_of_gt hm)
    rw [h1, h2, integral_phiBump_Icc, smul_eq_mul, mul_one] at hsub
    exact hsub
  have hIy : ∫ y in (1.5 * n)..(1.8 * n), (1 / n) * psiBump' (y / n) = 1 := by
    have hderiv : ∀ y ∈ Set.uIcc (1.5 * n) (1.8 * n),
        HasDerivAt (fun t => psiBump (t / n)) ((1 / n) * psiBump' (y / n)) y := by
      intro y _
      have hdiv : HasDerivAt (fun t : ℝ => t / n) (1 / n) y := (hasDerivAt_id y).div_const n
      convert (hasDerivAt_psiBump (y / n)).comp y hdiv using 1
      · funext t; rfl
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_psiBump'.comp (continuous_id.div_const n))).intervalIntegrable _ _)]
    have h1 : (1.8 * n) / n = 1.8 := mul_div_cancel_right₀ (1.8 : ℝ) (ne_of_gt hn)
    have h2 : (1.5 * n) / n = 1.5 := mul_div_cancel_right₀ (1.5 : ℝ) (ne_of_gt hn)
    rw [h1, h2, psiBump_eq_one_of_mem 1.8 (le_refl _) (by norm_num),
        psiBump_eq_zero_of_le 1.5 (le_refl _), sub_zero]
  rw [hIx, hIy, mul_one]

/-! ### 6. Edge Discretization Bound for Lemma 2.12 -/

/-- On a triangle `v` whose vertices all have `y ∈ [1.85 n, 6.15 n]` (so `psiBump (y / n) ≡ 1` on
`v`), the discretization error of replacing `f` by its barycenter value on side `j` is at most
`(4 / m) * triDiam v ^ 2`! -/
lemma edge_discretization_error_bound (v : Fin 3 → ℂ) (j : Fin 3) {m n : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hy : ∀ k : Fin 3, 1.8 * n ≤ (v k).im ∧ (v k).im ≤ 6.2 * n) :
    let g : ℝ × ℝ → ℝ := fun p => phiBump (p.1 / m) * psiBump (p.2 / n)
    let z_bary : ℂ := triBarycenter v
    |g (z_bary.re, z_bary.im) * (clockwiseSide v j).re -
      edgeLineInt g (v (j + 2)) (v (j + 1))| ≤ (4 / m) * triDiam v ^ 2 := by
  intro g z_bary
  have hdiam_nn : 0 ≤ triDiam v := by unfold triDiam; exact le_trans (norm_nonneg _) (le_max_left _ _)
  have hbary_im : 1.8 * n ≤ z_bary.im ∧ z_bary.im ≤ 6.2 * n := by
    simp only [z_bary, triBarycenter]
    have hEq : ((v 0 + v 1 + v 2) / 3).im = ((v 0).im + (v 1).im + (v 2).im) / 3 := by
      rw [Complex.div_ofNat_im]; simp
    rw [hEq]
    constructor <;> linarith [(hy 0).1, (hy 1).1, (hy 2).1, (hy 0).2, (hy 1).2, (hy 2).2]
  have hbary_psi : psiBump (z_bary.im / n) = 1 :=
    psiBump_eq_one_of_mem _ ((le_div_iff₀ hn).mpr hbary_im.1) ((div_le_iff₀ hn).mpr hbary_im.2)
  have hseg_psi : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      psiBump ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im / n) = 1 := by
    intro u hu
    have him_eq : (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im =
        (1 - u) * (v (j + 2)).im + u * (v (j + 1)).im := by
      simp [Complex.add_im, Complex.im_ofReal_mul]
    rw [him_eq]
    apply psiBump_eq_one_of_mem
    · rw [le_div_iff₀ hn]; nlinarith [(hy (j + 2)).1, (hy (j + 1)).1, hu.1, hu.2]
    · rw [div_le_iff₀ hn]; nlinarith [(hy (j + 2)).2, (hy (j + 1)).2, hu.1, hu.2]
  -- Lipschitz bound `|phiBump (x₁/m) - phiBump (x₂/m)| ≤ (4 / m) * |x₁ - x₂|` by MVT!
  have hlip : ∀ x₁ x₂ : ℝ, |phiBump (x₁ / m) - phiBump (x₂ / m)| ≤ (4 / m) * |x₁ - x₂| := by
    intro x₁ x₂
    have hhd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => phiBump (t / m)) (phiBump' (x / m) * (1 / m)) x := fun x => by
      have hdiv : HasDerivAt (fun t : ℝ => t / m) (1 / m) x := (hasDerivAt_id x).div_const m
      exact (hasDerivAt_phiBump (x / m)).comp x hdiv
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t : ℝ => phiBump (t / m)) (s := Set.univ) (C := 4 / m)
      (fun x _ => (hhd x).differentiableAt)
      (fun x _ => by
        rw [(hhd x).deriv, Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_of_pos hm]
        have h4 := abs_phiBump'_le_four (x / m)
        have hinv : 0 ≤ 1 / m := by positivity
        have hle : |phiBump' (x / m)| * (1 / m) ≤ 4 * (1 / m) := mul_le_mul_of_nonneg_right h4 hinv
        simpa [div_eq_mul_inv] using hle)
      convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)
    simpa [Real.norm_eq_abs] using hmv
  -- Every point on the segment `[v (j+2), v (j+1)]` is within `triDiam v` of `z_bary`!
  have hdist_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |z_bary.re - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).re| ≤ triDiam v := by
    intro u hu
    have hside : ∀ a b : Fin 3, ‖v a - v b‖ ≤ triDiam v := by
      intro a b
      unfold triDiam
      fin_cases a <;> fin_cases b
      · simp [hdiam_nn]
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [norm_sub_rev]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [norm_sub_rev]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · simp [hdiam_nn]
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [norm_sub_rev]; exact le_max_left _ _
      · simp [hdiam_nn]
    have hre_le := Complex.abs_re_le_norm (z_bary - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)))
    refine le_trans (by simpa only [Complex.sub_re] using hre_le) ?_
    have hEq : z_bary - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)) =
        (1 / 3 : ℂ) * ((v j - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
                       (v (j + 1) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
                       (v (j + 2) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)))) := by
      unfold z_bary triBarycenter
      fin_cases j
      · change (v 0 + v 1 + v 2) / 3 - _ = (1 / 3 : ℂ) * ((v 0 - _) + (v 1 - _) + (v 2 - _)); ring
      · change (v 0 + v 1 + v 2) / 3 - _ = (1 / 3 : ℂ) * ((v 1 - _) + (v 2 - _) + (v 0 - _)); ring
      · change (v 0 + v 1 + v 2) / 3 - _ = (1 / 3 : ℂ) * ((v 2 - _) + (v 0 - _) + (v 1 - _)); ring
    have hpt_le : ∀ k : Fin 3,
        ‖v k - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))‖ ≤ triDiam v := by
      intro k
      have hconv : v k - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)) =
          ((1 - u : ℝ) : ℂ) * (v k - v (j + 2)) + (u : ℂ) * (v k - v (j + 1)) := by push_cast; ring
      rw [hconv]
      calc ‖((1 - u : ℝ) : ℂ) * (v k - v (j + 2)) + (u : ℂ) * (v k - v (j + 1))‖
          ≤ ‖((1 - u : ℝ) : ℂ) * (v k - v (j + 2))‖ + ‖(u : ℂ) * (v k - v (j + 1))‖ := norm_add_le _ _
        _ = (1 - u) * ‖v k - v (j + 2)‖ + u * ‖v k - v (j + 1)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1]
        _ ≤ (1 - u) * triDiam v + u * triDiam v := by
            nlinarith [hside k (j + 2), hside k (j + 1), hu.1, hu.2]
        _ = triDiam v := by ring
    calc ‖z_bary - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))‖
        = ‖(1 / 3 : ℂ) * ((v j - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
                          (v (j + 1) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
                          (v (j + 2) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))))‖ :=
            congrArg norm hEq
      _ = (1 / 3 : ℝ) * ‖(v j - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
                          (v (j + 1) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
                          (v (j + 2) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)))‖ := by
            rw [norm_mul]; norm_num
      _ ≤ triDiam v := by
            have htri1 := norm_add_le
              ((v j - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))) +
               (v (j + 1) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1))))
              (v (j + 2) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)))
            have htri2 := norm_add_le
              (v j - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)))
              (v (j + 1) - (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)))
            linarith [hpt_le j, hpt_le (j + 1), hpt_le (j + 2)]
  -- Combine `edgeLineInt` with the constant integral `g(z_bary) = ∫_0^1 g(z_bary) du`!
  have hcw_le : |(clockwiseSide v j).re| ≤ triDiam v := by
    refine le_trans (Complex.abs_re_le_norm _) ?_
    unfold clockwiseSide triDiam
    fin_cases j
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  unfold edgeLineInt
  have hfact : g (z_bary.re, z_bary.im) * (clockwiseSide v j).re -
      (v (j + 1) - v (j + 2)).re * ∫ u in (0 : ℝ)..1,
        g ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).re,
           (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im) =
      (clockwiseSide v j).re * ∫ u in (0 : ℝ)..1,
        (g (z_bary.re, z_bary.im) -
         g ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).re,
            (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im)) := by
    have hconst : ∫ _u in (0 : ℝ)..1, g (z_bary.re, z_bary.im) = g (z_bary.re, z_bary.im) := by simp
    have hseg_cont : Continuous (fun u : ℝ => ((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)) := by
      fun_prop
    have hint_seg : IntervalIntegrable (fun u : ℝ =>
        g ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).re,
           (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold g
      exact (continuous_phiBump.comp ((Complex.continuous_re.comp hseg_cont).div_const m)).mul
        (continuous_psiBump.comp ((Complex.continuous_im.comp hseg_cont).div_const n))
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_seg, hconst]
    unfold clockwiseSide; ring
  rw [hfact, abs_mul]
  have hint_bd : |∫ u in (0 : ℝ)..1, (g (z_bary.re, z_bary.im) -
      g ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).re,
         (((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im))| ≤ (4 / m) * triDiam v := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (4 / m) * triDiam v)
      (a := 0) (b := 1) fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
        change ‖phiBump (z_bary.re / m) * psiBump (z_bary.im / n) -
          phiBump ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).re / m) *
          psiBump ((((1 - u : ℝ) : ℂ) * v (j + 2) + (u : ℂ) * v (j + 1)).im / n)‖ ≤ _
        rw [Real.norm_eq_abs, hbary_psi, hseg_psi u huIcc, mul_one, mul_one]
        exact le_trans (hlip _ _) (mul_le_mul_of_nonneg_left (hdist_le u huIcc) (by positivity))
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
    exact hle
  calc |(clockwiseSide v j).re| * |∫ u in (0 : ℝ)..1, _|
      ≤ triDiam v * ((4 / m) * triDiam v) :=
        mul_le_mul hcw_le hint_bd (abs_nonneg _) hdiam_nn
    _ = (4 / m) * triDiam v ^ 2 := by ring

end PercolationRSW
