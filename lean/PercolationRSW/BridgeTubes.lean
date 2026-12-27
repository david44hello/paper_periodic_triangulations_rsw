-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LongArms

@[expose] public section

/-!
# Radial bridges between prepared arm configurations

The ratio allowed here accommodates dropping either or both short pieces.
The crossing need only follow a narrow strip. It will meet the previously
placed circuits by passing close to their centers.
-/

namespace PercolationRSW.RadialArm

open MeasureTheory PeriodicTriangulation

variable {T : PeriodicTriangulation} {δ a b : ℝ}

theorem bridge_tubes (hBR : BollobasRiordanLR T) (hd : 0 < δ) :
    ∃ q s : ℝ, 0 < q ∧ 100*T.dMax ≤ s ∧ ∀ {a b : ℝ}, s ≤ a → a ≤ b →
      b ≤ 1048576 * a → ∀ (θ : ℝ) (x : ℂ) (c : Bool),
      q ≤ T.critMeasure.real (event T (tube θ x (3*a/4) (δ*a)) c x (3*a/4) (5*b/4)) := by
  obtain ⟨s, f, hs, hf, hbox⟩ := critical_uniform_rsw_of_br T hBR
  have hl : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hT := T.dMax_pos
  have hs₀ : 0 < s := by linarith
  let ρ : ℝ := 134217728 / min δ 1
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ * min δ 1 = 134217728 := by
    have := lt_min hd zero_lt_one
    unfold ρ
    field_simp
  have hbig : 134217728 ≤ ρ := by
    linarith [mul_le_mul_of_nonneg_left (min_le_right δ 1) hρ.le]
  have hthin : 134217728 ≤ ρ * δ := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left δ 1) hρ.le]
  refine ⟨f ρ, max (100*T.dMax) (ρ*s), (hf ρ hρ).1, le_max_left _ _, ?_⟩
  intro a b ha hab hba θ x c
  obtain ⟨ha', hscale⟩ := max_le_iff.mp ha
  have ha₀ : 0 < a := by linarith
  let R := 5*b/4
  have hR : a ≤ R := by unfold R; linarith
  have hw : s ≤ R / ρ := (le_div_iff₀ hρ).mpr (by rw [mul_comm]; linarith)
  have ht : R / ρ ≤ 3*a/4 / 16 := (div_le_iff₀ hρ).mpr (by
    unfold R
    linarith [mul_le_mul_of_nonneg_right hbig ha₀.le])
  have hδ : R / ρ ≤ δ*a := (div_le_iff₀ hρ).mpr (by
    unfold R
    linarith [mul_le_mul_of_nonneg_right hthin ha₀.le])
  have he : ρ * (R/ρ) = R := by field_simp
  have hb := (hbox R).2.2 ρ (R/ρ) θ (center θ x (3*a/4) R)
    hρ hw (by linarith) (by rw [he]; linarith) he.le
  rw [he] at hb
  have hcross : f ρ ≤ T.critMeasure.real (crossing T c θ x (3*a/4) R (R/ρ)) := by
    cases c
    · exact hb.2.2.1
    · exact hb.1
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  apply hcross.trans
  refine measureReal_mono ?_
  apply (crossing_subset_tube (by linarith) ht (by linarith : 3*a/4 ≤ R)).trans
  exact mono_domain (fun _ h => ⟨h.1, h.2.trans hδ⟩)

end PercolationRSW.RadialArm
