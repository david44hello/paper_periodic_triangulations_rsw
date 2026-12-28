-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveApproach
public import PercolationRSW.GuardedPacking
public import PercolationRSW.SwitchProbability

@[expose] public section

/-!
# The remaining switching construction is local

Use a single enlarged quadrilateral for a packing at scale R. The exterior
paths have already been paid for, including the shift of center, the change
in scale, the exact outer exits, and their entire inner approach within the
chosen sectors. Only the construction in a disk of radius 2r around their
common center remains.
-/

namespace PercolationRSW.FiveQuad.Aim

open MeasureTheory PeriodicTriangulation FiveArmSwitch SwitchProbability
open Annular RadialArm

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {y : ℂ} {I : Fin 5 → AngleArc}

/-- Inner mouths and permitted regions for the five paths. Their interiors
are allowed to interlace outside the protected inner collar. -/
def exteriorData (T : PeriodicTriangulation) (r R : ℝ) (y : ℂ) (I : Fin 5 → AngleArc) :
    Exterior (domain T R) (ends T R) where
  mouth i := mouth T (18*r/5) y (I (i-1))
  lane i := lane T (18*r/5) y (I (i-1))
  geometry l := ∀ i, ∃ h : 2 ≤ (l i).length,
    (l i)[0] ∈ mouth T (18*r/5) y (I (i-1)) ∧ R ≤ ‖T.pos (l i)[(l i).length-1]-y‖ ∧
    (l i)[(l i).length-1] ∈ target T R i ∧
    (i = 1 ∨ i = 3 → ∀ z ∈ l i, z ∉ low T R)

theorem routes_subset :
    approaches T (18*r/5) R y I ⊆ (exteriorData T r R y I).event := by
  rintro ω ⟨l, hl, hd⟩
  refine ⟨l, fun i => ⟨(hl i).length, (hl i).start, (hl i).reaches, (hl i).finish,
    (hl i).safe⟩, ?_, hd⟩
  intro i
  have hn := (hl i).length
  refine ⟨List.ne_nil_of_length_pos (by omega), ?_, ?_, (hl i).walk, (hl i).inside⟩
  · rw [List.head_eq_getElem]
    exact (hl i).start
  · rw [List.getLast_eq_getElem]
    exact (hl i).finish.1

/-- Geometric input at the inner scale. No probability comparison is
requested. All five trials have a common bound on the number and aspect
ratios of their rectangles, and a common lower bound on their size. -/
def LocalSwitch (T : PeriodicTriangulation) : Prop :=
  ∃ (I : Fin 5 → AngleArc) (η s : ℝ) (b : Budget), IsSeparatedArcs η I ∧ η < 1/20 ∧
    ∀ {r R : ℝ}, s ≤ r → 2560*r ≤ R → ∀ y : ℂ, ‖y‖ ≤ R/100 →
      Nonempty (Construction (exteriorData T r R y I) (openDisk y (2*r)) b r)

theorem LocalSwitch.mass (h : LocalSwitch T) (hBR : BollobasRiordanLR T)
    (hg : GuardedData T) : MassAt T 64 := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  obtain ⟨I, η, u, b, hi, hη, hc⟩ := h
  obtain ⟨q, s, hq, hs, he⟩ := exterior hBR hg hi hη
  obtain ⟨a, f, _, hf, hrsw⟩ := critical_uniform_rsw_of_br T hBR
  have hp := (hf b.aspect b.aspect_pos).1
  let d := f b.aspect ^ b.count
  have hd : 0 < d := pow_pos hp _
  refine ⟨d^5 * q, max s (max u (max (T.dMax + T.dLambda) (a / b.scale))), by positivity, ?_⟩
  intro r R hr hR x hx
  simp only [max_le_iff] at hr
  obtain ⟨hsr, hur, hmesh, hscale⟩ := hr
  have hr' := zero_lt_one.trans_le (hs.trans hsr)
  have hl : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hm := T.dMax_pos
  obtain ⟨y, hy, hex⟩ := he hsr hR x hx
  have hy' : ‖y‖ ≤ 64*R/100 := by
    have ha := hx (show x ∈ openDisk x (4*r) by simp [openDisk,hr'])
    change ‖x-0‖ < R/2 at ha
    rw [sub_zero] at ha
    have hh := norm_add_le (y-x) x
    rw [sub_add_cancel] at hh
    linarith
  obtain ⟨C⟩ := hc (R := 64*R) hur (by linarith) y hy'
  have hprice : Prices T halfParam b r d :=
    prices_of_rsw hrsw (by rw [mul_comm]; exact (div_le_iff₀ b.scale_pos).mp hscale)
  have hprob := C.product hprice hd.le (crosses T (by linarith))
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  rw [mul_assoc, mul_comm (d^5)]
  refine (mul_le_mul_of_nonneg_right (hex.trans (measureReal_mono routes_subset))
    (pow_nonneg hd.le 5)).trans (hprob.trans (measureReal_mono ?_))
  rintro ω ⟨_, v, hv, hw⟩
  refine ⟨v, ?_, hw⟩
  change ‖T.pos v-y‖ < 2*r at hv
  change ‖T.pos v-x‖ < 4*r
  have ht := norm_add_le (T.pos v-y) (y-x)
  rw [sub_add_sub_cancel] at ht
  linarith

end

end PercolationRSW.FiveQuad.Aim

namespace PercolationRSW

/-- Main implication after all packing and exterior comparisons. Both
remaining construction hypotheses belong to the present argument. -/
theorem theorem_1_1_of_separation_and_local_switch (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (hg : Annular.GuardedData T) (hs : FiveQuad.Aim.LocalSwitch T) :
    Theorem_1_1_Statement T := by
  have hr := thm_thm_2_13_all_scales_rsw T hBR
  have hl : Annular.LongArmData T := hg.long hBR
  have hf := (hs.mass hBR hg).critical (by norm_num) hBR hl (hg.cells hBR)
  exact ⟨hr, thm_prop_2_14_part1_one_arm_decay T hr, hf,
    Garban.Grid.Ports.strict hBR hReimer hf hl, hl.critical hBR⟩

end PercolationRSW
