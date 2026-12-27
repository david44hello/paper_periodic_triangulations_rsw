-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SingleArm
public import PercolationRSW.HalfBarrierBuild
public import PercolationRSW.HalfBarrierHit
public import PercolationRSW.MainStatements

@[expose] public section

/-!
# Critical Proposition 2.16 for one arm

Both domains, arbitrary admissible inner and outer windows, both colors,
uniform in the center and in the orientation of the half-plane.
-/

namespace PercolationRSW.Annular
open MeasureTheory

variable {T : PeriodicTriangulation}

theorem barrier_transverse {φ t r : ℝ} {c : Bool} (hr : 100 * T.dMax ≤ r) :
    barrierEvent T φ (axis φ t) c r ⊆ transverse T (rotHalfPlane φ) c (axis φ t) r := by
  rintro ω ⟨l, h⟩
  have hit := fun (k : List T.V) => h.hit (k := k) (RadialArm.on_boundary φ t) hr
  obtain ⟨hl, hw, hc, hi, _⟩ := h
  refine ⟨l, by omega, hw, ?_, hi, hit⟩
  intro v hv
  obtain ⟨hcol, hlo, hhi⟩ := hc v hv
  exact ⟨hcol, by linarith [T.dMax_pos], by linarith [T.dMax_pos]⟩

theorem transverse_of_rsw (h : AllScalesRSWStatement T) : TransverseBounds T := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  obtain ⟨c, r₀, d, hq, _, hrect, hd, _, hcir⟩ := h
  obtain ⟨b, s, hb, _, hs, hbar⟩ := uniform_barrierEvent_lower T hrect hq
  refine ⟨min d b, max (3 * r₀ 7) s, lt_min hd hb, ?_⟩
  intro color r hr
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  constructor
  · intro x
    exact ((min_le_left _ _).trans (hcir color x r hr₁)).trans
      (measureReal_mono circuit_transverse)
  · intro φ t
    exact ((min_le_right _ _).trans (hbar φ t _ color r rfl hr₂)).trans
      (measureReal_mono (barrier_transverse (hs.trans hr₂)))

theorem single_arm_of_rsw (h : AllScalesRSWStatement T) : CriticalArmAt T 1 := by
  refine single_arm_of_crossings ?_ (transverse_of_rsw h)
  obtain ⟨c, r₀, _, hq, _, hrect, _⟩ := h
  intro ρ hρ
  exact ⟨c ρ, r₀ ρ, (hq ρ hρ).1, fun θ r x hr => (hrect ρ θ r x hρ hr).1⟩

/-- No separate assumptions on arm events, crossings in half-annuli, or
the enumeration of sites enter this result. -/
theorem single_arm_of_br (h : BollobasRiordanLR T) : CriticalArmAt T 1 :=
  single_arm_of_rsw (thm_thm_2_13_all_scales_rsw T h)

/-- Splitting the statement by length leaves exactly the words of
length at least two once RSW has been established. -/
theorem critical_arm_sep_iff_many (h : AllScalesRSWStatement T) :
    CriticalArmSepQMStatement T ↔ ∀ j : ℕ, 2 ≤ j → CriticalArmAt T j := by
  refine ⟨fun h j hj => h (by omega : 0 < j), ?_⟩
  intro hm j hj
  rcases eq_or_lt_of_le (show 1 ≤ j from hj) with he | he
  · subst j
    exact single_arm_of_rsw h
  · exact hm j he

end PercolationRSW.Annular
