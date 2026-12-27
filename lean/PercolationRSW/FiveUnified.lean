-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveMass
public import PercolationRSW.FiveWitness

@[expose] public section

/-!
# A single switch hypothesis suffices for both bulk estimates

The packing and covering calculations use the same quadrilateral and the
same five sets of permitted endpoints. In the reverse estimate the arms
are recorded only as restrictions with possible ordered continuations.
-/

namespace PercolationRSW.FiveQuad

open MeasureTheory PeriodicTriangulation FiveArmSwitch

variable {T : PeriodicTriangulation}

theorem central_lower {K p r R s : ℝ}
    (h : ∀ x, Annular.Join halfParam x (armEvent T word5Poly x) s K)
    (hs : 4*T.dMax ≤ s) (hK : 1 ≤ K) (hr : s ≤ r) (hR : 40*r ≤ R)
    (hp : 0 < p) (hE : p ≤ T.critMeasure.real
      (switchIn (domain T R) (ends T R) true (openDisk 0 (R/10)))) :
    p / (16*K) * (r/R)^2 ≤ alphaArm T halfParam word5Poly r R := by
  have hd := T.dMax_pos
  have hr₀ : 0 < r := by linarith
  have hR₀ : 0 < R := by linarith
  have hK₀ : 0 < K := by linarith
  obtain ⟨m, hm, hsize, y, hcover⟩ := FiveArmCover.exists_disk_cover hr₀ (by linarith : r ≤ R)
  let B := fun i => Annular.block (y i) (armEvent T word5Poly (y i)) r R
  have hsub : switchIn (domain T R) (ends T R) true (openDisk 0 (R/10)) ⊆ ⋃ i, B i := by
    rintro ω ⟨v, hv, hω⟩
    change ‖T.pos v - 0‖ < R/10 at hv
    have hmem : T.pos v ∈ openDisk 0 (3 * R/4) := by
      change ‖T.pos v - 0‖ < 3 * R / 4
      linarith
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hmem)
    rw [sub_zero] at hv
    exact Set.mem_iUnion.mpr ⟨i, switch_block (by linarith) (hs.trans hr) hR hω hv hi⟩
  have hprob (i) : T.critMeasure.real (B i) ≤ K * alphaArm T halfParam word5Poly r R :=
    ((h _).compare hs hr (by linarith : 2*r ≤ R)).trans
      (mul_le_mul_of_nonneg_left (Garban.arm_le_alpha word5Poly (y i) (by linarith : r < R)) hK₀.le)
  refine le_trans ?_ (arm_lower_of_union_cover T halfParam hm hK₀ B hE hsub hprob)
  calc
    _ = p / (K * (16 * (R/r)^2)) := by field_simp
    _ ≤ _ := by gcongr

theorem MassAt.lower {d : ℝ} (h : MassAt T d) (hd : 1 ≤ d) (hBR : BollobasRiordanLR T)
    (hlong : Annular.LongArmData T) :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ {r R : ℝ}, s ≤ r → r ≤ R →
      c * (r/R)^2 ≤ alphaArm T halfParam word5Poly r R := by
  obtain ⟨s, K, hs, hk, hj⟩ := five_join hlong hBR
  obtain ⟨p, a, hp, hE⟩ := h.central hd hBR
  obtain ⟨q, _, b, hq, _, _, hshort⟩ :=
    critical_five_arm_comparable_of_rsw T (thm_thm_2_13_all_scales_rsw T hBR)
  have hK : 0 < K := by linarith
  refine ⟨min q (p/(16*K)), max 1 (max a (max b s)), by positivity, le_max_left _ _, ?_⟩
  intro r R hr hR
  simp only [max_le_iff] at hr
  rcases le_total R (40*r) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hshort hr.2.2.1 hR h).1
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (central_lower hj hs hk hr.2.2.2 h hp
        (hE R (hr.2.1.trans hR) (by linarith [hr.1])))

theorem Mass.lower (h : Mass T) (hBR : BollobasRiordanLR T)
    (hlong : Annular.LongArmData T) :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ {r R : ℝ}, s ≤ r → r ≤ R →
      c * (r/R)^2 ≤ alphaArm T halfParam word5Poly r R :=
  h.one.lower le_rfl hBR hlong

theorem MassAt.critical {d : ℝ} (h : MassAt T d) (hd : 1 ≤ d) (hBR : BollobasRiordanLR T)
    (hlong : Annular.LongArmData T) (hcells : CriticalFive.Cells T) :
    CriticalFiveArmStatement T := by
  obtain ⟨c, a, hc, ha, hl⟩ := h.lower hd hBR hlong
  obtain ⟨C, b, _, _, hu⟩ := h.upper hd
  obtain ⟨D, d, _, _, hh⟩ := CriticalFive.half hBR hcells
  let B := max c (max C D)
  refine ⟨c, B, max a (max b d), hc, le_max_left _ _, ha.trans (le_max_left _ _), ?_⟩
  intro r R hr hR
  simp only [max_le_iff] at hr
  have hc' := hl hr.1 hR
  have hC : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hD : D ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hC' := (hu hr.2.1 hR).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  rw [ArmRecoding.alphaArm_word5PolyDual]
  refine ⟨hc', hC', hc', hC', ?_⟩
  intro φ
  rw [ArmRecoding.alphaHalfPlane_word2WB, ArmRecoding.alphaHalfPlane_word3WBW]
  obtain ⟨h₂, h₃⟩ := hh _ _ hr.2.2 hR φ
  have hpos : 0 ≤ r := by linarith [hr.1]
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right hD (div_nonneg hpos (hpos.trans hR)))
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  exact ⟨h₂', h₂', h₃', h₃'⟩

theorem Mass.critical (h : Mass T) (hBR : BollobasRiordanLR T)
    (hlong : Annular.LongArmData T) (hcells : CriticalFive.Cells T) :
    CriticalFiveArmStatement T :=
  h.one.critical le_rfl hBR hlong hcells

end PercolationRSW.FiveQuad

namespace PercolationRSW

/-- Conditional version with the two five-arm constructions replaced by
one local switching estimate in the specified quadrilateral. The critical
bulk estimates in both directions follow from that same estimate. -/
theorem theorem_1_1_of_three_constructions (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (hlong : Annular.LongArmData T) (hlocal : FiveQuad.Mass T)
    (hcells : CriticalFive.Cells T) : Theorem_1_1_Statement T := by
  have h := thm_thm_2_13_all_scales_rsw T hBR
  have hfive := hlocal.critical hBR hlong hcells
  exact ⟨h, thm_prop_2_14_part1_one_arm_decay T h, hfive,
    Garban.Grid.Ports.strict hBR hReimer hfive hlong, hlong.critical hBR⟩

end PercolationRSW
