-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatChoice

@[expose] public section

/-!
# Locality before choosing the probabilistic scales

The radius bound alone suffices, even when there are too few annuli for
the probability estimate. Use the absolute value of the parameter for
the supporting balls to cover the full real-power convention.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli PeriodicTriangulation ArmSeparation
open scoped Classical

variable {T : PeriodicTriangulation} {D : Strip T} {η : ℝ}

/-- A common support for all cutoffs without a lower scale assumption. -/
theorem Strip.Catalogue.good_dep_abs (K : D.Catalogue) (hη : |η| ≤ 1) (m : ℕ) :
    DependsOnFinset (K.good m η) (K.guardSites |η|) := by
  have dep {z : ℂ} (hz : z ∈ K.guardCenters) {a u : ℝ} {c : Bool} (hu : 1/16 ≤ u) :
      DependsOnFinset (band T c z a (rad η D.M u)) (K.guardSites |η|) := by
    have hpow := ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow η u)).trans
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg η) hη (by norm_num) hu)
    have hb : rad η D.M u ≤ rad |η| D.M (1/16) :=
      mul_le_mul_of_nonneg_right hpow D.pos.le
    intro σ τ he
    refine band_dep σ τ (fun v hv => he v (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩)))
    obtain ⟨h, _, hr⟩ := Finset.mem_filter.mp hv
    obtain ⟨w, hw⟩ := Square.incident_of_ball h
    exact T.mem_ballVertsFinset_of_adj _ _ hw (by linarith [norm_nonneg (T.pos v - z)])
  have corners_on {z : ℂ} (hz : z ∈ K.guardCenters) :
      DependsOnFinset (corners T z η D.M) (K.guardSites |η|) :=
    fun σ τ he => and_congr (dep hz (by norm_num : (1/16 : ℝ) ≤ 3/32) σ τ he)
      (dep hz le_rfl σ τ he)
  have triple_on {z : ℂ} (hz : z ∈ K.guardCenters) (c : Bool) :
      DependsOnFinset (triple T c z η D.M) (K.guardSites |η|) :=
    fun σ τ he => and_congr (and_congr (dep hz (by norm_num : (1/16 : ℝ) ≤ 3/8) σ τ he)
      (dep hz (by norm_num : (1/16 : ℝ) ≤ 1/4) σ τ he))
      (dep hz (by norm_num : (1/16 : ℝ) ≤ 3/4) σ τ he)
  intro σ τ he
  refine and_congr (and_congr (not_congr (K.overflow_dep m |η| σ τ he))
    (and_congr (corners_on (z := ⟨D.b, D.c⟩) ?_ σ τ he)
      (corners_on (z := ⟨D.b, D.d⟩) ?_ σ τ he))) (not_congr ?_)
  · simp [guardCenters]
  · simp [guardCenters]
  simp only [missed, Set.mem_iUnion]
  refine exists_congr fun j => exists_congr fun a =>
    and_congr ((logAt T K.family j a).dep σ τ ?_) (not_congr ?_)
  · intro v hv
    obtain ⟨i, hi⟩ := Family.sites_mem.mp (show v ∈ K.family.sites a.2 from hv)
    exact he v (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hi⟩))
  · have hz : T.pos (K.family.tip (a.2 (Fin.last _)).1) ∈ K.guardCenters :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
    exact fresh_dep (logAt T K.family j a).seen (triple_on hz (logAt T K.family j a).color)
      σ τ (fun v hv => he v (Finset.mem_sdiff.mp hv).1)

private theorem abs_sixteenth (x : ℝ) : |x|^(1/16 : ℝ) ≤ 2 * x^(1/16 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.rpow_nonneg hx (1/16)]
  have hc : 1/2 ≤ Real.cos (1/16 * Real.pi) := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  rw [Real.rpow_def_of_neg hx, Real.rpow_def_of_pos (abs_pos.mpr hx.ne), Real.log_abs]
  linarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (Real.log x * (1/16))).le]

variable {out : Bool} {R t : ℝ} {f : Face}

/-- The radius condition by itself, for any panel and any real parameter. -/
theorem Panel.good_local_of_radius (P : Panel T out R t f) (K : P.D.Catalogue)
    (hη : rad η (8*R) (1/16) ≤ t/10) (m : ℕ) :
    ∃ S : Finset T.V, DependsOnFinset (K.good m η) S ∧
      ∀ v ∈ S, R - 9*t ≤ box (T.pos v) ∧ box (T.pos v) ≤ R + 9*t := by
  let U := f.moved out R T
  have hm := P.D.pos
  have hab : P.D.a + 20*U.dMax ≤ P.D.b := P.D.deep
  have ht : 0 < t := by
    have hb : P.D.b ≤ 8*R := by
      rw [Strip.b, outer, P.scale, f.mesh]
      linarith [P.D.shift.1, T.dMax_pos]
    linarith [P.inner.1, U.dMax_pos]
  have hb : rad |η| P.D.M (1/16) ≤ t/5 := by
    rw [← P.scale, rad] at hη
    unfold rad
    linarith [mul_le_mul_of_nonneg_right (abs_sixteenth η) hm.le]
  have hu : |η| ≤ 1 := by
    by_contra! h
    have hpow := Real.one_le_rpow h.le (by norm_num : (0 : ℝ) ≤ 1/16)
    unfold rad at hb
    linarith [mul_le_mul_of_nonneg_right hpow hm.le, P.D.left, P.inner.2, P.scale]
  refine ⟨K.guardSites |η|, K.good_dep_abs hu m, fun v hv => ?_⟩
  have belt {u : T.V} (h : u ∈ P.D.belt) :
      P.D.a ≤ (U.pos u).re ∧ (U.pos u).re ≤ P.D.b ∧
        P.D.c ≤ (U.pos u).im ∧ (U.pos u).im ≤ P.D.d :=
    ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  rcases Finset.mem_union.mp hv with hs | hs
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    have hv' := (K.seen i v).mp hi
    apply P.near_box ht (belt (hv'.elim (fun h => K.drawing.buffered i h)
      ((K.drawing.proper i).inside v)))
    rw [← f.position]
    simpa [U, box] using (show 0 ≤ t/5 by linarith)
  obtain ⟨z, hz, hv'⟩ := Finset.mem_biUnion.mp hs
  have hr : ‖U.pos v - z‖ ≤ rad |η| P.D.M (1/16) := (Finset.mem_filter.mp hv').2
  refine P.near_box ht (z := z) ?_ ?_
  · have hx : P.D.a ≤ P.D.b := by linarith [U.dMax_pos]
    have hy : P.D.c ≤ P.D.d := by linarith [P.D.wide, (f.moved out R T).dMax_pos]
    simp only [Strip.Catalogue.guardCenters, Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | rfl | ⟨i, _, rfl⟩
    · exact ⟨hx, le_rfl, le_rfl, hy⟩
    · exact ⟨hx, le_rfl, hy, le_rfl⟩
    · exact belt ((K.drawing.proper i).inside _ (K.family.onPath i))
  · rw [← f.position]
    exact max_le ((Complex.abs_re_le_norm _).trans (hr.trans hb))
      ((Complex.abs_im_le_norm _).trans (hr.trans hb))

end PercolationRSW.ArmSweep.Flat
