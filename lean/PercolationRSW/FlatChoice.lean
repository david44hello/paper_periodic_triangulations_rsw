-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import PercolationRSW.FlatFaces
public import PercolationRSW.FlatMarks

@[expose] public section

/-!
# Choosing the two cuts of a panel

The two levels avoid all vertex abscissas in the moved frame, including
those of isolated vertices. The guard support is measured in the original
frame, so the same square annulus works for either direction and any face.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli PeriodicTriangulation

private theorem avoid_range {V : Type} [Countable V] (x : V → ℝ) {a b : ℝ} (h : a < b) :
    ∃ u ∈ Set.Ioo a b, ∀ v, x v ≠ u := by
  obtain ⟨u, hu, hab⟩ := ((Set.countable_range x).dense_compl ℝ).exists_between h
  exact ⟨u, hab, fun v he => hu ⟨v, he⟩⟩

/-- Independent generic choices for the entrance level and exit displacement. -/
theorem panel_nonempty (T : PeriodicTriangulation) (out : Bool) (R t : ℝ) (f : Face)
    (hs : Size T R t) : Nonempty (Panel T out R t f) := by
  let U := f.moved out R T
  have hmesh : 100 * U.dMax ≤ t := by simpa only [U, Face.mesh] using hs.mesh
  have ht : 0 < t := by linarith [U.dMax_pos]
  obtain ⟨hlo, hhi, hlen⟩ := f.interval out R (by linarith [hs.small])
  obtain ⟨a, ⟨ha, ha'⟩, ga⟩ := avoid_range (fun v => (U.pos v).re)
    (show 8*R - 6*t < 8*R - 5*t by linarith)
  obtain ⟨ε, ⟨he, he'⟩, ge⟩ := avoid_range
    (fun v => 8*R - 4*U.dMax - (U.pos v).re) U.dMax_pos
  refine ⟨⟨⟨8*R, ε, a, f.lo out R + 12*t, f.hi out R - 12*t,
    ⟨he.le, he'.le⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ⟨ha.le, ha'.le⟩, rfl, rfl⟩⟩
  · linarith [hs.small]
  · change a + 20*U.dMax ≤ 8*R - 4*U.dMax - ε
    linarith
  · linarith
  · linarith
  · change f.lo out R + 12*t + 20*U.dMax ≤ f.hi out R - 12*t
    linarith [hs.small]
  · intro v _
    refine ⟨ga v, fun hv => ge v ?_⟩
    change (U.pos v).re = 8*R - 4*U.dMax - ε at hv
    linarith

namespace Panel

variable {T : PeriodicTriangulation} {out : Bool} {R t s L η : ℝ} {f : Face} {l : ℕ}
  (P : Panel T out R t f)

/-- The outer cut loses at most five mesh lengths. -/
theorem trial_depth (hs : Size T R t) : 4*t ≤ P.D.b - P.D.a := by
  have he := P.D.shift.2
  rw [f.mesh] at he
  rw [Strip.b, outer, P.scale, f.mesh]
  linarith [P.inner.2, hs.mesh, T.dMax_pos]

theorem guard_gap (hs : Size T R t) (hη : rad η (8*R) (1/16) ≤ t/10) :
    20 * rad η P.D.M (1/16) ≤ P.D.b - P.D.a := by
  rw [P.scale]
  linarith [P.trial_depth hs, hs.mesh, T.dMax_pos]

theorem guard_collar (hs : Size T R t) (sc : Scales s L η P.D.M l)
    (hη : rad η (8*R) (1/16) ≤ t/10) :
    P.D.M + η*P.D.M + (f.moved out R T).dMax ≤ collar R t := by
  have h := sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1)
  rw [P.scale, show rad η (8*R) 1 = η*(8*R) by rw [rad, Real.rpow_one]] at h
  rw [collar, P.scale, f.mesh]
  linarith [hs.mesh, T.dMax_pos]

/-- A box neighbourhood of the moved panel pulls back to the same
square annulus for all eight faces and both orientations. -/
theorem near_box {w z : ℂ} (ht : 0 < t)
    (hz : P.D.a ≤ z.re ∧ z.re ≤ P.D.b ∧ P.D.c ≤ z.im ∧ z.im ≤ P.D.d)
    (h : box (f.view out R w - z) ≤ t/5) :
    R - 9*t ≤ box w ∧ box w ≤ R + 9*t := by
  obtain ⟨ha, hb, hc, hd⟩ := hz
  rw [Strip.b, outer, P.scale, f.mesh] at hb
  rw [P.lower] at hc
  rw [P.upper] at hd
  simp only [box, Complex.sub_re, Complex.sub_im, max_le_iff, abs_le] at h
  obtain ⟨hx, hy⟩ := h
  obtain ⟨hlo, hhi⟩ := (f.wall_iff out R (11*t) w).mp
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr : |f.depth w - R| ≤ 7*t := by
    rw [f.view_eq] at hx
    have hs : |sign out (f.depth w - R)| ≤ 7*t := by
      apply abs_le.mpr
      constructor <;> linarith [hx.1, hx.2, P.inner.1, P.D.shift.1, T.dMax_pos]
    simpa only [sign, apply_ite abs, abs_neg, ite_self] using hs
  have hw : box w = max |f.depth w| |f.along w| := by
    rw [← f.1.box_coord w]
    unfold box Face.depth Face.along sign
    split <;> simp
  obtain ⟨h₁, h₂⟩ := abs_le.mp hr
  rw [hw, abs_of_pos (by linarith : 0 < f.depth w),
    abs_of_pos (by linarith : 0 < f.along w), max_eq_left (by linarith)]
  constructor <;> linarith

/-- In the original vertex space the sweep reads only this square annulus. -/
theorem good_local (K : P.D.Catalogue) (sc : Scales s L η P.D.M l)
    (hη : rad η (8*R) (1/16) ≤ t/10) (m : ℕ) :
    ∃ S : Finset T.V, DependsOnFinset (K.good m η) S ∧
      ∀ v ∈ S, R - 9*t ≤ box (T.pos v) ∧ box (T.pos v) ≤ R + 9*t := by
  rw [← P.scale] at hη
  obtain ⟨S, hS, near⟩ := K.good_local sc m
  refine ⟨S, hS, fun v hv => ?_⟩
  obtain ⟨z, hz, h⟩ := near v hv
  rw [f.position] at h
  exact P.near_box (by linarith [sc.rad_pos (1/16)]) hz (h.trans (by linarith))

end Panel

end PercolationRSW.ArmSweep.Flat
