-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.GuardedSeparation

@[expose] public section

/-!
# Turning a fixed family of landings into arbitrary angular windows

At ratio six the turn takes place between radii 3a/2 and 3a. The arms
are already straight in both terminal collars. Using the angular window
at a site's own radius makes the entire allowed regions pairwise disjoint.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

structure Chart (φ : ℝ) (H : Set ℂ) (x : ℂ) (η : ℝ) (I : Fin j → AngleArc)
    (U : Ends j) : Prop where
  width : ∀ i, η ≤ (I i).hi - (I i).lo
  order : ∀ i k, i < k → (I i).hi < (I k).lo
  plane : H ≠ Set.univ → H = rotHalfPlane φ ∧ 0 ≤ (coord φ x).im ∧ ∀ i, (I i).hi ≤ Real.pi
  axis : ∀ i, U.axis i = φ + mid (I i)
  area : ∀ i z, z ∈ U.area i ↔ z ∈ H ∧
    (I i).lo < posAngle (coord φ (z-x)) ∧ posAngle (coord φ (z-x)) < (I i).hi

theorem chart_bulk (x : ℂ) {η' : ℝ} (h : IsSeparatedArcs η' I) (he : η ≤ η') :
    Chart 0 Set.univ x η I (bulkEnds x I) := by
  refine ⟨fun i => he.trans (h.2.1 i), ordered h.1 h.2.2.1, fun hn => (hn rfl).elim,
    fun i => by simp [bulkEnds], ?_⟩
  intro i z
  simp [bulkEnds,sector,coord]

theorem chart_half (φ t : ℝ) {η' : ℝ} (h : IsSeparatedHalfPlaneArcs η' I) (he : η ≤ η') :
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    Chart φ (rotHalfPlane φ) x η I (halfEnds φ x I) :=
  ⟨fun i => he.trans (h.2.1 i).2.2, ordered h.1 h.2.2, fun _ =>
    ⟨rfl,(on_boundary φ t).ge,fun i => by linarith [h.1,(h.2.1 i).2.1]⟩,
    fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem Chart.disjoint (g : Chart φ H x η I U) :
    Pairwise fun i k => Disjoint (U.area i) (U.area k) := by
  intro i k hik
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  obtain ⟨_,hi,hi'⟩ := (g.area i z).mp hz
  obtain ⟨_,hk,hk'⟩ := (g.area k z).mp hw
  rcases lt_or_gt_of_ne hik with hl | hl <;>
    first | linarith [g.order i k hl] | linarith [g.order k i hl]

def zone (φ : ℝ) (H : Set ℂ) (x : ℂ) (I J : Fin j → AngleArc) (a : ℝ) (i : Fin j) : Set ℂ :=
  {z | z ∈ H ∧ let B := window (I i) (J i) (3*a/2) ‖z-x‖
               B.lo < posAngle (coord φ (z-x)) ∧ posAngle (coord φ (z-x)) < B.hi}

structure Pair (φ : ℝ) (H : Set ℂ) (x : ℂ) (η : ℝ) (I J : Fin j → AngleArc)
    (U V : Ends j) : Prop where
  first : Chart φ H x η I U
  last : Chart φ H x η J V

variable (g : Pair φ H x η I J U V)

include g in
theorem separate (a : ℝ) :
    Pairwise fun i k => Disjoint (zone φ H x I J a i) (zone φ H x I J a k) := by
  have aux (i k : Fin j) (hik : i < k) : Disjoint (zone φ H x I J a i) (zone φ H x I J a k) := by
    refine Set.disjoint_left.mpr fun z hi hk => ?_
    have h : (window (I i) (J i) (3*a/2) ‖z-x‖).hi < (window (I k) (J k) (3*a/2) ‖z-x‖).lo :=
      blend_lt (weight_mem _ _) (g.first.order i k hik) (g.last.order i k hik)
    exact h.not_ge (hk.2.1.le.trans hi.2.2.le)
  intro i k hik
  exact (lt_or_gt_of_ne hik).elim (aux i k) fun h => (aux k i h).symm

include g in
theorem first_zone (ha : 0 < a) (hz : ‖z-x‖ ≤ 3*a/2) :
    z ∈ zone φ H x I J a i ↔ z ∈ U.area i := by
  simpa only [zone, Set.mem_ofPred_eq, window_inner _ _ (show 0 < 3*a/2 by positivity) hz]
    using (g.first.area i z).symm

include g in
theorem last_zone (ha : 0 < a) (hz : 3*a ≤ ‖z-x‖) :
    z ∈ zone φ H x I J a i ↔ z ∈ V.area i := by
  simpa only [zone, Set.mem_ofPred_eq, window_outer _ _ (show 0 < 3*a/2 by positivity)
    (by linarith : 2*(3*a/2) ≤ ‖z-x‖)] using (g.last.area i z).symm

theorem Chart.disk (g : Chart φ H x η I U) (ht : 0 < t) (hp : 0 < η)
    (hd : δ ≤ 1/128) (hw : δ ≤ η/128)
    (hz : ‖z-rayFoot (U.axis i) x t‖ ≤ 8*δ*t) : z ∈ U.area i := by
  have htube : z ∈ tube (φ + mid (I i)) x t (8*δ*t) := by
    rw [← g.axis i]
    exact point_strip (q := t) (by linarith)
      (by linarith [mul_le_mul_of_nonneg_right hd ht.le]) hz
  have hwidth : 8*δ*t ≤ η*t/16 := by linarith [mul_le_mul_of_nonneg_right hw ht.le]
  rw [g.area]
  have he := angle_bounds ht hwidth (g.width i) hp htube
  refine ⟨?_, by linarith [he.1], by linarith [he.2]⟩
  by_cases h : H = Set.univ
  · rw [h]; trivial
  obtain ⟨heq,hx,hπ⟩ := g.plane h
  rw [heq]
  exact (tube_subset_halfSector ht hwidth (g.width i) hp (hπ i) hx htube).1

def road (φ : ℝ) (x : ℂ) (I J : Fin j → AngleArc) (δ a : ℝ) (i : Fin j) :=
  corridor φ x (I i) (J i) (3*a/2) δ

include g in
theorem road_sub (ha : 0 < a) (hd : 0 < δ) (hw : δ ≤ η) :
    road φ x I J δ a i ⊆ zone φ H x I J a i := by
  intro z hz
  let A := window (I i) (J i) (3*a/2) ‖z-x‖
  have hw' : δ ≤ A.hi - A.lo := window_width (hw.trans (g.first.width i))
    (hw.trans (g.last.width i)) _ _
  have ht : z ∈ tube (φ + mid A) x (3*a/2) (δ*(3*a/2)/16) := hz
  have h := angle_bounds (by positivity) le_rfl hw' hd ht
  refine ⟨?_, ?_⟩
  · by_cases hu : H = Set.univ
    · rw [hu]; trivial
    obtain ⟨he,hx,hπ⟩ := g.first.plane hu
    have hπ' := (g.last.plane hu).2.2
    have hA : A.hi ≤ Real.pi :=
      (blend_mono (weight_mem _ _) (hπ i) (hπ' i)).trans (blend_const _ _).le
    rw [he]
    exact (tube_subset_halfSector (by positivity) le_rfl hw' hd hA hx ht).1
  · change A.lo < posAngle (coord φ (z-x)) ∧ posAngle (coord φ (z-x)) < A.hi
    constructor <;> linarith [h.1,h.2]

end

end PercolationRSW.Annular.Turn
