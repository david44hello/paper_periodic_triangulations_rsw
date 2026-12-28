-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodSouth

@[expose] public section

/-!
# The first pair of tests and the retained information

After paying for a black crossing and a white wall with its stem, retain
only the white cluster with its immediate neighbors and a transverse bar
near the far end of the stem. The record needs no information about the
black crossing itself.
-/

namespace PercolationRSW.FiveQuad.Pool

open MeasureTheory SimpleGraph PeriodicTriangulation SwitchProbability
open SwitchConstruction SwitchArrival FiveArmSwitch Aim FloodWall
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {u v w z : T.V} {K : Finset T.V} {c : Bool}

def bottomSites (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) :=
  ((region T o r).vertices.filter fun z => Y T o z ≤ -(32*r/100)) ∪ lowerSites T o r

def start (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (hp : 0 < r) : Trial T budget r where
  fresh := bottomSites T o r
  boxes := Source.boxes o r
  count := Source.boxes_count o r
  fit := Source.boxes_fit hp.le

def ext (T : PeriodicTriangulation) (o : ℂ) (r R : ℝ) :=
  exteriorData T r R o inner

theorem cap_compatible (hr : 100*T.dMax ≤ r) :
    (ext T o r R).Compatible true (capSites T o r) := by
  intro j z hz hw
  obtain ⟨_,hx,hy,hy'⟩ := Finset.mem_filter.mp hz
  have ht := norm_le T o z
  rw [abs_of_nonpos (by linarith [T.dMax_pos] : Y T o z ≤ 0)] at ht
  have hn : 18*r/5 - T.dMax ≤ ‖T.pos z-o‖ := hw.1
  linarith [T.dMax_pos]

theorem bottom_compatible (hr : 100*T.dMax ≤ r) :
    (ext T o r R).Compatible false (bottomSites T o r) := by
  intro j z hz hw
  have hp : 0 < r := by linarith [T.dMax_pos]
  have hn : 18*r/5 - T.dMax ≤ ‖T.pos z-o‖ := hw.1
  have ht := norm_le T o z
  have h : |X T o z| ≤ 35*r/100 ∧ -(44*r/10) ≤ Y T o z ∧ Y T o z ≤ -(32*r/100) := by
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨hs,hy⟩ := Finset.mem_filter.mp h
      rcases at_site hs with ⟨hx,h⟩ | ⟨hx,h,_⟩
      · linarith
      · exact ⟨by linarith,h,hy⟩
    · obtain ⟨_,hx,hy,hy'⟩ := Finset.mem_filter.mp h
      exact ⟨hx,by linarith,by linarith⟩
  obtain ⟨hx,hy,hy'⟩ := h
  rw [abs_of_nonpos (by linarith : Y T o z ≤ 0)] at ht
  have hg := lane_ports (j := j) hr hw (by linarith)
  fin_cases j <;> first | rfl | (norm_num [ports,axis,abs_le] at hg; linarith [abs_le.mp hx])

theorem start_apart (hp : 0 < r) :
    Disjoint (capSites T o r) (bottomSites T o r) := by
  refine Finset.disjoint_left.mpr fun z hz hw => ?_
  have h := (Finset.mem_filter.mp hz).2.2.1
  rcases Finset.mem_union.mp hw with hw | hw
  · linarith [(Finset.mem_filter.mp hw).2]
  · linarith [(Finset.mem_filter.mp hw).2.2.2]

structure Ready (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) : Prop where
  height : ∀ z ∈ K, Y T o z ≤ -(16*r/100)
  wall : Nonempty (Wall T o r ↑K)

theorem ready_of_start (hr : 100*T.dMax ≤ r) (hp : 0 < r)
    (hc : ω ∈ (cap T o r hp).success true)
    (hw : ω ∈ (start T o r hp).success false) :
    Ready T o r (wet T o r ω) := by
  have hh (z) (hz : z ∈ wet T o r ω) := cap_height hr hp hc hz
  obtain ⟨ξ,hξ,he⟩ := hw
  obtain ⟨W⟩ := Source.wall hr hξ
  refine ⟨hh, FloodWall.wall hr W.w W.left_lt W.right_gt
    (fun z hz => ⟨(W.strip z hz).1,(W.strip z hz).2.1⟩) ?_ ?_⟩
  · intro z hz hx
    obtain ⟨y,hy,p,hp'⟩ := W.connect z hz hx
    have hne : z ≠ y := by
      rintro rfl
      linarith [(W.strip z hz).1]
    refine Flood.mem_cluster.mpr ⟨y,hy,p,fun u hu => ?_⟩
    obtain ⟨hd,hcol,hlo⟩ := hp' u hu
    have hin := in_region hp (neighbor p hne hu) hd
    exact ⟨hin,trivial,(he u (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,hlo⟩))).symm.trans hcol⟩
  · intro z hz
    exact ⟨(cell_bounds (at_site (Flood.mem_cluster.mp hz).start.1) hp).1,hh z hz⟩

def baseTrace (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) : Trace T where
  seen := lowerSites T o r
  event := project (lowerSites T o r) (rectangles T false (Source.boxes o r))
  dep := project_dep _ _

def indices (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) :=
  (region T o r).vertices.powerset.filter (Ready T o r)

def record (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) :=
  (Flood.trace (region T o r) (seeds T o r) false K).add (baseTrace T o r)

theorem record_disjoint :
    Pairwise fun i j : ↥(indices T o r) =>
      Disjoint (record T o r i.val).event (record T o r j.val).event := by
  intro i j hij
  exact (Flood.trace_disjoint (region T o r) (seeds T o r) false (Subtype.val_injective.ne hij)).mono
    Set.inter_subset_left Set.inter_subset_left

theorem record_cover (hr : 100*T.dMax ≤ r) (hp : 0 < r)
    (hx : ω ∈ (cap T o r hp).success true ∩ (start T o r hp).success false) :
    ∃ i : ↥(indices T o r), ω ∈ (record T o r i.val).event := by
  have hsub : wet T o r ω ⊆ (region T o r).vertices := Finset.filter_subset _ _
  refine ⟨⟨wet T o r ω, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
    ready_of_start hr hp hx.1 hx.2⟩⟩, rfl, ?_⟩
  obtain ⟨ξ,hξ,he⟩ := hx.2
  exact ⟨ξ,hξ,fun z hz => he z (Finset.mem_union_right _ hz)⟩

end

end PercolationRSW.FiveQuad.Pool
