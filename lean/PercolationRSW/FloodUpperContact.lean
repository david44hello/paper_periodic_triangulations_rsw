-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodFresh
public import PercolationRSW.FloodUpper

@[expose] public section

/-!
# Actual contacts from the two upper probes

Stop at the first edge into the wall. The prefix strictly before the hit
lies in the fresh band and is therefore colored in the actual sample.
Traverse it backwards from the neighbor of the wall, then follow the
given exterior route from the joining vertex to its target.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.FiveQuad.Pool

open SimpleGraph SwitchArrival SwitchConstruction FiveArmSwitch Aim FloodWall
open scoped Classical

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {o : ℂ} {r R : ℝ}
  {K : Finset T.V} {k : List T.V}

/-- The first site of contact need not have the probe color. Every
site beyond its first edge, including the join and the outer endpoint,
does have that color in ω. -/
theorem upper_contact (h : Wall T o r ↑K) (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (ho : ‖o‖ ≤ R/100) (hω : wet T o r ω = K) (c : Bool)
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (SwitchArrival.slot c-1))
      (SwitchArrival.slot c) k)
    (success : ω ∈ SwitchProbability.project
      ((T.ballVertsFinset o (6*r)).filter fun z => SwitchArrival.band T o r c z ∧
        z ∉ seen T o r K)
      (SwitchProbability.rectangles T c (SwitchArrival.boxes o r c))) :
    ∃ a ∈ h.walk.support, Contact (domain T R) ω c
      {z | (SwitchArrival.band T o r c z ∧ z ∉ seen T o r K) ∨ z ∈ k}
      (Aim.target T R (SwitchArrival.slot c)) a := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨ξ,hξ,agree⟩ := success
  obtain ⟨z,hz,high,y,p,hp,hit⟩ := h.upper hr hR c route hξ
  have strip (v) (hv : v ∈ p.support) : |X T o v| ≤ 11*r/10 :=
    (band_abs (hp v hv).1 hr'.le).trans (by linarith)
  obtain ⟨a,ha,b,e,_,q,hq⟩ := stop h hr hω p (by linarith) strip hit
  have ne : z ≠ a := by
    intro he
    rw [he] at high
    linarith [(h.inside a ha).2.2.1]
  -- The last fresh vertex is adjacent to a even for a singleton prefix.
  have incident (v) (hv : v ∈ q.support) : ∃ w, T.G.Adj v w := by
    exact neighbor (q.concat e.symm) ne (by
      rw [Walk.support_concat]; exact List.mem_append_left _ hv)
  have hn : k ≠ [] := List.ne_nil_of_mem hz
  obtain ⟨w,hw⟩ := walk_of_isVertexWalk k hn route.walk
  have hzw : z ∈ w.support := hw.symm ▸ hz
  have ht : k.getLast hn ∈ Aim.target T R (SwitchArrival.slot c) := by
    rw [List.getLast_eq_getElem]; exact route.finish
  refine ⟨a,ha,b,e,_,ht,q.reverse.append (w.dropUntil z hzw),?_⟩
  intro v hv
  change v ∈ (q.reverse.append (w.dropUntil z hzw)).support at hv
  rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hv
  rcases hv with hv|hv
  · obtain ⟨hv',fresh⟩ := hq v hv
    obtain ⟨hb,hcol⟩ := hp v hv'
    have hd : ‖T.pos v-o‖ ≤ 6*r := (band_near hb hr'.le).trans (by linarith)
    obtain ⟨u,hu⟩ := incident v hv
    have hm := T.mem_ballVertsFinset_of_adj o (6*r) hu hd
    have hc := agree v (Finset.mem_filter.mpr ⟨hm,hb,fresh⟩)
    exact ⟨(near hr hR ho ⟨u,hu⟩ hd).1,Or.inl ⟨hb,fresh⟩,hc.symm.trans hcol⟩
  · have hv' : v ∈ k := hw ▸ w.support_dropUntil_subset_support hzw hv
    obtain ⟨hd,_,hc⟩ := route.inside v hv'
    exact ⟨hd,Or.inr hv',hc.trans (slot_color c)⟩

end PercolationRSW.FiveQuad.Pool
