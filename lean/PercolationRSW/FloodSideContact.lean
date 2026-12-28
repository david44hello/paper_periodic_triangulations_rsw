-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodFresh
public import PercolationRSW.FloodSide

@[expose] public section

/-! # Attaching the two side probes to the actual wall

The first part is high or beyond the width of the explored cell.
On the descent use only the prefix strictly before first contact.
At the transverse bar switch to the suffix of the actual exterior arm.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.FiveQuad.Pool

open SimpleGraph SwitchArrival SwitchConstruction FiveArmSwitch Aim FloodWall
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {ω ξ : T.V → Bool} {o : ℂ} {r R : ℝ}
  {K : Finset T.V} {k : List T.V} {z u v : T.V} {c : Bool}

/-- The high extension and the distant transverse bar are both fresh. -/
theorem side_upper_dry (hr : 100*T.dMax ≤ r)
    (hheight : ∀ z ∈ K, Y T o z ≤ -(16*r/100))
    (hz : FloodSide.Upper T o r c z) : z ∉ seen T o r K := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  rcases hz with ⟨_, _, hy⟩ | ⟨hx, _, _⟩
  · exact high_dry hr hheight (by linarith [(abs_le.mp hy).1])
  · intro hs
    have hb := (cell_bounds (at_site (Finset.mem_filter.mp hs).1) hp).1
    rw [← FloodSide.sx_abs (c := c)] at hb
    linarith [le_abs_self (FloodSide.sx T o c z)]

/-- The signed bounds on the descent put it strictly between the
two endpoints of the wall, on either side. -/
theorem side_descent_stop (h : Wall T o r ↑K) (hr : 100*T.dMax ≤ r)
    (hω : wet T o r ω = K) (q : T.G.Walk u v)
    (hu : |Y T o u| ≤ 7*r/100) (hv : Y T o v ≤ -(125*r/100))
    (hq : ∀ z ∈ q.support, FloodSide.Down T o r c z) :
    ∃ a ∈ h.walk.support, ∃ b, T.G.Adj a b ∧ a ∈ q.support ∧
      ∃ t : T.G.Walk u b, ∀ z ∈ t.support, z ∈ q.support ∧ z ∉ seen T o r K := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  have hx (z) (hz : z ∈ q.support) : |X T o z| ≤ 107*r/100 := by
    rw [← FloodSide.sx_abs (c := c)]
    obtain ⟨hl, hh, _, _⟩ := hq z hz
    exact abs_le.mpr ⟨by linarith, hh⟩
  obtain ⟨a, ha, ha'⟩ := meet h.walk q.reverse (o := o)
    (l := -(108*r/100)) (h := 108*r/100) (b := -(61*r/100)) (t := -(15*r/100))
    (by linarith) (by linarith) h.left h.right (by linarith) (by linarith [(abs_le.mp hu).1])
    (fun z hz => ⟨(h.inside z hz).2.1, (h.inside z hz).2.2.1⟩)
    (by
      rw [Walk.support_reverse]
      intro z hz
      obtain ⟨hl, hh⟩ := abs_le.mp (hx z (List.mem_reverse.mp hz))
      constructor <;> linarith)
  rw [Walk.support_reverse, List.mem_reverse] at ha'
  exact stop h hr hω q (by linarith [(abs_le.mp hu).1])
    (fun z hz => by linarith [hx z hz]) ⟨a, ha', ha⟩

theorem side_contact (h : Wall T o r ↑K) (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (ho : ‖o‖ ≤ R/100) (hω : wet T o r ω = K)
    (hheight : ∀ z ∈ K, Y T o z ≤ -(16*r/100)) (c : Bool)
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (FloodSide.slot c-1))
      (FloodSide.slot c) k)
    (success : ω ∈ SwitchProbability.project
      ((T.ballVertsFinset o (6*r)).filter fun z => FloodSide.Side T o r c z ∧ z ∉ seen T o r K)
      (SwitchProbability.rectangles T true (FloodSide.boxes o r c))) :
    ∃ a ∈ h.walk.support, Contact (domain T R) ω true
      {z | (FloodSide.Side T o r c z ∧ z ∉ seen T o r K) ∨ z ∈ k}
      (Aim.target T R (FloodSide.slot c)) a := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨ξ, hξ, heq⟩ := success
  obtain ⟨start, hs, go, last, p, q, hstart, _, hgo, hy, hlast, h₁, h₂⟩ :=
    FloodSide.probe hr hR route hξ
  obtain ⟨a, ha, b, e, _, t, ht⟩ :=
    side_descent_stop h hr hω q hy hlast (fun z hz => (h₂ z hz).1)
  have hne : start ≠ go := by rintro rfl; linarith
  have hne' : go ≠ last := by rintro rfl; linarith [(abs_le.mp hy).1]
  have transfer (z : T.V) (hz : FloodSide.Side T o r c z) (hseen : z ∉ seen T o r K)
      (hn : ∃ u, T.G.Adj z u) (hc : ξ z = true) :
      z ∈ (domain T R).vertices ∧ ω z = true := by
    have bound : ‖T.pos z-o‖ ≤ 6*r := by linarith [hz.near hp.le]
    refine ⟨(near hr hR ho hn bound).1, ?_⟩
    obtain ⟨u, hu⟩ := hn
    have eq := heq z (Finset.mem_filter.mpr
      ⟨T.mem_ballVertsFinset_of_adj _ _ hu bound, hz, hseen⟩)
    exact eq.symm.trans hc
  -- Join precisely at the vertex of the exterior list supplied by probe.
  have hlen := route.length
  have hnk := List.ne_nil_of_length_pos (show 0 < k.length by omega)
  obtain ⟨w, hw⟩ := walk_of_isVertexWalk k hnk route.walk
  have hmem : start ∈ w.support := by rwa [hw]
  have target : k.getLast hnk ∈ Aim.target T R (FloodSide.slot c) := by
    rw [List.getLast_eq_getElem]
    exact route.finish
  let out := (t.reverse.append p.reverse).append (w.dropUntil start hmem)
  refine ⟨a, ha, b, e, _, target, out, fun z hz => ?_⟩
  change z ∈ out.support at hz
  simp only [out, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with (hz | hz) | hz
  · obtain ⟨hq, hd⟩ := ht z hz
    obtain ⟨hdown, hc⟩ := h₂ z hq
    obtain ⟨hin, hcol⟩ := transfer z hdown.side hd (neighbor q hne' hq) hc
    exact ⟨hin, .inl ⟨hdown.side, hd⟩, hcol⟩
  · obtain ⟨hup, hc⟩ := h₁ z hz
    have hd := side_upper_dry hr hheight hup
    obtain ⟨hin, hcol⟩ := transfer z hup.side hd (neighbor p hne hz) hc
    exact ⟨hin, .inl ⟨hup.side, hd⟩, hcol⟩
  · have hk := w.support_dropUntil_subset_support hmem hz
    rw [hw] at hk
    have hc : word5Poly (FloodSide.slot c) = true := by cases c <;> rfl
    exact ⟨(route.inside z hk).1, .inr hk, (route.inside z hk).2.2.trans hc⟩

end
end PercolationRSW.FiveQuad.Pool
