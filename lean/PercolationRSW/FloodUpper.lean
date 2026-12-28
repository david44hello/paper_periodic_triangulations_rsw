-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodWall

@[expose] public section

/-!
# Upper probes to the genuine rim

Each exterior route and its auxiliary vertical probe meet the same
horizontal bar. The part of the probe below that bar crosses the
interior walk of the wall, so neither extra endpoint is used.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.FiveQuad.FloodWall.Wall

open SwitchArrival SimpleGraph

variable {T : PeriodicTriangulation} {o : ℂ} {r R : ℝ} {K : Set T.V}
  {ω ξ : T.V → Bool}

/-- Forget the far end of the route after extracting the lead. Its
support still refers to the actual given list. -/
private theorem route_lead (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (c : Bool)
    {k : List T.V}
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (slot c-1)) (slot c) k) :
    ∃ a : Lead T o r c ω, a.w.support = k ∧ ‖T.pos a.start-o‖ < 48*r/10 := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  have hn := route.length
  have hne := List.ne_nil_of_length_pos (show 0 < k.length by omega)
  obtain ⟨w,hw⟩ := walk_of_isVertexWalk k hne route.walk
  have hs : ‖T.pos (k.head hne)-o‖ < 18*r/5 := by
    rw [List.head_eq_getElem]; exact route.start.2
  have he : 48*r/10 ≤ ‖T.pos (k.getLast hne)-o‖ := by
    rw [List.getLast_eq_getElem]
    linarith [route.reaches]
  have hy := Complex.abs_im_le_norm (T.pos (k.head hne)-o)
  refine ⟨⟨_,_,w,?_,(le_abs_self _).trans (hy.trans (by linarith)),he,?_⟩,hw,?_⟩
  · rw [hw]
    exact fun z hz => (route.inside z hz).2.2.trans (slot_color c)
  · rw [hw]
    exact fun z hz => lane_channel hr (route.inside z hz).2.1
  · change ‖T.pos (k.head hne)-o‖ < 48*r/10
    linarith

/-- A probe in either upper slot reaches the actual rim from a point
of the specified exterior arm. All connector vertices have color c
in the auxiliary configuration. -/
theorem upper (h : Wall T o r K) (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (c : Bool) {k : List T.V}
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (SwitchArrival.slot c-1))
      (SwitchArrival.slot c) k)
    (hξ : ξ ∈ SwitchProbability.rectangles T c (SwitchArrival.boxes o r c)) :
    ∃ z ∈ k, 39*r/10 ≤ Y T o z ∧ ∃ y, ∃ p : T.G.Walk z y,
      (∀ v ∈ p.support, SwitchArrival.band T o r c v ∧ ξ v = c) ∧
      ∃ f ∈ p.support, f ∈ h.walk.support := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨a,hk,ho⟩ := route_lead hr hR c route
  obtain ⟨v,q,hy,hq⟩ := a.through hr ho
  obtain ⟨left,right,bar,hl,hh,hbar⟩ := horizontal_walk
    (o := o) (l := axis c r - 32*r/100) (h := axis c r + 32*r/100)
    (b := 392*r/100) (t := 408*r/100) (by linarith) (by linarith)
    (hξ _ (List.mem_cons_self ..))
  obtain ⟨bottom,top,vert,hb,ht,hvert⟩ := vertical_walk
    (o := o) (l := axis c r - r/5) (h := axis c r + r/5)
    (b := -(3*r/4)) (t := 44*r/10) (by linarith) (by linarith)
    (hξ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have ybar (z) (hz : z ∈ bar.support) : 39*r/10 ≤ Y T o z ∧ Y T o z ≤ 41*r/10 := by
    obtain ⟨_,_,h₁,h₂⟩ := (hbar z hz).1
    constructor <;> linarith
  have hstrip (z) (hz : z ∈ bar.support) : band T o r c z := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hbar z hz).1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have xvert (z) (hz : z ∈ vert.support) :
      axis c r - 21*r/100 ≤ X T o z ∧ X T o z ≤ axis c r + 21*r/100 := by
    obtain ⟨h₁,h₂,_,_⟩ := (hvert z hz).1
    constructor <;> linarith
  have vstrip (z) (hz : z ∈ vert.support) : band T o r c z := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hvert z hz).1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨z,hz,hz'⟩ := SwitchArrival.meet bar q
    (l := axis c r - r/5) (h := axis c r + r/5) (b := 39*r/10) (t := 41*r/10)
    (o := o) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith [a.low]) hy ybar (by
      intro j hj
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hq j hj).2
      constructor <;> linarith)
  obtain ⟨u,hu,hu'⟩ := SwitchArrival.meet bar vert
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ybar xvert
  obtain ⟨w,hw⟩ := SwitchArrival.within bar hz hu
  let down := vert.takeUntil u hu'
  have sub (j) (hj : j ∈ down.support) : j ∈ vert.support :=
    vert.support_takeUntil_subset_support hu' hj
  obtain ⟨f,hf,hf'⟩ := SwitchArrival.meet h.walk down
    (o := o) (l := -(108*r/100)) (h := 108*r/100)
    (b := -(61*r/100)) (t := -(15*r/100))
    (by linarith) (by linarith) h.left h.right (by linarith)
    (by linarith [(ybar u hu).1])
    (fun j hj => ⟨(h.inside j hj).2.1,(h.inside j hj).2.2.1⟩)
    (by
      intro j hj
      obtain ⟨h₁,h₂⟩ := abs_le.mp (band_abs (vstrip j (sub j hj)) hp.le)
      constructor <;> linarith)
  refine ⟨z,hk ▸ (hq z hz').1,(ybar z hz).1,_,w.append down.reverse,?_,f,?_,hf⟩
  · intro j hj
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hj
    rcases hj with h'|h'
    · exact ⟨hstrip j (hw j h'),(hbar j (hw j h')).2⟩
    · exact ⟨vstrip j (sub j h'),(hvert j (sub j h')).2⟩
  · rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse]
    exact Or.inr hf'

end PercolationRSW.FiveQuad.FloodWall.Wall
