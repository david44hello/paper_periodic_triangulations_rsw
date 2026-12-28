-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodFresh
public import PercolationRSW.FloodSource

@[expose] public section

/-!
# Southern white contacts from the flood wall

Replay only the transverse bar from the auxiliary sample. From every vertex
on the wall take the adjacent wet vertex and a seed path in the original
sample. Its contact with the bar connects it to the actual southern route.
-/

namespace PercolationRSW.FiveQuad.Pool

open SimpleGraph PeriodicTriangulation SwitchProbability SwitchConstruction
open SwitchArrival (X Y within)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {K : Finset T.V} {k : List T.V} {v w z : T.V}

def lowerSites (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) :=
  (T.ballVertsFinset o (6*r)).filter fun z =>
    |X T o z| ≤ 35*r/100 ∧ -(42*r/10) ≤ Y T o z ∧ Y T o z ≤ -(38*r/10)

/-- Every vertex used on the bar, including the two side contacts, is
covered by the agreement of the two samples. -/
theorem bar_mem (B : Source.Bar T o r ξ) (hz : z ∈ B.w.support) :
    z ∈ lowerSites T o r := by
  obtain ⟨u,hu⟩ := B.neighbor z hz
  obtain ⟨hx,hl,hh⟩ := B.bounds z hz
  have hn := norm_le T o z
  rw [abs_of_nonpos (by linarith [B.pos] : Y T o z ≤ 0)] at hn
  exact Finset.mem_filter.mpr
    ⟨T.mem_ballVertsFinset_of_adj _ _ hu (by linarith [B.pos]),hx,hl,hh⟩

/-- Transfer exactly the same walk without using any agreement on the
rung, the upper crossing or the seed paths. -/
def transfer_bar (B : Source.Bar T o r ξ) (agree : ∀ z ∈ lowerSites T o r, ξ z = ω z) :
    Source.Bar T o r ω where
  left := B.left
  right := B.right
  w := B.w
  pos := B.pos
  mesh := B.mesh
  left_le := B.left_le
  right_ge := B.right_ge
  support z hz := by
    obtain ⟨hx,hl,hh,hc⟩ := B.support z hz
    exact ⟨hx,hl,hh,(agree z (bar_mem B hz)).symm.trans hc⟩

theorem projected_bar (hr : 100*T.dMax ≤ r)
    (bar : ω ∈ SwitchProbability.project (lowerSites T o r)
      (SwitchProbability.rectangles T false (Source.boxes o r))) :
    Nonempty (Source.Bar T o r ω) := by
  obtain ⟨ξ,hξ,agree⟩ := bar
  obtain ⟨B⟩ := Source.bar hr hξ
  exact ⟨transfer_bar B agree⟩

private theorem lower_vertex (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (hz : z ∈ lowerSites T o r) : z ∈ (domain T R).vertices := by
  have h := (Finset.mem_filter.mp hz).1
  have hn : ‖T.pos z-o‖ ≤ 6*r := (Finset.mem_filter.mp h).2
  exact (near hr hR ho (ball_has_edge h) hn).1

/-- Each bar vertex can follow a common crossing and then the terminal
part of the south arm, which contains the prescribed exit vertex. -/
theorem bar_reaches (B : Source.Bar T o r ω) (hr : 100*T.dMax ≤ r)
    (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (4-1)) 4 k)
    (hz : z ∈ B.w.support) :
    Reaches (domain T R) ω false Set.univ (ends T R 4) z := by
  obtain ⟨u,hu,hu'⟩ := B.route hr (by linarith [B.pos]) route
  obtain ⟨q,hq⟩ := within B.w hz hu'
  have hn := route.length
  have hk := List.ne_nil_of_length_pos (show 0 < k.length by omega)
  obtain ⟨p,hp⟩ := walk_of_isVertexWalk k hk route.walk
  have hmem : u ∈ p.support := by rwa [hp]
  have hend : k.getLast hk ∈ ends T R 4 := by
    rw [List.getLast_eq_getElem]
    exact route.finish.1
  refine ⟨_,hend,q.append (p.dropUntil u hmem),?_⟩
  intro a ha
  change a ∈ (q.append (p.dropUntil u hmem)).support at ha
  rw [Walk.mem_support_append_iff] at ha
  rcases ha with ha | ha
  · have hw := hq a ha
    exact ⟨lower_vertex hr hR ho (bar_mem B hw), trivial, B.white a hw⟩
  · have ha' := p.support_dropUntil_subset_support hmem ha
    rw [hp] at ha'
    exact ⟨(route.inside a ha').1, trivial, (route.inside a ha').2.2⟩

/-- A sufficiently high wet site descends through the bar. The seed
itself need not lie on the arm or on the transferred crossing. -/
theorem wet_reaches_south (B : Source.Bar T o r ω) (hr : 100*T.dMax ≤ r)
    (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (4-1)) 4 k)
    (hw : w ∈ wet T o r ω) (hy : -(75*r/100) ≤ Y T o w) :
    Reaches (domain T R) ω false Set.univ (ends T R 4) w := by
  obtain ⟨b,hb,q,hq⟩ := Flood.mem_cluster.mp hw
  change T.G.Walk w b at q
  obtain ⟨a,ha,ha'⟩ := B.hits q hy hb (fun z hz => at_site (hq z hz).1)
  obtain ⟨d,hd,p,hp⟩ := bar_reaches B hr hR ho route ha'
  change T.G.Walk a d at p
  refine ⟨d,hd,(q.takeUntil a ha).append p,?_⟩
  intro z hz
  change z ∈ ((q.takeUntil a ha).append p).support at hz
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · obtain ⟨hm,_,hc⟩ := hq z (q.support_takeUntil_subset_support ha hz)
    have hn := (cell_bounds (at_site hm) B.pos).2
    exact ⟨(near hr hR ho (edge_of_region hm) hn).1, trivial, hc⟩
  · exact hp z hz

/-- One projected bar suffices simultaneously for the whole wall. -/
theorem south_contact (h : FloodWall.Wall T o r ↑K) (hr : 100*T.dMax ≤ r)
    (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100) (hω : wet T o r ω = K)
    (route : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (4-1)) 4 k)
    (bar : ω ∈ SwitchProbability.project (lowerSites T o r)
      (SwitchProbability.rectangles T false (Source.boxes o r))) :
    ∀ v ∈ h.walk.support, Contact (domain T R) ω false Set.univ (ends T R 4) v := by
  obtain ⟨B⟩ := projected_bar hr bar
  intro v hv
  obtain ⟨_,_,w,hw,e⟩ := rim h hr hv
  change T.G.Adj v w at e
  have hy : -(75*r/100) ≤ Y T o w := by
    linarith [stepY e o,(h.inside v hv).2.1,T.dMax_pos]
  have hw' : w ∈ wet T o r ω := by rwa [hω]
  exact ⟨w,e,wet_reaches_south B hr hR ho route hw' hy⟩

end

end PercolationRSW.FiveQuad.Pool
