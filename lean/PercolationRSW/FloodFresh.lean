-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodCore
public import PercolationRSW.FloodWall

@[expose] public section

/-!
# Fresh vertices up to a first contact with the white cluster boundary

Every previously inspected vertex inside the middle columns has a path
down to the seeds with all subsequent vertices white. If a descending
probe encounters one of them, the resulting vertical walk crosses the
black boundary path. Thus each site strictly before first contact is fresh.
-/

namespace PercolationRSW.FiveQuad.Pool

open MeasureTheory SimpleGraph PeriodicTriangulation SwitchProbability
open SwitchConstruction SwitchArrival FiveArmSwitch Aim FloodWall
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {u v w z : T.V} {K : Finset T.V} {c : Bool}

variable (h : Wall T o r ↑K)

theorem dry (hv : v ∈ h.walk.support) : v ∉ K := (h.inside v hv).2.2.2.1

theorem on_wall (hr : 100*T.dMax ≤ r) (hv : v ∈ h.walk.support) :
    v ∈ (region T o r).vertices ∧ ‖T.pos v-o‖ < 2*r := by
  obtain ⟨hx,hy,hy',_,w,_,e⟩ := h.inside v hv
  have hp : 0 < r := by linarith [T.dMax_pos]
  have hn := norm_le T o v
  rw [abs_of_nonpos (by linarith : Y T o v ≤ 0)] at hn
  exact ⟨in_region hp ⟨_,e⟩ (.inl ⟨hx, abs_le.mpr ⟨by linarith,by linarith⟩⟩), by linarith⟩

theorem rim (hr : 100*T.dMax ≤ r) (hv : v ∈ h.walk.support) :
    v ∈ Flood.rim (region T o r) K :=
  ⟨(on_wall h hr hv).1, (h.inside v hv).2.2.2⟩

theorem ink (hr : 100*T.dMax ≤ r) (hω : wet T o r ω = K) (hv : v ∈ h.walk.support) :
    ω v = true :=
  (Flood.rim_spec (D := region T o r) (B := seeds T o r) (c := false) hω (rim h hr hv)).1

theorem high_dry (hr : 100*T.dMax ≤ r) (hk : ∀ v ∈ K, Y T o v ≤ -(16*r/100))
    (hy : -(r/10) ≤ Y T o z) : z ∉ seen T o r K := by
  intro hz
  obtain ⟨_, he⟩ := Finset.mem_filter.mp hz
  rcases he with he | he | ⟨v,hv,e⟩
  · change Y T o z ≤ -(425*r/100) at he
    linarith [T.dMax_pos]
  · linarith [hk z he,T.dMax_pos]
  · linarith [stepY (T := T) e o,hk v hv,T.dMax_pos]

theorem side (hr : 100*T.dMax ≤ r) (hv : v ∈ h.wide.support) :
    -(7*r/10) ≤ Y T o v ∧ Y T o v ≤ -(r/10) := by
  have hp := T.dMax_pos
  rw [h.wide_support,List.mem_cons,List.mem_append,List.mem_singleton] at hv
  rcases hv with rfl|hv|rfl
  · obtain ⟨_,hy,hy',_⟩ := h.inside h.x h.walk.start_mem_support
    constructor <;> linarith [stepY h.enter o, stepY h.enter.symm o]
  · obtain ⟨_,hy,hy',_⟩ := h.inside v hv
    constructor <;> linarith
  · obtain ⟨_,hy,hy',_⟩ := h.inside h.y h.walk.end_mem_support
    constructor <;> linarith [stepY h.leave o, stepY h.leave.symm o]

theorem core (hv : v ∈ h.wide.support) (hx : |X T o v| ≤ 11*r/10) : v ∈ h.walk.support := by
  rw [h.wide_support,List.mem_cons,List.mem_append,List.mem_singleton] at hv
  exact (hv.resolve_left (by rintro rfl; linarith [(abs_le.mp hx).1,h.west_lt])).resolve_right
    (by rintro rfl; linarith [(abs_le.mp hx).2,h.east_gt])

theorem down (hr : 100*T.dMax ≤ r) (hω : wet T o r ω = K)
    (hz : z ∈ seen T o r K) :
    ∃ b ∈ seeds T o r, ∃ q : T.G.Walk z b, ∀ v ∈ q.support,
      |X T o v| ≤ 11*r/10 ∧ (v = z ∨ v ∈ K) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨hd, he⟩ := Finset.mem_filter.mp hz
  have hx := (cell_bounds (at_site hd) hp).1
  have aux (w) (hw : w ∈ K) : ∃ b ∈ seeds T o r, ∃ q : T.G.Walk w b, ∀ v ∈ q.support,
      |X T o v| ≤ 11*r/10 ∧ v ∈ K := by
    have hu : w ∈ wet T o r ω := hω.symm ▸ hw
    obtain ⟨b,hb,q,hq⟩ := Flood.mem_cluster.mp hu
    refine ⟨b,hb,q,fun v hv => ⟨(cell_bounds (at_site (hq v hv).1) hp).1, ?_⟩⟩
    rw [← hω]
    exact Flood.mem_cluster.mpr ⟨b,hb,q.dropUntil v hv,
      fun _ h => hq _ (q.support_dropUntil_subset_support hv h)⟩
  rcases he with h | h | ⟨u,hu,e⟩
  · exact ⟨_,h,.nil, by simpa using hx⟩
  · obtain ⟨b,hb,q,hq⟩ := aux z h
    exact ⟨b,hb,q,fun v hv => ⟨(hq _ hv).1, Or.inr (hq _ hv).2⟩⟩
  · obtain ⟨b,hb,q,hq⟩ := aux u hu
    refine ⟨b,hb,.cons e q,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hx,Or.inl rfl⟩
    · exact ⟨(hq _ hv).1,Or.inr (hq _ hv).2⟩

include h in
theorem untouched (hr : 100*T.dMax ≤ r) (hω : wet T o r ω = K)
    (p : T.G.Walk u v) (hu : -(r/10) ≤ Y T o u)
    (hs : ∀ z ∈ p.support, |X T o z| ≤ 11*r/10 ∧ z ∉ h.walk.support) :
    ∀ z ∈ p.support, z ∉ seen T o r K := by
  intro z hz he
  obtain ⟨b,hb,q,hq⟩ := down hr hω he
  change Y T o b ≤ -(425*r/100) at hb
  have hp : 0 < r := by linarith [T.dMax_pos]
  let l := q.reverse.append (p.takeUntil z hz).reverse
  have mem (w) (hw : w ∈ l.support) : |X T o w| ≤ 11*r/10 ∧ w ∉ h.walk.support := by
    simp only [l,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hw
    rcases hw with hw | hw
    · obtain ⟨hx,rfl|hk⟩ := hq w hw
      · exact hs _ hz
      · exact ⟨hx, fun h' => dry h h' hk⟩
    · exact hs w (p.support_takeUntil_subset_support hz hw)
  obtain ⟨w,hw,hw'⟩ := meet h.wide l (o := o) (l := -(11*r/10)) (h := 11*r/10)
    (b := -(7*r/10)) (t := -(r/10)) (by linarith) (by linarith)
    h.west_lt.le h.east_gt.le (by linarith) hu (fun _ hw => side h hr hw)
    (fun w hw => abs_le.mp (mem w hw).1)
  exact (mem w hw').2 (core h hw (mem w hw').1)

theorem stop (hr : 100*T.dMax ≤ r) (hω : wet T o r ω = K)
    (p : T.G.Walk u v) (hu : -(r/10) ≤ Y T o u)
    (hs : ∀ z ∈ p.support, |X T o z| ≤ 11*r/10)
    (hit : ∃ z ∈ p.support, z ∈ h.walk.support) :
    ∃ a ∈ h.walk.support, ∃ b, T.G.Adj a b ∧ a ∈ p.support ∧
      ∃ q : T.G.Walk u b, ∀ z ∈ q.support, z ∈ p.support ∧ z ∉ seen T o r K := by
  have hn : u ∉ h.walk.support := by
    intro h'
    linarith [(h.inside u h').2.2.1, T.dMax_pos]
  obtain ⟨a,ha,b,q,e,d,hp,hq⟩ :=
    first_entry p (B := {z | z ∈ h.walk.support}) hn hit
  have sub : ∀ z ∈ q.support, z ∈ p.support := by
    intro z hz
    rw [hp,Walk.mem_support_append_iff]
    exact Or.inl hz
  refine ⟨a,ha,b,e.symm,?_,q,fun z hz => ⟨sub z hz,
    untouched h hr hω q hu (fun z h' => ⟨hs z (sub _ h'), hq _ h'⟩) z hz⟩⟩
  rw [hp,Walk.mem_support_append_iff]
  exact Or.inr (List.mem_cons_of_mem _ d.start_mem_support)

end

end PercolationRSW.FiveQuad.Pool
