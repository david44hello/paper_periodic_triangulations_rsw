-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SwitchArrival
public import PercolationRSW.LocalSwitch
public import PercolationRSW.FloodCore

@[expose] public section

/-!
# Lower white rectangles for the switch

Trim the top crossing between its last left exit and first right exit.
Only the interior of that subwalk is used to reach a seed. The lower bar
meets every path descending through the stem, and also the south exterior
route before it leaves the angular collar.
-/

namespace PercolationRSW.FiveQuad.Source

open SimpleGraph PeriodicTriangulation SwitchProbability SwitchConstruction
open SwitchArrival (X Y horizontal vertical horizontal_walk vertical_walk meet within)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {x y z u v : T.V} {ξ ω : T.V → Bool}
  {o : ℂ} {r R : ℝ}

abbrev field (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (z : T.V) := Pool.cell T o r z

def boxes (o : ℂ) (r : ℝ) : List Box :=
  [horizontal o (-(14*r/10)) (14*r/10) (-(6*r/10)) (-(5*r/10)),
   vertical o (-(r/10)) (r/10) (-(435*r/100)) (-(35*r/100)),
   horizontal o (-(33*r/100)) (33*r/100) (-(41*r/10)) (-(39*r/10))]

theorem boxes_count (o : ℂ) (r : ℝ) : (boxes o r).length ≤ Pool.budget.count := by
  norm_num [boxes, Pool.budget]

theorem boxes_fit (hr : 0 ≤ r) : ∀ B ∈ boxes o r, Fits Pool.budget r B := by
  intro B hB
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl <;>
    norm_num [Fits, Pool.budget, horizontal, vertical] <;> constructor <;> linarith

/-- Data for the crossing of the upper part of the field. The endpoints
alone can lie outside the field. -/
structure Wall (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (ξ : T.V → Bool) where
  left : T.V
  right : T.V
  w : T.G.Walk left right
  left_lt : X T o left < -(11*r/10)
  right_gt : 11*r/10 < X T o right
  strip : ∀ z ∈ w.support, -(61*r/100) ≤ Y T o z ∧ Y T o z ≤ -(49*r/100) ∧ ξ z = false
  interior : ∀ z ∈ w.support, z ≠ left → z ≠ right → |X T o z| ≤ 11*r/10
  connect : ∀ z ∈ w.support, |X T o z| ≤ 11*r/10 →
    ∃ y, Y T o y ≤ -(425*r/100) ∧ ∃ q : T.G.Walk z y,
      ∀ v ∈ q.support, field T o r v ∧ ξ v = false ∧ Y T o v ≤ -(32*r/100)

/-- The lower crossing is kept separately for replay. It can extend
beyond the stem on both sides. -/
structure Bar (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (ξ : T.V → Bool) where
  left : T.V
  right : T.V
  w : T.G.Walk left right
  pos : 0 < r
  mesh : 100*T.dMax ≤ r
  left_le : X T o left ≤ -(3*r/10)
  right_ge : 3*r/10 ≤ X T o right
  support : ∀ z ∈ w.support, |X T o z| ≤ 35*r/100 ∧
    -(42*r/10) ≤ Y T o z ∧ Y T o z ≤ -(38*r/10) ∧ ξ z = false

theorem bar (hr : 100*T.dMax ≤ r) (hξ : ξ ∈ rectangles T false (boxes o r)) :
    Nonempty (Bar T o r ξ) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨a,b,p,ha,hb,hw⟩ := horizontal_walk (T := T) (o := o) (ξ := ξ) (c := false)
    (l := -(33*r/100)) (h := 33*r/100) (b := -(41*r/10)) (t := -(39*r/10))
    (by linarith) (by linarith) (hξ _ (by simp [boxes]))
  refine ⟨⟨a,b,p,hp,hr,by linarith,by linarith,?_⟩⟩
  intro z hz
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,hc⟩ := hw z hz
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, hc⟩

private theorem stepX (e : T.G.Adj z v) (o : ℂ) : X T o z ≤ X T o v + T.dMax := by
  unfold X
  rw [Complex.sub_re, Complex.sub_re]
  linarith [Garban.Grid.QuadDisk.edge_x (Or.inr e)]

/-- Keep the entering and leaving edges, and isolate the entire confined
middle subwalk. Using first entry in the reverse direction excludes any
previous excursion to the left of the field. -/
private theorem trim (hr : 100*T.dMax ≤ r) (p : T.G.Walk x y)
    (hl : X T o x < -(11*r/10)) (hh : 11*r/10 < X T o y) :
    ∃ a b, ∃ w : T.G.Walk a b,
      X T o a < -(11*r/10) ∧ 11*r/10 < X T o b ∧
      (∀ z ∈ w.support, z ∈ p.support) ∧
      ∃ u v, ∃ q : T.G.Walk u v,
        X T o u ≤ -r ∧ r ≤ X T o v ∧
        (∀ z ∈ q.support, z ∈ w.support ∧ |X T o z| ≤ 11*r/10) ∧
        ∀ z ∈ w.support, z ≠ a → z ≠ b → z ∈ q.support := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  let right := {z | 11*r/10 < X T o z}
  let left := {z | X T o z < -(11*r/10)}
  obtain ⟨b,hb,v,s,e,t,he,hs⟩ := first_entry p (B := right)
    (show ¬11*r/10 < X T o x by linarith) ⟨y,p.end_mem_support,hh⟩
  change 11*r/10 < X T o b at hb
  have hv : r ≤ X T o v := by linarith [stepX e.symm o]
  obtain ⟨a,ha,u,q,f,t',he',hq⟩ := first_entry s.reverse (B := left)
    (show ¬X T o v < -(11*r/10) by linarith) ⟨x,s.reverse.end_mem_support,hl⟩
  change X T o a < -(11*r/10) at ha
  have hu : X T o u ≤ -r := by linarith [stepX f o]
  let w : T.G.Walk a b := .cons f.symm (q.reverse.append (.cons e .nil))
  have mem (z : T.V) : z ∈ w.support ↔ z = a ∨ z ∈ q.support ∨ z = b ∨ z = v := by
    simp only [w,Walk.support_cons,List.mem_cons,Walk.mem_support_append_iff,
      Walk.support_reverse,List.mem_reverse,Walk.support_nil]
    tauto
  have sub (z : T.V) (hz : z = a ∨ z ∈ q.support) : z ∈ s.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse, he', Walk.mem_support_append_iff]
    rcases hz with rfl | hz
    · exact .inr (List.mem_cons_of_mem _ t'.start_mem_support)
    · exact .inl hz
  refine ⟨a,b,w,ha,hb,?_,u,v,q.reverse,hu,hv,?_,?_⟩
  · intro z hz
    rw [he, Walk.mem_support_append_iff]
    rcases (mem z).mp hz with rfl | h | rfl | rfl
    · exact .inl (sub _ (.inl rfl))
    · exact .inl (sub _ (.inr h))
    · exact .inr (List.mem_cons_of_mem _ t.start_mem_support)
    · exact .inl s.end_mem_support
  · intro z hz
    rw [Walk.support_reverse,List.mem_reverse] at hz
    exact ⟨(mem z).mpr (.inr (.inl hz)), abs_le.mpr
      ⟨le_of_not_gt (hq z hz), le_of_not_gt (hs z (sub _ (.inr hz)))⟩⟩
  · intro z hz hza hzb
    rw [Walk.support_reverse,List.mem_reverse]
    rcases (mem z).mp hz with h | h | h | rfl
    · exact (hza h).elim
    · exact h
    · exact (hzb h).elim
    · exact q.start_mem_support

/-- The horizontal crossing connects to the bottom of the rung, even if
the original crossing made arbitrarily many excursions beyond the cell.
Every retained vertex on the way to the seed is strictly below the lid. -/
theorem wall (hr : 100*T.dMax ≤ r) (hξ : ξ ∈ rectangles T false (boxes o r)) :
    Nonempty (Wall T o r ξ) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨x,y,p,hx,hy,hw⟩ := horizontal_walk (T := T) (o := o) (ξ := ξ) (c := false)
    (l := -(14*r/10)) (h := 14*r/10) (b := -(6*r/10)) (t := -(5*r/10))
    (by linarith) (by linarith) (hξ _ (by simp [boxes]))
  obtain ⟨a,b,w,ha,hb,sub,u,v,q,hu,hv,hq,hint⟩ :=
    trim (o := o) hr p (by linarith) (by linarith)
  have strip (z : T.V) (hz : z ∈ w.support) :
      -(61*r/100) ≤ Y T o z ∧ Y T o z ≤ -(49*r/100) ∧ ξ z = false := by
    obtain ⟨⟨_,_,lo,hi⟩,hc⟩ := hw z (sub z hz)
    exact ⟨by linarith, by linarith, hc⟩
  obtain ⟨d,t,g,hd,ht,hg⟩ := vertical_walk (T := T) (o := o) (ξ := ξ) (c := false)
    (l := -(r/10)) (h := r/10) (b := -(435*r/100)) (t := -(35*r/100))
    (by linarith) (by linarith) (hξ _ (by simp [boxes]))
  obtain ⟨j,hj,hj'⟩ := meet q g (o := o) (l := -r) (h := r)
    (b := -(61*r/100)) (t := -(49*r/100))
    (by linarith) (by linarith) hu hv (by linarith) (by linarith)
    (fun z hz => ⟨(strip z (hq z hz).1).1,(strip z (hq z hz).1).2.1⟩)
    (by
      intro z hz
      obtain ⟨hl,hh,_⟩ := (hg z hz).1
      constructor <;> linarith)
  refine ⟨⟨a,b,w,ha,hb,strip,fun z hz hza hzb => (hq z (hint z hz hza hzb)).2, ?_⟩⟩
  intro z hz hX
  have hza : z ≠ a := by rintro rfl; linarith [(abs_le.mp hX).1]
  have hzb : z ≠ b := by rintro rfl; linarith [(abs_le.mp hX).2]
  obtain ⟨f,hf⟩ := within q (hint z hz hza hzb) hj
  obtain ⟨g',hg'⟩ := within g hj' g.start_mem_support
  refine ⟨d,by linarith,f.append g',?_⟩
  intro k hk
  rw [Walk.mem_support_append_iff] at hk
  rcases hk with hk | hk
  · obtain ⟨hk',hkX⟩ := hq k (hf k hk)
    obtain ⟨lo,hi,hc⟩ := strip k hk'
    exact ⟨.inl ⟨hkX,abs_le.mpr ⟨by linarith,by linarith⟩⟩,hc,by linarith⟩
  · obtain ⟨⟨hl,hh,lo,hi⟩,hc⟩ := hg k (hg' k hk)
    exact ⟨.inr ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
      hc,by linarith⟩

namespace Wall

variable (W : Wall T o r ξ)

private theorem adjacent (hr : 100*T.dMax ≤ r) (z : T.V) (hz : z ∈ W.w.support) :
    ∃ v ∈ W.w.support, T.G.Adj z v := by
  have hne : W.left ≠ W.right := by
    intro he
    have h := W.left_lt
    rw [he] at h
    linarith [W.right_gt,T.dMax_pos]
  have hl : 2 ≤ W.w.support.length := by
    have len {x y : T.V} (p : T.G.Walk x y) (hn : x ≠ y) : 2 ≤ p.support.length := by
      cases p with
      | nil => exact (hn rfl).elim
      | cons => simp [Walk.length_support]
    exact len W.w hne
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hz
  have h := isVertexWalk_of_walk W.w
  cases i with
  | zero => exact ⟨_, List.getElem_mem _, h 0 (by omega)⟩
  | succ i => exact ⟨_, List.getElem_mem _, (h i hi).symm⟩

theorem neighbor (hr : 100*T.dMax ≤ r) (z : T.V) (hz : z ∈ W.w.support) :
    ∃ v, T.G.Adj z v := by
  obtain ⟨v,_,e⟩ := W.adjacent hr z hz
  exact ⟨v,e⟩

/-- Even the two outer endpoints are at most one mesh length
outside the horizontal span of the field. -/
theorem x_bound (hr : 100*T.dMax ≤ r) (z : T.V) (hz : z ∈ W.w.support) :
    |X T o z| ≤ 11*r/10 + T.dMax := by
  obtain ⟨v,hv,e⟩ := W.adjacent hr z hz
  have hd := T.dMax_pos
  by_cases hl : z = W.left
  · have h₁ := W.left_lt
    rw [← hl] at h₁
    have h₂ : v ≠ W.right := by
      intro he
      have h₃ := W.right_gt
      rw [← he] at h₃
      linarith [stepX e.symm o]
    have h₃ := abs_le.mp (W.interior v hv (hl ▸ e.ne.symm) h₂)
    exact abs_le.mpr ⟨by linarith [stepX e.symm o], by linarith⟩
  by_cases hh : z = W.right
  · have h₁ := W.right_gt
    rw [← hh] at h₁
    have h₂ : v ≠ W.left := by
      intro he
      have h₃ := W.left_lt
      rw [← he] at h₃
      linarith [stepX e o]
    have h₃ := abs_le.mp (W.interior v hv h₂ (hh ▸ e.ne.symm))
    exact abs_le.mpr ⟨by linarith, by linarith [stepX e o]⟩
  exact (W.interior z hz hl hh).trans (by linarith)

end Wall

namespace Bar

variable (B : Bar T o r ξ)

/-- The lower bar is supported in its own narrow horizontal strip. -/
theorem bounds (z : T.V) (hz : z ∈ B.w.support) :
    |X T o z| ≤ 35*r/100 ∧ -(42*r/10) ≤ Y T o z ∧ Y T o z ≤ -(38*r/10) := by
  obtain ⟨hx,hl,hh,_⟩ := B.support z hz
  exact ⟨hx,hl,hh⟩

theorem white (z : T.V) (hz : z ∈ B.w.support) : ξ z = false :=
  (B.support z hz).2.2.2

theorem neighbor (z : T.V) (hz : z ∈ B.w.support) : ∃ v, T.G.Adj z v := by
  have hn : B.left ≠ B.right := by
    intro he
    have h := B.left_le
    rw [he] at h
    linarith [B.right_ge,B.pos]
  exact SwitchArrival.neighbor B.w hn hz

/-- Intersection from a vertical crossing of the narrow part of the field. -/
theorem meet_stem (p : T.G.Walk x y) (hx : Y T o x ≤ -(42*r/10))
    (hy : -(38*r/10) ≤ Y T o y) (hp : ∀ z ∈ p.support, |X T o z| ≤ r/4) :
    ∃ z ∈ p.support, z ∈ B.w.support := by
  have hr := B.pos
  obtain ⟨z,hz,hz'⟩ := meet B.w p (o := o) (l := -(r/4)) (h := r/4)
    (b := -(42*r/10)) (t := -(38*r/10))
    (by linarith) (by linarith) (by linarith [B.left_le]) (by linarith [B.right_ge])
    hx hy (fun z hz => (B.bounds z hz).2) (fun z hz => abs_le.mp (hp z hz))
  exact ⟨z,hz',hz⟩

/-- Walk back from the seed and stop just before the first visit above
the stem. No assumption is made about the path in the upper part. -/
theorem hits (p : T.G.Walk x y) (hx : -(75*r/100) ≤ Y T o x)
    (hy : Y T o y ≤ -(425*r/100)) (hp : ∀ z ∈ p.support, field T o r z) :
    ∃ z ∈ p.support, z ∈ B.w.support := by
  have hr := B.mesh
  have hpos := B.pos
  let top := {z | -(2*r) ≤ Y T o z}
  obtain ⟨z,hz,u,q,e,t,he,hq⟩ := first_entry p.reverse (B := top)
    (show ¬ -(2*r) ≤ Y T o y by linarith) ⟨x,p.reverse.end_mem_support,by
      change -(2*r) ≤ Y T o x; linarith⟩
  have sub (a) (ha : a ∈ q.support) : a ∈ p.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse, he, Walk.mem_support_append_iff]
    exact Or.inl ha
  change -(2*r) ≤ Y T o z at hz
  have hu : -(38*r/10) ≤ Y T o u := by linarith [Pool.stepY e.symm o]
  have bound (a) (ha : a ∈ q.support) : |X T o a| ≤ r/4 := by
    rcases hp a (sub a ha) with ⟨_,h⟩ | ⟨h,_⟩
    · have hh : ¬ -(2*r) ≤ Y T o a := hq a ha
      linarith [(abs_le.mp h).1]
    · exact h
  obtain ⟨a,ha,ha'⟩ := B.meet_stem q (by linarith) hu bound
  exact ⟨a,sub a ha,ha'⟩

/-- Any path leaving the south mouth reaches the low side of the bar
while still inside the angular collar. The quadrilateral label 4 is the
angular label 4-1. -/
theorem south (p : T.G.Walk x y) (hx : ‖T.pos x-o‖ < 18*r/5)
    (hy : 48*r/10 ≤ ‖T.pos y-o‖)
    (hp : ∀ z ∈ p.support,
      z ∈ Aim.lane T (18*r/5) o (SwitchArrival.inner ((4 : Fin 5)-1))) :
    ∃ z ∈ p.support, z ∈ B.w.support := by
  have hr := B.mesh
  have hpos := B.pos
  let far := {z : T.V | 48*r/10 ≤ ‖T.pos z-o‖}
  obtain ⟨z,hz,u,q,e,t,he,hq⟩ := first_entry p (B := far)
    (show ¬48*r/10 ≤ ‖T.pos x-o‖ by linarith) ⟨y,p.end_mem_support,hy⟩
  have sub (v) (hv : v ∈ q.support) : v ∈ p.support := by
    rw [he, Walk.mem_support_append_iff]; exact Or.inl hv
  have port (v) (hv : v ∈ q.support) :
      |X T o v| ≤ r/100 ∧ Y T o v ≤ -(35*r/10) := by
    have hh : ¬48*r/10 ≤ ‖T.pos v-o‖ := hq v hv
    exact SwitchArrival.lane_ports (j := 4) hr (hp v (sub v hv)) (by linarith)
  have hu : Y T o u ≤ -(42*r/10) := by
    obtain ⟨hl,hh⟩ := port u q.end_mem_support
    have hn := Pool.norm_le T o u
    rw [abs_of_nonpos (by linarith : Y T o u ≤ 0)] at hn
    have ht := norm_add_le (T.pos z - T.pos u) (T.pos u-o)
    rw [sub_add_sub_cancel] at ht
    change 48*r/10 ≤ ‖T.pos z-o‖ at hz
    linarith [T.edge_dist_le_dMax e.symm]
  have hx' : -(38*r/10) ≤ Y T o x := by
    have h : |Y T o x| ≤ ‖T.pos x - o‖ := Complex.abs_im_le_norm _
    linarith [(abs_le.mp h).1]
  obtain ⟨v,hv,hv'⟩ := B.meet_stem q.reverse hu hx' (by
    intro v hv
    rw [Walk.support_reverse,List.mem_reverse] at hv
    linarith [(port v hv).1])
  rw [Walk.support_reverse,List.mem_reverse] at hv
  exact ⟨v,sub v hv,hv'⟩

theorem route {k : List T.V} (hr : 100*T.dMax ≤ r) (hR : 5*r ≤ R)
    (h : Aim.Route T ω (18*r/5) R o (SwitchArrival.inner (4-1)) 4 k) :
    ∃ z ∈ k, z ∈ B.w.support := by
  have hn := h.length
  have hne := List.ne_nil_of_length_pos (show 0 < k.length by omega)
  obtain ⟨p,hp⟩ := walk_of_isVertexWalk k hne h.walk
  have hx : ‖T.pos (k.head hne)-o‖ < 18*r/5 := by
    rw [List.head_eq_getElem]; exact h.start.2
  have hy : 48*r/10 ≤ ‖T.pos (k.getLast hne)-o‖ := by
    rw [List.getLast_eq_getElem]
    linarith [h.reaches,T.dMax_pos]
  obtain ⟨z,hz,hz'⟩ := B.south p hx hy (by
    rw [hp]; exact fun v hv => (h.inside v hv).2.1)
  rw [hp] at hz
  exact ⟨z,hz,hz'⟩

end Bar

end

end PercolationRSW.FiveQuad.Source
