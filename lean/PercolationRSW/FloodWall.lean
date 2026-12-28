-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodHex

@[expose] public section

/-!
# A horizontal walk on the upper outer rim of a flooded set

Run Hex with the two exterior strips and the high part of the rim
as one color. A vertical walk of the other color, followed from its
top, must enter the flooded set before leaving the height range of
the barrier. Trim the resulting horizontal walk at its two strip
contacts, keeping precisely one extra edge at each end.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.FiveQuad.FloodWall

open SwitchArrival SimpleGraph
open scoped Classical

variable {T : PeriodicTriangulation} {o : ℂ} {r : ℝ} {K : Set T.V}
  {a b u v : T.V}

/-- The walk itself consists entirely of genuine exterior neighbors.
The two named extra vertices are strictly outside the horizontal interval. -/
structure Wall (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Set T.V) where
  x : T.V
  y : T.V
  walk : T.G.Walk x y
  west : T.V
  east : T.V
  enter : T.G.Adj west x
  leave : T.G.Adj y east
  west_lt : X T o west < -(11*r/10)
  east_gt : 11*r/10 < X T o east
  left : X T o x ≤ -(108*r/100)
  right : 108*r/100 ≤ X T o y
  inside : ∀ z ∈ walk.support, |X T o z| ≤ 11*r/10 ∧
    -(61*r/100) ≤ Y T o z ∧ Y T o z ≤ -(15*r/100) ∧
    z ∉ K ∧ ∃ w ∈ K, T.G.Adj z w

namespace Wall

variable (H : Wall T o r K)

def wide : T.G.Walk H.west H.east := .cons H.enter (H.walk.concat H.leave)

theorem wide_support : H.wide.support = H.west :: (H.walk.support ++ [H.east]) := by
  rw [wide,Walk.support_cons,Walk.support_concat]

end Wall

private lemma edge (o : ℂ) (e : T.G.Adj u v) :
    |X T o u - X T o v| ≤ T.dMax ∧ |Y T o u - Y T o v| ≤ T.dMax := by
  unfold X Y
  rw [← Complex.sub_re,← Complex.sub_im,sub_sub_sub_cancel_right]
  exact ⟨(Complex.abs_re_le_norm _).trans (T.edge_dist_le_dMax e),
    (Complex.abs_im_le_norm _).trans (T.edge_dist_le_dMax e)⟩

/-- Stop one step before the first failure of P. -/
private lemma stop (w : T.G.Walk a b) (P : T.V → Prop)
    (ha : P a) (hh : ∃ z ∈ w.support, ¬ P z) :
    ∃ y z, ∃ p : T.G.Walk a y, T.G.Adj y z ∧ z ∈ w.support ∧ ¬ P z ∧
      ∀ v ∈ p.support, v ∈ w.support ∧ P v := by
  induction w with
  | nil =>
    obtain ⟨z,hz,h⟩ := hh
    exact (h ((List.mem_singleton.mp hz).symm ▸ ha)).elim
  | @cons x u y e w ih =>
    by_cases h : P u
    · obtain ⟨z,hz,hz'⟩ := hh
      obtain ⟨b,c,p,hb,hc,hc',hp⟩ :=
        ih h ⟨z,(List.mem_cons.mp hz).resolve_left (by rintro rfl; contradiction),hz'⟩
      refine ⟨b,c,.cons e p,hb,List.mem_cons_of_mem _ hc,hc',fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨List.mem_cons_self ..,ha⟩
      exact ⟨List.mem_cons_of_mem _ (hp v hv).1,(hp v hv).2⟩
    · refine ⟨x,u,.nil,e,List.mem_cons_of_mem _ w.start_mem_support,h,?_⟩
      intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨List.mem_cons_self ..,ha⟩

private def good (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Set T.V)
    (z : T.V) : Prop :=
  11*r/10 < |X T o z| ∨
    (-(61*r/100) ≤ Y T o z ∧ z ∉ K ∧ ∃ w ∈ K, T.G.Adj z w)

/-- Follow the opposing crossing down from its top, stopping at the first
site in K or at height at most the lower edge of the barrier. In the
second case the stopped walk still has to intersect the barrier. -/
private theorem impossible (hr : 100*T.dMax ≤ r)
    (W : T.G.Walk a b) (hx : X T o a < -(11*r/10)) (hy : 11*r/10 < X T o b)
    (hband : ∀ z ∈ W.support, -(61*r/100) ≤ Y T o z ∧ Y T o z ≤ -(49*r/100))
    (hcut : ∀ z ∈ W.support, |X T o z| ≤ 11*r/10 → z ∈ K)
    (hK : ∀ z ∈ K, |X T o z| ≤ 11*r/10 ∧ Y T o z ≤ -(16*r/100))
    (vertical : T.G.Walk u v) (hu : Y T o u ≤ -(115*r/100)) (hv : 115*r/100 ≤ Y T o v)
    (hbad : ∀ z ∈ vertical.support, ¬ good T o r K z) : False := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  let P (z : T.V) := -(61*r/100) < Y T o z ∧ z ∉ K
  have htop : P v := ⟨by linarith,fun h => by linarith [(hK v h).2]⟩
  have hbot : ¬ P u := fun h => by linarith [h.1]
  obtain ⟨c,d,p,e,hd,hd',hs⟩ := stop vertical.reverse P htop
    ⟨u,vertical.reverse.end_mem_support,hbot⟩
  have hc := hs c p.end_mem_support
  have bad (z) (hz : z ∈ vertical.reverse.support) : ¬ good T o r K z :=
    hbad z (by simpa using hz)
  have hfree : d ∉ K := fun h =>
    bad c hc.1 (Or.inr ⟨hc.2.1.le,hc.2.2,d,h,e⟩)
  have hlow : Y T o d ≤ -(61*r/100) := le_of_not_gt fun h => hd' ⟨h,hfree⟩
  let q := (p.concat e).reverse
  have hq (z) (hz : z ∈ q.support) : |X T o z| ≤ 11*r/10 ∧ z ∉ K := by
    have aux (hm : z ∈ vertical.reverse.support) : |X T o z| ≤ 11*r/10 :=
      le_of_not_gt (fun h => bad z hm (Or.inl h))
    simp only [q,Walk.support_reverse,List.mem_reverse,Walk.support_concat,
      List.mem_append,List.mem_singleton] at hz
    rcases hz with hz|rfl
    · exact ⟨aux (hs z hz).1,(hs z hz).2.2⟩
    · exact ⟨aux hd,hfree⟩
  obtain ⟨z,hz,hz'⟩ := SwitchArrival.meet (o := o) W q
    (l := -(11*r/10)) (h := 11*r/10) (b := -(61*r/100)) (t := -(49*r/100))
    (by linarith) (by linarith) hx.le hy.le hlow (by linarith) hband
    (fun z hz => abs_le.mp (hq z hz).1)
  exact (hq z hz').2 (hcut z hz (hq z hz').1)

/-- Take the prefix preceding the first strict eastern exit, then the
suffix following the last western exit. Neither discarded portion is
needed for connectivity of the resulting walk. -/
private theorem trim (hr : 100*T.dMax ≤ r) (p : T.G.Walk u v)
    (hu : X T o u ≤ -(115*r/100)) (hv : 115*r/100 ≤ X T o v)
    (hp : ∀ z ∈ p.support, good T o r K z)
    (hK : ∀ z ∈ K, |X T o z| ≤ 11*r/10 ∧ Y T o z ≤ -(16*r/100)) :
    Nonempty (Wall T o r K) := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨y,e,q,he,_,he',hq⟩ := stop p (fun z => X T o z ≤ 11*r/10)
    (by linarith) ⟨v,p.end_mem_support,by linarith⟩
  have hye : 108*r/100 ≤ X T o y := by linarith [(abs_le.mp (edge o he).1).1]
  obtain ⟨x,w,s,hw,_,hw',hs⟩ := stop q.reverse (fun z => -(11*r/10) ≤ X T o z)
    (by linarith) ⟨u,q.reverse.end_mem_support,by linarith⟩
  have hxw : X T o x ≤ -(108*r/100) := by linarith [(abs_le.mp (edge o hw).1).2]
  refine ⟨⟨x,y,s.reverse,w,e,hw.symm,he,lt_of_not_ge hw',lt_of_not_ge he',hxw,hye,?_⟩⟩
  intro z hz
  rw [Walk.support_reverse,List.mem_reverse] at hz
  obtain ⟨hz',hl⟩ := hs z hz
  rw [Walk.support_reverse,List.mem_reverse] at hz'
  obtain ⟨hzp,hh⟩ := hq z hz'
  have hbox := abs_le.mpr (And.intro hl hh)
  obtain ⟨hlo,hfree,k,hk,ha⟩ := (hp z hzp).resolve_left hbox.not_gt
  have hhi : Y T o z ≤ -(15*r/100) := by
    linarith [(abs_le.mp (edge o ha).2).2,(hK k hk).2]
  exact ⟨hbox,hlo,hhi,hfree,k,hk,ha⟩

/-- The entire inner walk is in the rim. No connectedness or color
assumption on the remainder of K is required. -/
theorem wall (hr : 100*T.dMax ≤ r)
    (W : T.G.Walk a b) (hx : X T o a < -(11*r/10)) (hy : 11*r/10 < X T o b)
    (hband : ∀ z ∈ W.support, -(61*r/100) ≤ Y T o z ∧ Y T o z ≤ -(49*r/100))
    (hcut : ∀ z ∈ W.support, |X T o z| ≤ 11*r/10 → z ∈ K)
    (hK : ∀ z ∈ K, |X T o z| ≤ 11*r/10 ∧ Y T o z ≤ -(16*r/100)) :
    Nonempty (Wall T o r K) := by
  rcases FloodHex.cross T o hr (good T o r K) with
    ⟨u,v,p,hu,hv,hp⟩ | ⟨u,v,p,hu,hv,hp⟩
  · exact trim hr p hu hv (fun z hz => (hp z hz).2.2) hK
  · exact (impossible hr W hx hy hband hcut hK p hu hv (fun z hz => (hp z hz).2.2)).elim

namespace Wall

variable (H : Wall T o r K)

theorem core_iff {z : T.V} (hz : z ∈ H.wide.support) :
    |X T o z| ≤ 11*r/10 ↔ z ∈ H.walk.support := by
  refine ⟨fun h => ?_,fun h => (H.inside _ h).1⟩
  rw [H.wide_support,List.mem_cons,List.mem_append,List.mem_singleton] at hz
  rcases hz with rfl|h'|rfl
  · exact (H.west_lt.not_ge (abs_le.mp h).1).elim
  · exact h'
  · exact (H.east_gt.not_ge (abs_le.mp h).2).elim

theorem wide_bounds (hr : 100*T.dMax ≤ r) (z : T.V) (hz : z ∈ H.wide.support) :
    |X T o z| ≤ 111*r/100 ∧ -(62*r/100) ≤ Y T o z ∧ Y T o z ≤ -(14*r/100) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  have near {u v : T.V} (e : T.G.Adj u v) (hv : v ∈ H.walk.support) :
      |X T o u| ≤ 111*r/100 ∧ -(62*r/100) ≤ Y T o u ∧ Y T o u ≤ -(14*r/100) := by
    obtain ⟨hx,hy,hy',_⟩ := H.inside _ hv
    obtain ⟨a,b⟩ := edge o e
    rw [abs_le] at hx a b ⊢
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rw [H.wide_support,List.mem_cons,List.mem_append,List.mem_singleton] at hz
  rcases hz with rfl|h|rfl
  · exact near H.enter H.walk.start_mem_support
  · obtain ⟨hx,hy,hy',_⟩ := H.inside _ h
    exact ⟨by linarith,by linarith,by linarith⟩
  · exact near H.leave.symm H.walk.end_mem_support

theorem wide_rim (z : T.V) (hz : z ∈ H.wide.support) (hx : |X T o z| ≤ 11*r/10) :
    z ∉ K ∧ ∃ w ∈ K, T.G.Adj z w :=
  (H.inside z ((H.core_iff hz).mp hx)).2.2.2

end Wall

/-- The wide version has exactly one extra edge at each end, with
both extra sites still in the vertical bounds. -/
theorem cross (hr : 100*T.dMax ≤ r)
    (W : T.G.Walk a b) (hx : X T o a < -(11*r/10)) (hy : 11*r/10 < X T o b)
    (hband : ∀ z ∈ W.support, -(61*r/100) ≤ Y T o z ∧ Y T o z ≤ -(49*r/100))
    (hcut : ∀ z ∈ W.support, |X T o z| ≤ 11*r/10 → z ∈ K)
    (hK : ∀ z ∈ K, |X T o z| ≤ 11*r/10 ∧ Y T o z ≤ -(16*r/100)) :
    ∃ x y, ∃ h : T.G.Walk x y, X T o x ≤ -(11*r/10) ∧ 11*r/10 ≤ X T o y ∧
      ∀ z ∈ h.support, -(65*r/100) ≤ Y T o z ∧ Y T o z ≤ -(14*r/100) ∧
        (|X T o z| ≤ 11*r/10 → z ∉ K ∧ ∃ w ∈ K, T.G.Adj z w) := by
  obtain ⟨H⟩ := wall hr W hx hy hband hcut hK
  refine ⟨H.west,H.east,H.wide,H.west_lt.le,H.east_gt.le,fun z hz => ?_⟩
  obtain ⟨_,hl,hu⟩ := H.wide_bounds hr z hz
  exact ⟨by linarith [T.dMax_pos],hu,H.wide_rim z hz⟩

end PercolationRSW.FiveQuad.FloodWall
