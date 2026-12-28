-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrder
public import PercolationRSW.FlatGrid
public import PercolationRSW.FlatInput
public import PercolationRSW.FlatPictureStubs

@[expose] public section

/-!
# From vertex paths to rim contacts

Use every primal edge induced by the list of sites. This gives the same
set after reversing a path. At a contact in the interior of an edge,
both incident sites are strictly less than one mesh from the contact.
Consequently the free cap controls even a tangency to the inner square.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open Set GuardAnnuli Annular
open Square (blend)

variable {T : PeriodicTriangulation} {l k : List T.V} {u v : T.V}
  {out : Bool} {R t η : ℝ} {f : Face} {x y z : ℂ}

def drawing (T : PeriodicTriangulation) (l : List T.V) : Set ℂ :=
  {x | ∃ u ∈ l, ∃ v ∈ l, T.G.Adj u v ∧ x ∈ closedSeg (T.pos u) (T.pos v)}

@[simp] theorem drawing_reverse (T : PeriodicTriangulation) (l : List T.V) :
    drawing T l.reverse = drawing T l := by
  ext
  simp [drawing]

theorem drawing_disjoint (hd : l.Disjoint k) : Disjoint (drawing T l) (drawing T k) := by
  have ne {a b : T.V} (ha : a ∈ l) (hb : b ∈ k) : a ≠ b := by
    rintro rfl
    exact hd ha hb
  apply Set.disjoint_left.mpr
  rintro x ⟨_,hu,_,hv,e,hx⟩ ⟨_,ha,_,hb,d,hy⟩
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints e d
    (ne hu ha) (ne hu hb) (ne hv ha) (ne hv hb)) hx hy

theorem drawing_upper (h : ∀ u ∈ l, 0 < (T.pos u).im) : ∀ x ∈ drawing T l, 0 < x.im := by
  rintro _ ⟨u,hu,v,hv,_,a,ha,hb,rfl⟩
  rw [Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  rcases hb.eq_or_lt with rfl|hb
  · simpa using h v hv
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb) (h u hu))
    (mul_nonneg ha (h v hv).le)

private theorem join_edge (hu : u ∈ l) (hv : v ∈ l) (he : T.G.Adj u v)
    (hx : x ∈ closedSeg (T.pos u) (T.pos v)) : JoinedIn (drawing T l) (T.pos u) x := by
  obtain ⟨a,ha,hb,rfl⟩ := hx
  have hc := (convex_Icc (0 : ℝ) a).isPathConnected ⟨0,le_rfl,ha⟩
  have hf : Continuous (blend (T.pos u) (T.pos v)) := by unfold blend; fun_prop
  have hj := (hc.joinedIn 0 ⟨le_rfl,ha⟩ a ⟨ha,le_rfl⟩).map hf.continuousOn
  rw [show blend (T.pos u) (T.pos v) 0 = T.pos u by simp [blend]] at hj
  refine hj.mono ?_
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨u,hu,v,hv,he,s,hs.1,hs.2.trans hb,rfl⟩

theorem drawing_joined (hw : IsVertexWalk T.G l) (hx : x ∈ drawing T l) (hy : y ∈ drawing T l) :
    JoinedIn (drawing T l) x y := by
  have hn : 0 < l.length := List.length_pos_of_mem hx.choose_spec.1
  have toSite (i : ℕ) (hi : i < l.length) (hm : T.pos l[i] ∈ drawing T l) :
      JoinedIn (drawing T l) (T.pos l[0]) (T.pos l[i]) := by
    induction i with
    | zero => exact JoinedIn.refl hm
    | succ i ih =>
      have e := join_edge (List.getElem_mem (show i < l.length by omega))
        (List.getElem_mem hi) (hw i hi) (Strip.last_mem _ _)
      exact (ih _ e.source_mem).trans e
  have link (z : ℂ) (hz : z ∈ drawing T l) : JoinedIn (drawing T l) (T.pos l[0]) z := by
    obtain ⟨u,hu,v,hv,he,hz⟩ := hz
    have e := join_edge hu hv he hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    exact (toSite i hi e.source_mem).trans e
  exact (link x hx).symm.trans (link y hy)

/-- Physical point of the panel's exit line at the given local height. -/
def foot (out : Bool) (R : ℝ) (f : Face) (a : ℝ) : ℂ :=
  unframe (f.direction out).angle (f.origin out R) ⟨8*R,a⟩

theorem view_foot (f : Face) (out : Bool) (R a : ℝ) :
    f.view out R (foot out R f a) = ⟨8*R,a⟩ := frame_unframe _ _ _

theorem foot_view (hr : (f.view out R x).re = 8*R) :
    foot out R f (f.view out R x).im = x := by
  have e : (⟨8*R,(f.view out R x).im⟩ : ℂ) = f.view out R x := Complex.ext hr.symm rfl
  rw [foot,e,Face.view,unframe_frame]

/-- The marked point itself belongs to the drawing, even if the path
also reaches the same face earlier. -/
theorem hit (h : FreeEnd T out R t η f z l) (hw : IsVertexWalk T.G l) :
    foot out R f z.im ∈ drawing T l := by
  obtain ⟨w,hs,_,_,hn,hz⟩ := h.suffix
  have hc : l.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  refine ⟨_,hs.subset (List.getElem_mem (show 0 < w.length by omega)),
    _,hs.subset (List.getElem_mem (show 1 < w.length by omega)),
    (hc.suffix hs).getElem 0 hn,?_⟩
  rw [Face.view,Face.view,frame_closedSeg] at hz
  obtain ⟨p,hp,e⟩ := hz
  rw [show foot out R f z.im = p by
    rw [foot,show (⟨8*R,z.im⟩ : ℂ) = z from Complex.ext h.face.symm rfl,← e,unframe_frame]]
  exact hp

private theorem near_open (e : T.G.Adj u v) (hx : x ∈ openSeg (T.pos u) (T.pos v)) :
    ‖x - T.pos u‖ < T.dMax := by
  obtain ⟨a,ha,hb,hx⟩ := hx
  have eq : x - T.pos u = (a : ℂ) * (T.pos v - T.pos u) := by rw [hx]; push_cast; ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  exact (mul_le_mul_of_nonneg_left (T.edge_dist_le_dMax e.symm) ha.le).trans_lt
    (mul_lt_of_lt_one_left T.dMax_pos hb)

/-- Both caps apply to an open edge contact. At a vertex only that vertex is used. -/
theorem contact (h : FreeEnd T out R t η f z l) (sz : Size T R t)
    (hx : x ∈ drawing T l) (hr : box x = R) :
    (f.view out R x).re = 8*R ∧
      |(f.view out R x).im - z.im| < 2*rad η (8*R) (3/4) := by
  have cap (u : T.V) (hu : u ∈ l) (hd : ‖x - T.pos u‖ < T.dMax) :
      (f.view out R x).re = 8*R ∧
      |(f.view out R (T.pos u)).im - z.im| < 2*rad η (8*R) (3/4) := by
    have hz : level out R x = 0 := by simp [level,hr,sign]
    obtain ⟨hs,hc⟩ := h.cap u hu (by linarith [level_le out R x (T.pos u)])
    have hd' := abs_le.mp (f.bounds x (T.pos u)).1
    have ha := abs_le.mp (f.bounds x (T.pos u)).2
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
    have hp : 0 < f.depth x := by linarith [sz.mesh,sz.small,sz.tp]
    have hq : |f.along x| ≤ f.depth x := by
      rw [abs_le]
      constructor <;> linarith [sz.mesh,sz.tp]
    rw [f.box,abs_of_pos hp,max_eq_left hq] at hr
    refine ⟨by simp [f.view_eq,hr,sign],(Complex.abs_im_le_norm _).trans_lt hc⟩
  obtain ⟨u,hu,v,hv,e,hs⟩ := hx
  rcases Strip.seg_cases hs with he|he|he
  · subst x
    exact cap u hu (by simpa using T.dMax_pos)
  · subst x
    exact cap v hv (by simpa using T.dMax_pos)
  obtain ⟨h₁,h₂⟩ := cap u hu (near_open e he)
  have h₃ := (cap v hv (near_open e.symm ((Strip.open_rev _ _) ▸ he))).2
  have hseg : f.view out R x ∈
      closedSeg (f.view out R (T.pos u)) (f.view out R (T.pos v)) := by
    unfold Face.view
    rw [frame_closedSeg]
    exact ⟨x,hs,rfl⟩
  refine ⟨h₁,?_⟩
  obtain ⟨a,ha,hb,eq⟩ := hseg
  rw [eq,Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul,abs_lt]
  rw [abs_lt] at h₂ h₃
  rcases hb.eq_or_lt with rfl|hb
  · simpa using h₃
  constructor
  · linarith only [mul_lt_mul_of_pos_left h₂.1 (sub_pos.mpr hb),mul_le_mul_of_nonneg_left h₃.1.le ha]
  · linarith only [mul_lt_mul_of_pos_left h₂.2 (sub_pos.mpr hb),mul_le_mul_of_nonneg_left h₃.2.le ha]

end PercolationRSW.ArmSweep.Flat.PairOrder
