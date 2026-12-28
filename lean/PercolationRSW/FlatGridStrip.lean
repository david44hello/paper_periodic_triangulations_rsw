-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridBars

@[expose] public section

/-!
# A narrow radial continuation from a transverse bar

Write M = 8R and w = ηM. Start the longitudinal crossing at M+w/8,
so both its end edges stay beyond the old face. The crossing of length
d reaches strictly past M+d, within distance w of the prescribed tip.
All coordinates in this file are those of the moved half-side.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.Radial

open GuardAnnuli
open HalfPlanePacking (Box)
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R d η s L : ℝ} {m l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u : Index m η} {i : Fin m}
  {ω : T.V → Bool} {c : Bool} {v : T.V}

def tip (R d : ℝ) (u : Index m η) (i : Fin m) : ℂ := ⟨8*R+d,(rounded R u i).im⟩

def strip (R d : ℝ) (u : Index m η) (i : Fin m) : Box :=
  ⟨⟨8*R + η*(8*R)/8 + d/2,(rounded R u i).im⟩,0,d/(η*(8*R)),η*(8*R)⟩

def crossing (T : PeriodicTriangulation) (out : Bool) (R d : ℝ) (u : Index m η)
    (i : Fin m) (c : Bool) : ArmSeparation.Event T :=
  (strip R d u i).crossing ((faces u i).moved out R T) c

theorem fits (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d) (hi : d ≤ L)
    (u : Index m η) (i : Fin m) : (strip R d u i).Fits s L := by
  have hw := mul_pos sc.pos sc.M_pos
  have hs := max_le_iff.mp sc.size
  simp only [Box.Fits,strip,div_mul_cancel₀ _ hw.ne']
  exact ⟨div_pos (hw.trans_le lo) hw,by linarith,lo.trans hi,by linarith,hi⟩

theorem price (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d) (hi : d ≤ L)
    (hR : HasUniformEuclideanRSW T p s L profile) (out : Bool) (u : Index m η) (i : Fin m)
    (c : Bool) : profile (d/(η*(8*R))) ≤ (T.percMeasure p).real (crossing T out R d u i c) :=
  (strip R d u i).rsw (T := (faces u i).moved out R T)
    (hR.reframe _ _) (fits sc lo hi u i) c

structure Track (R d : ℝ) (u : Index m η) (i : Fin m) (x : ℂ) : Prop where
  start : 8*R + η*(8*R)/10 ≤ x.re
  stop : x.re ≤ 8*R + d + η*(8*R)/5
  narrow : |x.im - (rounded R u i).im| ≤ 3*(η*(8*R))/5

def localSites (T : PeriodicTriangulation) (R d : ℝ) (u : Index m η) (i : Fin m) :=
  (T.ballVertsFinset (rounded R u i) (d + η*(8*R))).filter fun v => Track R d u i (T.pos v)

def sites (T : PeriodicTriangulation) (out : Bool) (R d : ℝ) (u : Index m η) (i : Fin m) :
    Finset T.V := localSites ((faces u i).moved out R T) R d u i

theorem track (hv : v ∈ sites T out R d u i) :
    Track R d u i ((faces u i).view out R (T.pos v)) := by
  rw [← Face.position]
  exact (Finset.mem_filter.mp hv).2

private theorem local_mem (sc : Scales s L η (8*R) l)
    (hR : HasUniformEuclideanRSW T p s L profile) {w : T.V} {x : ℂ}
    (he : T.G.Adj v w) (hd : ‖T.pos v - x‖ ≤ T.dMax)
    (hx : x ∈ rotatedRect 0 (strip R d u i).center d (η*(8*R))) :
    v ∈ localSites T R d u i := by
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im] at h₂
  simp [rotatedRect,strip,abs_le] at hx
  have hm := (sc.mesh hR).1
  have ht : Track R d u i (T.pos v) := by
    refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [T.dMax_pos]
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ he ?_,ht⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,show (rounded R u i).re = 8*R from rfl,
    abs_of_nonneg (by linarith [ht.start,T.dMax_pos] : 0 ≤ (T.pos v).re - 8*R)]
  linarith [ht.narrow,ht.stop,T.dMax_pos]

theorem local_inside (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d)
    (hR : HasUniformEuclideanRSW T p s L profile) (u : Index m η) (i : Fin m) :
    (strip R d u i).Inside T (localSites T R d u i) := by
  have hw := mul_pos sc.pos sc.M_pos
  have hn : 0 ≤ d/2 := by linarith
  simp only [Box.Inside,strip,div_mul_cancel₀ _ hw.ne']
  refine ⟨fun v w e hz => local_mem sc hR e (by rw [sub_self,norm_zero]; exact T.dMax_nonneg) hz,
    ?_,?_⟩
  · intro v w e x hx hL
    exact local_mem sc hR e (Annular.edge_near e hx).1
      ⟨by simp only [strip]; rw [hL.1,abs_neg,abs_of_nonneg hn],hL.2⟩
  · intro v w e x hx hU
    exact local_mem sc hR e.symm (Annular.edge_near e hx).2
      ⟨by simp only [strip]; rw [hU.1,abs_of_nonneg hn],hU.2⟩

theorem inside (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d)
    (hR : HasUniformEuclideanRSW T p s L profile) (out : Bool) (u : Index m η) (i : Fin m) :
    (strip R d u i).Inside ((faces u i).moved out R T) (sites T out R d u i) :=
  local_inside sc lo (hR.reframe _ _) u i

theorem depends (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d)
    (hR : HasUniformEuclideanRSW T p s L profile) (out : Bool) (u : Index m η) (i : Fin m)
    (c : Bool) : DependsOnFinset (crossing T out R d u i c) (sites T out R d u i) :=
  (strip R d u i).depends (T := (faces u i).moved out R T) (inside sc lo hR out u i) c

theorem tip_near (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile)
    {x : ℂ} (hd : ‖T.pos v - x‖ ≤ T.dMax)
    (hx : x ∈ rectRightSide 0 (strip R d u i).center d (η*(8*R))) :
    ‖T.pos v - tip R d u i‖ ≤ η*(8*R) ∧ 8*R+d < (T.pos v).re := by
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  rw [Complex.sub_re] at he
  simp [rectRightSide,strip] at hx
  have hm := (sc.mesh hR).1
  constructor
  · have h := norm_add_le (T.pos v - x) (x - tip R d u i)
    rw [sub_add_sub_cancel] at h
    have htip : ‖x - tip R d u i‖ ≤ η*(8*R) - T.dMax := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp only [Complex.sub_re,Complex.sub_im,tip]
      rw [abs_of_nonneg (by linarith [T.dMax_pos] : 0 ≤ x.re - (8*R+d))]
      linarith [T.dMax_pos]
    linarith
  · linarith [T.dMax_pos]

structure Run (T : PeriodicTriangulation) (out : Bool) (R d : ℝ) (u : Index m η) (i : Fin m)
    (c : Bool) (ω : T.V → Bool) where
  path : List T.V
  len : 2 ≤ path.length
  walk : IsVertexWalk T.G path
  color : ∀ v ∈ path, ω v = c
  support : ∀ v ∈ path, v ∈ sites T out R d u i
  interior : ∀ k : ℕ, 0 < k → ∀ hk : k+1 < path.length,
    ((faces u i).moved out R T).pos path[k] ∈
      rotatedRect 0 (strip R d u i).center d (η*(8*R))
  left : ∃ x ∈ closedSeg (((faces u i).moved out R T).pos path[0])
      (((faces u i).moved out R T).pos path[1]),
    x ∈ rectLeftSide 0 (strip R d u i).center d (η*(8*R))
  right : ∃ x ∈ closedSeg (((faces u i).moved out R T).pos path[path.length-2])
      (((faces u i).moved out R T).pos path[path.length-1]),
    x ∈ rectRightSide 0 (strip R d u i).center d (η*(8*R))
  last : ‖(faces u i).view out R (T.pos path[path.length-1]) - tip R d u i‖ ≤ η*(8*R) ∧
    8*R+d < ((faces u i).view out R (T.pos path[path.length-1])).re

theorem run_of_crossing (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d)
    (hR : HasUniformEuclideanRSW T p s L profile) (h : ω ∈ crossing T out R d u i c) :
    Nonempty (Run T out R d u i c ω) := by
  obtain ⟨q,hq,hw,hc,hi,hl,hr⟩ := (strip R d u i).supported
    (T := (faces u i).moved out R T) (inside sc lo hR out u i) h
  simp only [strip,div_mul_cancel₀ _ (mul_pos sc.pos sc.M_pos).ne'] at hi hl hr
  refine ⟨⟨q,hq,hw,fun _ hv => (hc _ hv).2,fun _ hv => (hc _ hv).1,hi,hl,hr,?_⟩⟩
  obtain ⟨x,hx,hx'⟩ := hr
  have he := hw (q.length-2) (by omega)
  simp only [show q.length-2+1 = q.length-1 by omega] at he
  rw [← Face.position]
  exact tip_near (T := (faces u i).moved out R T) sc (hR.reframe _ _)
    (Annular.edge_near he hx).2 hx'

theorem Run.contact (q : Run T out R d u i c ω) (sc : Scales s L η (8*R) l)
    (lo : η*(8*R) ≤ d) {paths : Fin m → List T.V} {c' : Bool} {σ : T.V → Bool}
    (b : Bar T out R u paths i c' σ) : ∃ v ∈ b.path, v ∈ q.path := by
  have hw := mul_pos sc.pos sc.M_pos
  obtain ⟨v,hv,hv'⟩ := b.meet sc (x := (strip R d u i).center) (hw.trans_le lo).le hw.le
    (by simp only [strip]; linarith) (by simp only [strip]; linarith)
    (by simp only [strip,sub_self,abs_zero]; linarith [depth_le sc])
    q.len q.walk q.interior q.left q.right
  exact ⟨v,hv',hv⟩

variable {t : ℝ} {k : Fin m}

theorem width_le (sc : Scales s L η (8*R) l) (hsmall : rad η (8*R) (1/16) ≤ t/10) :
    η*(8*R) ≤ t/10 :=
  (depth_le sc).trans ((sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 3/4)).trans hsmall)

/-- Throughout a panel the moved normal is the signed square level.
This part uses the restriction on d, which is unnecessary for bar contact. -/
theorem side (sc : Scales s L η (8*R) l) (hsmall : rad η (8*R) (1/16) ≤ t/10)
    (hi : d ≤ 5*t) (hu : Admissible out R t u) (hv : v ∈ sites T out R d u i) :
    Side R t (faces u i) (T.pos v) := by
  obtain ⟨ha,hb,hy⟩ := track hv
  obtain ⟨hl,hr⟩ := hu.margin i
  have hw := mul_pos sc.pos sc.M_pos
  have hg := gap sc
  have hm := sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1/2)
  rw [abs_le] at hy
  have wall := ((faces u i).wall_iff out R (12*t) (T.pos v)).mp
    ⟨by linarith [depth_le sc],by linarith [depth_le sc]⟩
  rw [Face.view_eq] at ha hb
  refine ⟨?_,?_,wall⟩ <;> cases out <;> simp [sign] at ha hb <;>
    linarith only [ha,hb,hi,hw,width_le sc hsmall]

theorem level_eq (ht : Size T R t) (hv : Side R t (faces u i) (T.pos v)) :
    ((faces u i).view out R (T.pos v)).re = 8*R + level out R (T.pos v) := by
  rw [Face.view_eq,level,hv.depth ht.tp]

theorem levels (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t) (hu : Admissible out R t u)
    (hv : v ∈ sites T out R d u i) :
    η*(8*R)/10 ≤ level out R (T.pos v) ∧ level out R (T.pos v) ≤ d + η*(8*R)/5 := by
  obtain ⟨ha,hb,_⟩ := track hv
  rw [level_eq ht (side sc hsmall hi hu hv)] at ha hb
  constructor <;> linarith

theorem far (sc : Scales s L η (8*R) l) (hu : Admissible out R t u)
    (hik : i ≠ k) (hf : faces u i = faces u k) (hv : v ∈ sites T out R d u i) :
    3*rad η (8*R) (3/4) <
      |((faces u k).view out R (T.pos v)).im - (rounded R u k).im| := by
  have hw := (track hv).narrow
  rw [hf,abs_le] at hw
  have he := hu.spaced i k hik hf
  apply lt_of_not_ge
  intro hn
  rw [abs_le] at hn
  rcases lt_abs.mp he with h|h <;> linarith [depth_le sc,gap sc,sc.rad_pos (3/4)]

theorem disjoint (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t) (hu : Admissible out R t u)
    (hik : i ≠ k) : Disjoint (sites T out R d u i) (sites T out R d u k) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have hf := (side sc hsmall hi hu hv).unique (side sc hsmall hi hu hv') ht.tp
  linarith [far sc hu hik hf hv,(track hv').narrow,depth_le sc,sc.rad_pos (3/4)]

theorem Run.reaches (q : Run T out R d u i c ω) (sc : Scales s L η (8*R) l)
    (ht : Size T R t) (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t)
    (hu : Admissible out R t u) : ∃ x ∈ q.path,
      d < level out R (T.pos x) ∧ ‖(faces u i).view out R (T.pos x) - tip R d u i‖ ≤ η*(8*R) := by
  have hn := q.len
  have hv := List.getElem_mem (l := q.path) (n := q.path.length-1) (by omega)
  obtain ⟨ha,hb⟩ := q.last
  rw [level_eq ht (side sc hsmall hi hu (q.support _ hv))] at hb
  exact ⟨_,hv,by linarith,ha⟩

end PercolationRSW.ArmSweep.Flat.Grid.Radial
