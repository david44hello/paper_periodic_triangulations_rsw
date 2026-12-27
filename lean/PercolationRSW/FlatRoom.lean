-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatFaces

@[expose] public section

/-!
# Exclusion at the sides of the panels

Outside the protected neighbourhoods of the eight marked points, every
arrival at the square has an unambiguous half-side. An incoming neighbour
of any panel visit must lie between its walls. The estimates use the
signed square radius, so the same argument applies at the inner boundary.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli Annular

variable {T : PeriodicTriangulation} {R t : ℝ} {out : Bool} {f g : Face}
  {z w : ℂ} {u v : T.V}

theorem Size.tp (h : Size T R t) : 0 < t := by linarith [h.mesh,T.dMax_pos]
theorem Size.rp (h : Size T R t) : 0 < R := by linarith [h.small,h.tp]

def Away (R t : ℝ) (z : ℂ) : Prop := ∀ f : Face, ∀ b, 32*t ≤ ‖z - f.corner R b‖

def Side (R t : ℝ) (f : Face) (z : ℂ) : Prop :=
  R - 6*t ≤ f.depth z ∧ f.depth z ≤ R + 6*t ∧ 12*t < f.along z ∧ f.along z < R - 12*t

namespace Face

theorem box (f : Face) (z : ℂ) :
    GuardAnnuli.box z = max |f.depth z| |f.along z| := by
  rw [← f.1.box_coord z]
  unfold GuardAnnuli.box depth along sign
  split <;> simp

theorem bounds (f : Face) (z w : ℂ) :
    |f.depth z - f.depth w| ≤ ‖z-w‖ ∧ |f.along z - f.along w| ≤ ‖z-w‖ := by
  have hn : ‖f.1.coord (z-w)‖ = ‖z-w‖ := by
    rw [← f.1.frame_eq, norm_frame]
  have h₁ := (Complex.abs_re_le_norm _).trans hn.le
  have h₂ := (Complex.abs_im_le_norm _).trans hn.le
  rw [Axis.coord_sub,Complex.sub_re] at h₁
  rw [Axis.coord_sub,Complex.sub_im] at h₂
  refine ⟨h₁,?_⟩
  unfold along sign
  split
  · exact h₂
  · rwa [neg_sub_neg,abs_sub_comm]

theorem corner_dist (f : Face) (b : Bool) (R : ℝ) (z : ℂ) :
    ‖z - f.corner R b‖ ≤ |f.depth z - R| + |f.along z - (if b then R else 0)| := by
  rw [← norm_frame f.1.angle (f.corner R b) z,Axis.frame_eq,Axis.coord_sub,corner,point,
    Axis.coord_back]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,depth,along,sign]
  split
  · exact le_rfl
  · rw [sub_neg_eq_add,neg_sub_left,abs_neg,add_comm (f.1.coord z).im]

theorem exists_depth (z : ℂ) :
    ∃ f : Face, f.depth z = GuardAnnuli.box z ∧ 0 ≤ f.along z ∧ f.along z ≤ GuardAnnuli.box z := by
  have e : ∃ a : Axis, (a.coord z).re = GuardAnnuli.box z := by
    unfold GuardAnnuli.box
    rcases le_total |z.re| |z.im| with h|h
    · rw [max_eq_right h]
      rcases le_total 0 z.im with h|h
      · exact ⟨.north,(abs_of_nonneg h).symm⟩
      · exact ⟨.south,(abs_of_nonpos h).symm⟩
    · rw [max_eq_left h]
      rcases le_total 0 z.re with h|h
      · exact ⟨.east,(abs_of_nonneg h).symm⟩
      · exact ⟨.west,(abs_of_nonpos h).symm⟩
  obtain ⟨a,ha⟩ := e
  have b : |(a.coord z).im| ≤ GuardAnnuli.box z :=
    (le_max_right _ _).trans (Axis.box_coord a z).le
  rcases le_total 0 (a.coord z).im with h|h
  · exact ⟨(a,true),ha,h,(abs_le.mp b).2⟩
  · exact ⟨(a,false),ha,neg_nonneg.mpr h,by change -(a.coord z).im ≤ _; linarith [(abs_le.mp b).1]⟩

end Face

theorem Side.depth (h : Side R t f z) (ht : 0 < t) : f.depth z = box z := by
  obtain ⟨a,b,c,d⟩ := h
  rw [f.box,abs_of_pos (by linarith : 0 < f.along z),abs_of_pos (by linarith : 0 < f.depth z)]
  exact (max_eq_left (by linarith)).symm

theorem Side.unique (h : Side R t f z) (h' : Side R t g z) (ht : 0 < t) : f = g := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  cases a <;> cases c <;> cases b <;> cases d <;>
    simp [Side,Face.depth,Face.along,Axis.coord,sign] at h h' ⊢ <;> linarith

theorem Side.half (h : Side R t f z) (h' : Side R t f w) (ht : 0 < t) :
    0 < z.im ↔ 0 < w.im := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [Side,Face.depth,Face.along,Axis.coord,sign] at h h' <;>
    constructor <;> intro <;> linarith

theorem Away.interior (h : Away R t z) (ht : 0 < t)
    (hx : |f.depth z - R| ≤ 7*t) (hy : 0 ≤ f.along z) (hy' : f.along z ≤ R + 7*t) :
    12*t < f.along z ∧ f.along z < R - 12*t := by
  have bot := (h f false).trans (f.corner_dist false R z)
  have top := (h f true).trans (f.corner_dist true R z)
  simp only [Bool.false_eq_true,↓reduceIte,sub_zero,abs_of_nonneg hy] at bot top
  rcases le_total (f.along z) R with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at top
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at top
    constructor <;> linarith

namespace Panel

variable (P : Panel T out R t f)

theorem wall : P.D.wall ((f.moved out R T).pos v) ↔
    12*t < f.along (T.pos v) ∧ f.along (T.pos v) < R - 12*t := by
  rw [Strip.wall,P.lower,P.upper,f.position]
  exact f.wall_iff out R (12*t) _

theorem zone (_ht : Size T R t) (hv : P.D.zone (collar R t) v) :
    Side R t f (T.pos v) := by
  have h := (P.wall).mp hv.2.2
  refine ⟨?_,?_,h⟩ <;> obtain ⟨a,b,_⟩ := hv <;>
    rw [f.position,f.view_eq] at a b <;>
    simp only [collar] at a b <;>
    cases out <;> simp only [sign,↓reduceIte,Bool.false_eq_true] at a b <;>
    linarith [P.inner.1]

theorem not_start (ht : Size T R t) (hu : sign out (box (T.pos u)-R) ≤ -10*t) :
    ¬P.D.zone (collar R t) u := by
  intro h
  have hz := P.zone ht h
  rw [← hz.depth ht.tp] at hu
  cases out <;> simp [sign] at hu <;> linarith [hz.1,hz.2.1,ht.tp]

theorem safe (ht : Size T R t) (hu : sign out (box (T.pos u)-R) ≤ -T.dMax)
    (ha : Away R t (T.pos u)) : P.D.safe (collar R t) u := by
  intro v e hv
  have hz := P.zone ht hv
  have hd : ‖T.pos u-T.pos v‖ ≤ T.dMax := T.edge_dist_le_dMax e
  have dx := abs_le.mp ((f.bounds _ _).1.trans hd)
  have dy := abs_le.mp ((f.bounds _ _).2.trans hd)
  obtain ⟨a,b,c,d⟩ := hz
  have hy := ha.interior (f := f) ht.tp (abs_le.mpr (by constructor <;> linarith [ht.mesh,ht.tp]))
    (by linarith [ht.mesh,ht.tp]) (by linarith [ht.mesh,ht.tp])
  refine ⟨?_,P.wall.mpr hy⟩
  have hx : box (T.pos u) = f.depth (T.pos u) := by
    rw [f.box,abs_of_pos (by linarith [ht.tp] : 0 < f.along (T.pos u)),
      abs_of_pos (by linarith [ht.mesh,ht.tp] : 0 < f.depth (T.pos u))]
    exact max_eq_left (by linarith [ht.mesh,ht.tp])
  rw [f.position,f.view_eq,collar]
  rw [hx] at hu
  exact add_le_add_right (hu.trans (by linarith [ht.tp,T.dMax_pos])) _

theorem reached (ht : Size T R t) (h : Away R t (T.pos v)) (hx : f.depth (T.pos v) = box (T.pos v))
    (hy : 0 ≤ f.along (T.pos v)) (hy' : f.along (T.pos v) ≤ box (T.pos v))
    (hn : -3*T.dMax ≤ sign out (box (T.pos v)-R)) (hu : sign out (box (T.pos v)-R) ≤ -T.dMax) :
    P.D.reached (collar R t) v := by
  have hx' : |f.depth (T.pos v) - R| ≤ 7*t := by
    rw [hx,abs_le]
    cases out <;> simp [sign] at hn hu <;> constructor <;> linarith [ht.mesh,ht.tp]
  refine ⟨?_,?_,P.wall.mpr (h.interior ht.tp hx' hy (by linarith [(abs_le.mp hx').2]))⟩
  · rw [Strip.b,outer,P.scale,f.mesh,f.position,f.view_eq,hx]
    linarith [P.D.shift.1,T.dMax_pos]
  · rw [f.position,f.view_eq,hx,collar]
    linarith [ht.tp,T.dMax_pos]

end Panel
end PercolationRSW.ArmSweep.Flat
