-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderTrace

@[expose] public section

/-!
# Separated windows of free ends

Each window is a closed interval on one physical half-side of a square.
It contains the exact mark, every rim contact and the rounded mark.
On the upper rim the diamond coordinate is injective, so two disjoint
windows have a strict order independent of the chosen representatives.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open Set GuardAnnuli
open Square.SlabSplit (width band coord point point_coord coord_fst coord_bottom)

variable {T : PeriodicTriangulation} {m n : ℕ} {i j : Fin m}
  {s L R t η : ℝ} {out : Bool} {l : List T.V} {f : Face} {x y z : ℂ}

/-- The order agrees with the half-plane convention for the angular coordinate. -/
theorem angle_lt (hx : 0 < x.im) (hy : 0 < y.im) (h : rank x < rank y) :
    posAngle x < posAngle y := by
  have hw (z : ℂ) (hz : 0 < z.im) : 0 < width z := add_pos_of_nonneg_of_pos (abs_nonneg _) hz
  rw [rank,rank,neg_lt_neg_iff,div_lt_div_iff₀ (hw y hy) (hw x hx)] at h
  unfold width at h
  have det : x.im * y.re < x.re * y.im := by
    rcases le_total 0 x.re with a|a <;> rcases le_total 0 y.re with b|b
    · rw [abs_of_nonneg a,abs_of_nonneg b] at h
      linarith
    · rcases a.eq_or_lt with e|e
      · rw [← e,zero_mul] at h ⊢
        exact mul_neg_of_pos_of_neg hx (neg_of_mul_neg_left h (add_nonneg (abs_nonneg _) hx.le))
      exact (mul_nonpos_of_nonneg_of_nonpos hx.le b).trans_lt (mul_pos e hy)
    · exact ((mul_nonpos_of_nonpos_of_nonneg a (hw y hy).le).not_gt
        ((mul_nonneg b (hw x hx).le).trans_lt h)).elim
    · rw [abs_of_nonpos a,abs_of_nonpos b] at h
      linarith
  have h₁ := Complex.arg_nonneg_iff.mpr hx.le
  have h₂ := Complex.arg_nonneg_iff.mpr hy.le
  rw [posAngle,posAngle,ite_eq_left h₁,ite_eq_left h₂]
  by_contra! hn
  have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hn)
    (show -Real.pi ≤ y.arg - x.arg by linarith [x.arg_le_pi])
  have he := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg x) (norm_nonneg y)) hs
  rw [Real.sin_sub] at he
  rw [← Complex.norm_mul_sin_arg x,← Complex.norm_mul_cos_arg x,
      ← Complex.norm_mul_sin_arg y,← Complex.norm_mul_cos_arg y] at det
  linarith only [det,he]

/-- One window per path. Additional contacts are allowed anywhere in its own window. -/
structure Family (R : ℝ) (A W : Fin m → Set ℂ) : Prop where
  pos : 0 < R
  connected : ∀ i, IsPreconnected (W i)
  upper : ∀ i, ∀ x ∈ W i, 0 < x.im
  radius : ∀ i, ∀ x ∈ W i, box x = R
  separate : ∀ i j, i ≠ j → Disjoint (W i) (W j)
  covers : ∀ i, rim R (A i) ⊆ W i
  meets : ∀ i, (rim R (A i)).Nonempty

namespace Family

variable {A W : Fin m → Set ℂ} (H : Family R A W)

include H

theorem ne (hij : i ≠ j) (hx : x ∈ W i) (hy : y ∈ W j) : rank x ≠ rank y := by
  intro he
  have hR : R < R+1 := lt_add_one _
  have hx' : x ∈ band R (R+1) :=
    ⟨(H.upper i x hx).le,(H.radius i x hx).ge,(H.radius i x hx).le.trans hR.le⟩
  have hy' : y ∈ band R (R+1) :=
    ⟨(H.upper j y hy).le,(H.radius j y hy).ge,(H.radius j y hy).le.trans hR.le⟩
  have e : coord R (R+1) x = coord R (R+1) y := by
    apply Prod.ext
    · apply Subtype.ext
      rw [coord_fst H.pos hx',coord_fst H.pos hy']
      unfold rank at he
      linarith
    · rw [(coord_bottom hR hx').mpr (H.radius i x hx),(coord_bottom hR hy').mpr (H.radius j y hy)]
  have ex : x = y := by
    rw [← point_coord H.pos hR hx',e,point_coord H.pos hR hy']
  exact Set.disjoint_left.mp (H.separate i j hij) hx (ex.symm ▸ hy)

theorem order (hij : i ≠ j) (hx : x ∈ W i) (hy : y ∈ W j) (h : rank x < rank y) :
    ∀ a ∈ W i, ∀ b ∈ W j, rank a < rank b := by
  have hc (k : Fin m) : ContinuousOn rank (W k) := by
    exact (Complex.continuous_re.continuousOn.div
      (show Continuous width by unfold width; fun_prop).continuousOn
      (fun z hz => (add_pos_of_nonneg_of_pos (abs_nonneg _) (H.upper k z hz)).ne')).neg
  intro a ha b hb
  by_contra! hn
  obtain ⟨p,hp,he⟩ := ((H.connected i).prod (H.connected j)).intermediate_value₂
    (show (x,y) ∈ W i ×ˢ W j from ⟨hx,hy⟩) (show (a,b) ∈ W i ×ˢ W j from ⟨ha,hb⟩)
    ((hc i).comp continuousOn_fst (fun _ hm => hm.1))
    ((hc j).comp continuousOn_snd (fun _ hm => hm.2)) h.le hn
  exact H.ne hij hp.1 hp.2 he

theorem before (hij : i ≠ j) (hx : x ∈ W i) (hy : y ∈ W j) (h : rank x < rank y) :
    Before R (A i) (A j) :=
  fun a ha b hb => H.order hij hx hy h a (H.covers i ha) b (H.covers j hb)

end Family

/-- A physical interval on the exit line. The local coordinate already
accounts for the reversal of the frame on the inner square. -/
def window (out : Bool) (R η : ℝ) (f : Face) (z : ℂ) : Set ℂ :=
  foot out R f '' Icc (z.im - 8*rad η (8*R) (3/4)) (z.im + 8*rad η (8*R) (3/4))

theorem foot_mem {a : ℝ} (ha : |a-z.im| ≤ 8*rad η (8*R) (3/4)) :
    foot out R f a ∈ window out R η f z := by
  rw [abs_le] at ha
  exact ⟨a,⟨by linarith,by linarith⟩,rfl⟩

theorem window_connected (out : Bool) (R η : ℝ) (f : Face) (z : ℂ) :
    IsPreconnected (window out R η f z) := by
  have hc : Continuous (foot out R f) := by
    have e : foot out R f = fun a : ℝ =>
        Annular.unframe (f.direction out).angle (f.origin out R)
          ((↑(8*R : ℝ) : ℂ) + (a : ℂ)*Complex.I) := by
      funext a
      rw [foot,← Complex.re_add_im (⟨8*R,a⟩ : ℂ)]
    rw [e]
    unfold Annular.unframe
    fun_prop
  exact isPreconnected_Icc.image _ hc.continuousOn

theorem window_geometry (sc : Scales s L η (8*R) n) (sz : Size T R t)
    (h : FreeEnd T out R t η f z l) (hx : x ∈ window out R η f z) :
    Side R t f x ∧ box x = R ∧ |(f.view out R x).im - z.im| ≤ 8*rad η (8*R) (3/4) := by
  obtain ⟨a,ha,rfl⟩ := hx
  have hd : f.depth (foot out R f a) = R := by
    have e := congrArg Complex.re (view_foot f out R a)
    rw [Face.view_eq] at e
    cases out <;> simp [sign] at e <;> linarith
  have hs : Side R t f (foot out R f a) := by
    refine ⟨by linarith [sz.tp],by linarith [sz.tp],(f.wall_iff out R (12*t) _).mp ?_⟩
    rw [view_foot]
    obtain ⟨hu,hv⟩ := h.margin
    have hg := Grid.gap sc
    have hm := sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1/2)
    change _ < a ∧ a < _
    constructor <;> linarith [ha.1,ha.2,sc.rad_pos (3/4)]
  refine ⟨hs,(hs.depth sz.tp).symm.trans hd,?_⟩
  rw [view_foot,abs_le]
  change _ ≤ a-z.im ∧ a-z.im ≤ _
  constructor <;> linarith [ha.1,ha.2]

variable {paths : Fin m → List T.V} {faces : Fin m → Face} {marks : Fin m → ℂ}

/-- The cap gives confinement of *all* rim contacts. Spacing is used
only for two marks on the same half-side. -/
theorem free_family (sc : Scales s L η (8*R) n) (sz : Size T R t)
    (h : Grid.Free T out R t η paths faces marks)
    (hh : ∀ i, ∀ v ∈ paths i, 0 < (T.pos v).im) :
    Family R (fun i => drawing T (paths i)) (fun i => window out R η (faces i) (marks i)) := by
  have hp := sc.rad_pos (3/4)
  have hm (i) : foot out R (faces i) (marks i).im ∈ window out R η (faces i) (marks i) :=
    foot_mem (by rw [sub_self,abs_zero]; positivity)
  refine ⟨sz.rp,fun i => window_connected _ _ _ _ _,?_,?_,?_,?_,?_⟩
  · intro i x hx
    have h₁ := (window_geometry sc sz (h.window i) hx).1
    have h₂ := (window_geometry sc sz (h.window i) (hm i)).1
    exact (h₁.half h₂ sz.tp).mpr (drawing_upper (hh i) _ (hit (h.window i) (h.walk i)))
  · exact fun i x hx => (window_geometry sc sz (h.window i) hx).2.1
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx',_,hi⟩ := window_geometry sc sz (h.window i) hx
    obtain ⟨hy',_,hj⟩ := window_geometry sc sz (h.window j) hy
    have e := hx'.unique hy' sz.tp
    rw [e,abs_le] at hi
    rw [abs_le] at hj
    refine (h.spaced i j hij e).not_ge ?_
    rw [abs_le]
    constructor <;> linarith [Grid.gap sc]
  · rintro i x ⟨hx,_,he⟩
    obtain ⟨hr,hd⟩ := contact (h.window i) sz hx he
    exact (foot_view hr) ▸ (foot_mem (out := out) (R := R) (η := η)
      (f := faces i) (z := marks i) (a := ((faces i).view out R x).im) (by linarith))
  · intro i
    have hhit := hit (h.window i) (h.walk i)
    exact ⟨_,hhit,(drawing_upper (hh i) _ hhit).le,(window_geometry sc sz (h.window i) (hm i)).2.1⟩

end PercolationRSW.ArmSweep.Flat.PairOrder
