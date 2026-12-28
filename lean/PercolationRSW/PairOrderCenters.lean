-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderGrid

@[expose] public section

/-!
# Normalized centers for routes from paired grids

The frame and spacing statements use only admissibility, in either
domain. The half-plane sign is supplied by the path on that half-side.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open GuardAnnuli Grid
open Grid.Both (Valid)

variable {T : PeriodicTriangulation} {m n : ℕ} {h η s L R : ℝ} {out : Bool}
  {u : Grid.Index m η} {i k : Fin m} {paths : Fin m → List T.V} {z : Fin m → ℂ}

theorem gridPoint_view (out : Bool) (R : ℝ) (u : Grid.Index m η) (i : Fin m) :
    (faces u i).view out R (gridPoint out R u i) = rounded R u i :=
  view_foot _ _ _ _

theorem gridPoint_depth (out : Bool) (R : ℝ) (u : Grid.Index m η) (i : Fin m) :
    (faces u i).depth (gridPoint out R u i) = R := by
  have e := congrArg Complex.re (gridPoint_view out R u i)
  rw [Face.view_eq] at e
  cases out <;> simp [rounded,sign] at e <;> linarith

theorem rad_scale (η R d : ℝ) : rad η (8*R) d = R * rad η 8 d := by
  unfold rad
  ring

/-- Admissibility is homogeneous, including the direction-dependent
offset in each local frame. -/
theorem admissible_one (hp : 0 < R) (hu : Admissible out R (thickness h R) u) :
    Admissible out 1 (8*h) u := by
  have eq (i : Fin m) : (rounded R u i).im = R * (rounded 1 u i).im := by
    simp only [rounded]
    ring
  constructor
  · intro i k hik he
    have hd := hu.spaced i k hik he
    rw [eq,eq,← mul_sub,abs_mul,abs_of_pos hp,rad_scale] at hd
    rw [mul_one]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  · intro i
    have hl : (faces u i).lo out R = R * (faces u i).lo out 1 := by
      unfold Face.lo
      split <;> ring
    have hh : (faces u i).hi out R = R * (faces u i).hi out 1 := by
      unfold Face.hi
      split <;> ring
    have hd := hu.margin i
    rw [hl,hh,eq,rad_scale,thickness] at hd
    rw [mul_one]
    constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith

theorem normalized_thickness (hr : Valid T R h η s L n) :
    0 < 8*h ∧ 1000*(8*h) ≤ 1 ∧ 10*rad η 8 (1/16) ≤ 8*h := by
  have ht := hr.size.tp
  have hs := hr.size.small
  have hd := hr.small
  rw [rad_scale] at hd
  unfold thickness at ht hs hd
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hr.size.rp.le
    linarith
  · apply le_of_mul_le_mul_left _ hr.size.rp
    linarith
  · apply le_of_mul_le_mul_left _ hr.size.rp
    linarith

theorem gridPoint_side (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (i : Fin m) :
    Side 1 (8*h) (faces u i) (gridPoint out 1 u i) := by
  have he := gridPoint_depth out 1 u i
  have ht := (normalized_thickness hr).1
  refine ⟨by linarith,by linarith,((faces u i).wall_iff out 1 (12*(8*h)) _).mp ?_⟩
  rw [gridPoint_view]
  obtain ⟨hl,hh⟩ := (admissible_one hr.size.rp hu).margin i
  have hd : 0 < rad η (8*1) (1/8) := by
    unfold rad
    have := hr.sc.pos
    positivity
  constructor <;> linarith

theorem gridPoint_box (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (i : Fin m) :
    box (gridPoint out 1 u i) = 1 :=
  ((gridPoint_side hr hu i).depth (normalized_thickness hr).1).symm.trans
    (gridPoint_depth out 1 u i)

theorem gridPoint_axes (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (i : Fin m) :
    12*(8*h) < |(gridPoint out 1 u i).re| ∧ 12*(8*h) < |(gridPoint out 1 u i).im| := by
  have ht := normalized_thickness hr
  have hd := gridPoint_depth out 1 u i
  have ha := (gridPoint_side hr hu i).2.2.1
  generalize gridPoint out 1 u i = x at *
  generalize faces u i = f at hd ha
  rcases f with ⟨e,b⟩
  cases e <;> cases b <;> simp [Face.depth,Face.along,Axis.coord,sign] at hd ha <;>
    constructor <;> linarith [le_abs_self x.re,le_abs_self x.im,neg_le_abs x.re,neg_le_abs x.im]

theorem gridPoint_angle (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (i : Fin m) :
    0 < posAngle (gridPoint out 1 u i) ∧ posAngle (gridPoint out 1 u i) < 2*Real.pi := by
  let x := gridPoint out 1 u i
  have hi : x.im ≠ 0 := abs_pos.mp (lt_trans (by linarith [(normalized_thickness hr).1])
    (gridPoint_axes hr hu i).2)
  have hn : x.arg ≠ 0 := fun e => hi (Complex.arg_eq_zero_iff.mp e).2
  change 0 < posAngle x ∧ posAngle x < _
  unfold posAngle
  split
  · rename_i h₀
    exact ⟨h₀.lt_of_ne hn.symm,by linarith [x.arg_le_pi,Real.pi_pos]⟩
  · constructor <;> linarith [x.neg_pi_lt_arg,Real.pi_pos]

theorem gridPoint_half_angle (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (i : Fin m)
    (hi : 0 < (gridPoint out 1 u i).im) :
    0 < posAngle (gridPoint out 1 u i) ∧ posAngle (gridPoint out 1 u i) < Real.pi := by
  refine ⟨(gridPoint_angle hr hu i).1,?_⟩
  rw [posAngle,ite_eq_left (Complex.arg_nonneg_iff.mpr hi.le)]
  exact (Complex.arg_le_pi _).lt_of_ne (fun e => hi.ne' (Complex.arg_eq_pi_iff.mp e).2)

theorem gridPoint_upper (hr : Valid T R h η s L n)
    (hg : OnGrid T out R (thickness h R) η paths z u)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) (i : Fin m) :
    0 < (gridPoint out 1 u i).im := by
  have he := (free_family hr.sc hr.size hg.toFree hh).upper i _ (grid_mem hg i)
  rw [gridPoint_eq,Complex.im_ofReal_mul] at he
  exact pos_of_mul_pos_right he hr.size.rp.le

theorem gridPoint_half (hr : Valid T R h η s L n)
    (hg : OnGrid T out R (thickness h R) η paths z u)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) (i : Fin m) :
    0 < posAngle (gridPoint out 1 u i) ∧ posAngle (gridPoint out 1 u i) < Real.pi :=
  gridPoint_half_angle hr (hg.admissible hr.sc) i (gridPoint_upper hr hg hh i)

/-- On different half-sides, a very close pair would give two half-side
certificates for a single point after halving the panel thickness. -/
theorem gridPoint_other_face (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (hne : faces u i ≠ faces u k) :
    3*(8*h) < ‖gridPoint out 1 u i - gridPoint out 1 u k‖ := by
  have ht := (normalized_thickness hr).1
  have near (i k : Fin m) (hd : ‖gridPoint out 1 u i - gridPoint out 1 u k‖ ≤ 3*(8*h)) :
      Side 1 (8*h/2) (faces u i) (gridPoint out 1 u k) := by
    obtain ⟨dx,dy⟩ := (faces u i).bounds (gridPoint out 1 u i) (gridPoint out 1 u k)
    rw [abs_le,gridPoint_depth] at dx
    rw [abs_le] at dy
    have hs := (gridPoint_side hr hu i).2.2
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  by_contra! hd
  exact hne ((near i k hd).unique (near k k (by rw [sub_self,norm_zero]; linarith)) (by linarith))

theorem gridPoint_dist (hr : Valid T R h η s L n)
    (hu : Admissible out R (thickness h R) u) (hik : i ≠ k) :
    30*rad η 8 (3/4) < ‖gridPoint out 1 u i - gridPoint out 1 u k‖ := by
  by_cases he : faces u i = faces u k
  · have hd := (admissible_one hr.size.rp hu).spaced i k hik he
    rw [mul_one,← gridPoint_view out 1 u i,← gridPoint_view out 1 u k,he] at hd
    have hh := Grid.gap hr.sc
    rw [rad_scale,rad_scale] at hh
    have hg : 30*rad η 8 (3/4) ≤ rad η 8 (1/2) / 2 := by
      apply le_of_mul_le_mul_left _ hr.size.rp
      have hp := hr.sc.rad_pos (3/4)
      rw [rad_scale] at hp
      linarith
    rw [← Complex.sub_im] at hd
    refine (hg.trans_lt hd).trans_le ((Complex.abs_im_le_norm _).trans ?_)
    rw [Face.view,Face.view,Annular.norm_frame_sub_frame]
  · apply lt_of_le_of_lt _ (gridPoint_other_face hr hu he)
    have hm := hr.sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 3/4)
    have hs := hr.small
    rw [rad_scale,rad_scale] at hm
    rw [rad_scale,thickness] at hs
    apply le_of_mul_le_mul_left _ hr.size.rp
    linarith

end PercolationRSW.ArmSweep.Flat.PairOrder
