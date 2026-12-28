-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteOpen
public import PercolationRSW.PairOrderCenters
public import PercolationRSW.RouteTubeBar

@[expose] public section

/-!
# The two continuous stages of the route

At unit square scale the first segment starts one η beyond the face
and ends eight η beyond it. This straddles every applicable transverse
bar. The second segment ends strictly across the intended circle.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli RadialArm.ArcTubes Grid PairOrder

variable {T : PeriodicTriangulation} {out half : Bool} {m n : ℕ} {R h s L ε η r b : ℝ}
  {i : Fin m} {x : ℂ} {u : Grid.Index m η} {θ : Fin m → ℝ}

def first (out : Bool) (η : ℝ) (x : ℂ) (v : unitInterval) :=
  ((1 + sign out (blend v.val η (8*η)) : ℝ) : ℂ) * x

def next (out : Bool) (η ε : ℝ) (x : ℂ) (b : ℝ) (v : unitInterval) :=
  atRadius out x b (blend v.val (start out x η) (finish out ε))

theorem first_mem (he : 0 < η) (v : unitInterval) :
    first out η x v ∈ trace out x b η ε := by
  refine Or.inl ⟨blend v.val η (8*η),⟨?_,?_⟩,rfl⟩
  · exact (blend_const _ _).symm.le.trans (blend_mono v.property le_rfl (by linarith))
  · exact (blend_mono v.property (by linarith : η ≤ 8*η) le_rfl).trans_eq (blend_const _ _)

theorem next_mem (hs : Small η ε) (hx : box x = 1) (v : unitInterval) :
    next out η ε x b v ∈ trace out x b η ε := by
  have h₀ := start_bounds (out := out) hs hx
  refine Or.inr ⟨blend v.val (start out x η) (finish out ε),?_,rfl⟩
  cases out
  · have hl : finish false ε ≤ start false x η := by
      simp only [finish,Bool.false_eq_true,↓reduceIte]; linarith [hs.eps]
    exact ⟨(blend_const _ _).symm.le.trans (blend_mono v.property hl le_rfl),
      (blend_mono v.property le_rfl hl).trans_eq (blend_const _ _)⟩
  · have hl : start true x η ≤ finish true ε := by
      simp only [finish,↓reduceIte]; linarith [hs.eps]
    exact ⟨(blend_const _ _).symm.le.trans (blend_mono v.property le_rfl hl),
      (blend_mono v.property hl le_rfl).trans_eq (blend_const _ _)⟩

theorem first_re (hx : (faces u i).depth x = 1) (out : Bool) (v : unitInterval) :
    ((faces u i).view out 1 (first out η x v)).re = 8 + blend v.val η (8*η) := by
  let f := faces u i
  have mul (r : ℝ) : f.depth ((r : ℂ)*x) = r*f.depth x := by
    unfold Face.depth
    cases f.1 <;> simp [Axis.coord,Complex.mul_re,Complex.mul_im]
  rw [Face.view_eq]
  change 8*1 + sign out (f.depth (first out η x v)-1) = _
  rw [first,mul,hx]
  cases out <;> simp [sign]

theorem first_im (hx : box (gridPoint out 1 u i) = 1) (he : 0 < η)
    (hw : 12*η < rad η 8 (3/4)) (v : unitInterval) :
    |((faces u i).view out 1 (first out η (gridPoint out 1 u i) v)).im -
      (rounded 1 u i).im| < rad η 8 (3/4) := by
  let z := gridPoint out 1 u i
  let q := blend v.val η (8*η)
  have hq : 0 ≤ q := by
    unfold q blend
    exact add_nonneg (mul_nonneg (by linarith [v.property.2]) he.le)
      (mul_nonneg v.property.1 (by positivity))
  have hu : q ≤ 8*η :=
    (blend_mono v.property (by linarith : η ≤ 8*η) le_rfl).trans_eq (blend_const _ _)
  have heq : first out η z v - z = (sign out q : ℂ)*z := by
    unfold first q
    push_cast
    ring
  have hh := (Complex.abs_im_le_norm _).trans_eq
    (Annular.norm_frame_sub_frame (faces u i |>.direction out |>.angle)
      ((faces u i).origin out 1) z (first out η z v))
  change |((faces u i).view out 1 (first out η z v) -
      (faces u i).view out 1 z).im| ≤ _ at hh
  rw [Complex.sub_im,gridPoint_view,heq,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  have eq : |sign out q| = q := by cases out <;> simp [sign,hq]
  rw [eq] at hh
  have hn : ‖z‖ ≤ 3/2 := (square_norm hx).2
  have hd := mul_le_mul hu hn (norm_nonneg z) (show 0 ≤ 8*η by positivity)
  exact hh.trans_lt (by linarith)

theorem normalized (ok : Both.Valid T R h η s L n) :
    3*rad η 8 (3/4) ≤ 1/4 ∧ 12*η < rad η 8 (3/4) := by
  have hp := ok.size.rp
  have he := ok.sc.pos
  have hu := ok.sc.rad_mono (show (1/16 : ℝ) ≤ 3/4 by norm_num)
  have hv := ok.small
  have hs := ok.size.small
  rw [rad_scale,rad_scale] at hu
  rw [rad_scale] at hv
  have hq := ScreenGates.rad_gap ok.sc (by norm_num : (3/4 : ℝ) + 1/32 ≤ 1)
  rw [rad_scale,rad_scale,show rad η 8 1 = η*8 by rw [rad,Real.rpow_one]] at hq
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_pos hp he]

theorem data (g : Layout half (gridPoint out 1 u) θ) (hs : Small η ε)
    (ok : Both.Valid T R h η s L n) (hu : Admissible out R (thickness h R) u) (i : Fin m) :
    Nonempty (RouteTube.Data out u i
      (tube half out (gridPoint out 1 u) θ η ε i) (endZone out (θ i) ε)) := by
  let X := gridPoint out 1 u
  obtain ⟨hd,hw⟩ := normalized ok
  have hin := fun {z} (hz : z ∈ trace out (X i) (θ i) η ε) =>
    g.inside hs hd (fun _ _ hij => gridPoint_dist ok hu hij) hz
  refine ⟨⟨first out η (X i),next out η ε (X i) (θ i),?_,?_,?_,open_tube _ _ _ _ _ _ i,
    fun v => hin (first_mem hs.eta v), fun v => hin (next_mem hs (g.unit i) v),
    ?_,?_,first_im (g.unit i) hs.eta hw,open_end _ _ _,?_⟩⟩
  · unfold first
    cases out <;> simp only [sign,Bool.false_eq_true,↓reduceIte,blend] <;> fun_prop
  · unfold next
    cases out <;> simp only [atRadius,ray,heading,blend,amount,Bool.false_eq_true,↓reduceIte] <;>
      fun_prop
  · simpa [first,next,blend,X] using (starts_on (out := out) (b := θ i) hs (g.unit i)).symm
  · rw [first_re (gridPoint_depth out 1 u i)]
    simp [blend]
    linarith [hs.eta]
  · rw [first_re (gridPoint_depth out 1 u i)]
    simp [blend]
    linarith [hs.eta]
  · have hf : amount out (finish out ε) = 1 := by
      apply min_eq_right
      refine le_trans ?_ (le_max_left _ _)
      cases out <;> simp [finish] <;> linarith [hs.eps]
    simpa [next,blend,atRadius,heading,hf] using end_mem hs out (θ i)

end PercolationRSW.ArmSweep.Flat.Road
