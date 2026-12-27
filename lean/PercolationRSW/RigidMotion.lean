-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BoundedAspectRatio
public import PercolationRSW.HalfBarrier
public import PercolationRSW.ArmLanding

@[expose] public section

/-!
# Rigid changes of coordinates for a periodic triangulation

Use the coordinates of `Annular.frame θ x` on the original vertex set.
In particular all the site events below live on the same sample space.
-/

namespace PercolationRSW

noncomputable section

namespace Annular

/-- Return a point in the local coordinates of `frame θ x` to the original plane. -/
def unframe (θ : ℝ) (x z : ℂ) : ℂ := x + Complex.exp (θ * Complex.I) * z

variable (θ : ℝ) (x y z : ℂ)

@[simp] theorem frame_self : frame θ x x = 0 := by simp [frame]

@[simp] theorem unframe_zero : unframe θ x 0 = x := by simp [unframe]

@[simp] theorem frame_unframe : frame θ x (unframe θ x z) = z := by
  rw [frame, unframe, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

@[simp] theorem unframe_frame : unframe θ x (frame θ x z) = z := by
  rw [unframe, frame, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul, add_sub_cancel]

theorem norm_frame : ‖frame θ x z‖ = ‖z - x‖ := by
  rw [frame, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem frame_sub_frame :
    frame θ x z - frame θ x y = frame θ y z := by
  simp only [frame, ← mul_sub, sub_sub_sub_cancel_right]

theorem norm_frame_sub_frame :
    ‖frame θ x z - frame θ x y‖ = ‖z - y‖ := by
  rw [frame_sub_frame, norm_frame]

theorem norm_frame_sub :
    ‖frame θ x z - y‖ = ‖z - unframe θ x y‖ := by
  rw [← norm_frame_sub_frame θ x (unframe θ x y) z, frame_unframe]

theorem frame_frame (φ : ℝ) :
    frame φ y (frame θ x z) = frame (θ + φ) (unframe θ x y) z := by
  have h : frame θ x z - y = frame θ (unframe θ x y) z := by
    rw [← frame_sub_frame θ x (unframe θ x y) z, frame_unframe]
  rw [frame, h, frame, frame, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  congr 2
  ring

theorem frame_closedSeg :
    closedSeg (frame θ x y) (frame θ x z) = frame θ x '' closedSeg y z := by
  have e (s : ℝ) : ((1-s : ℝ) : ℂ) * frame θ x y + s * frame θ x z =
      frame θ x (((1-s : ℝ) : ℂ) * y + s * z) := by
    unfold frame
    push_cast
    ring
  ext w
  constructor
  · rintro ⟨s,hs,hs',rfl⟩
    exact ⟨_,⟨s,hs,hs',rfl⟩,(e s).symm⟩
  · rintro ⟨_,⟨s,hs,hs',rfl⟩,rfl⟩
    exact ⟨s,hs,hs',(e s).symm⟩

variable (φ a b : ℝ)

private theorem comp_coord :
    Complex.exp (-(φ * Complex.I)) * (frame θ x z - y) =
      Complex.exp (-((θ + φ : ℝ) * Complex.I)) * (z - unframe θ x y) :=
  frame_frame θ x y z φ

theorem frame_preimage_rotatedRect :
    frame θ x ⁻¹' rotatedRect φ y a b = rotatedRect (θ + φ) (unframe θ x y) a b := by
  ext z
  simp only [Set.mem_preimage, rotatedRect, Set.mem_ofPred_eq, comp_coord]

theorem frame_preimage_rectLeftSide :
    frame θ x ⁻¹' rectLeftSide φ y a b = rectLeftSide (θ + φ) (unframe θ x y) a b := by
  ext z
  simp only [Set.mem_preimage, rectLeftSide, Set.mem_ofPred_eq, comp_coord]

theorem frame_preimage_rectRightSide :
    frame θ x ⁻¹' rectRightSide φ y a b = rectRightSide (θ + φ) (unframe θ x y) a b := by
  ext z
  simp only [Set.mem_preimage, rectRightSide, Set.mem_ofPred_eq, comp_coord]

theorem frame_preimage_rectBottomSide :
    frame θ x ⁻¹' rectBottomSide φ y a b = rectBottomSide (θ + φ) (unframe θ x y) a b := by
  ext z
  simp only [Set.mem_preimage, rectBottomSide, Set.mem_ofPred_eq, comp_coord]

theorem frame_preimage_rectTopSide :
    frame θ x ⁻¹' rectTopSide φ y a b = rectTopSide (θ + φ) (unframe θ x y) a b := by
  ext z
  simp only [Set.mem_preimage, rectTopSide, Set.mem_ofPred_eq, comp_coord]

/-- A local half-plane whose boundary passes through the new origin
agrees with a fixed half-plane when the old origin lies on that line. -/
theorem frame_preimage_rotHalfPlane
    (hx : (Complex.exp (-((θ + φ : ℝ) * Complex.I)) * x).im = 0) :
    frame θ x ⁻¹' rotHalfPlane φ = rotHalfPlane (θ + φ) := by
  ext z
  have e := comp_coord θ x 0 z φ
  rw [sub_zero, unframe_zero] at e
  simp only [Set.mem_preimage, rotHalfPlane, Set.mem_ofPred_eq, e, mul_sub, Complex.sub_im,
    hx, sub_zero]

theorem boundary_point (t : ℝ) :
    (Complex.exp (-(θ * Complex.I)) * (Complex.exp (θ * Complex.I) * (t : ℂ))).im = 0 := by
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, Complex.ofReal_im]

end Annular

namespace PeriodicTriangulation

open Annular

private theorem recenter_combo (x u v w : ℂ) {a b c : ℝ} (h : a + b + c = 1) :
    (a : ℂ) * (u - x) + b * (v - x) + c * (w - x) =
      (a : ℂ) * u + b * v + c * w - x := by
  have hc : (a : ℂ) + b + c = 1 := by exact_mod_cast h
  linear_combination -x * hc

private theorem recenter_seg (x u v : ℂ) (s : ℝ) :
    ((1-s : ℝ) : ℂ) * (u - x) + s * (v - x) =
      ((1-s : ℝ) : ℂ) * u + s * v - x := by
  push_cast
  ring

/-- Translate the origin to `x`. The period vectors and both lattice actions stay fixed. -/
def recenter (T : PeriodicTriangulation) (x : ℂ) : PeriodicTriangulation where
  V := T.V
  countableV := T.countableV
  decEqV := T.decEqV
  G := T.G
  pos v := T.pos v - x
  pos_injective := fun _ _ h => T.pos_injective (sub_left_inj.mp h)
  F := T.F
  countableF := T.countableF
  decEqF := T.decEqF
  triVerts := T.triVerts
  tri_adj := T.tri_adj
  tri_pos_area t := by
    simpa only [triSignedArea, sub_sub_sub_cancel_right] using T.tri_pos_area t
  openTri_disjoint t u hne := by
    rw [Set.disjoint_left]
    rintro z ⟨a,b,c,ha,hb,hc,hs,rfl⟩ ⟨d,e,f,hd,he,hf,ht,h⟩
    rw [recenter_combo _ _ _ _ hs, recenter_combo _ _ _ _ ht] at h
    exact Set.disjoint_left.mp (T.openTri_disjoint t u hne)
      ⟨a,b,c,ha,hb,hc,hs,rfl⟩ ⟨d,e,f,hd,he,hf,ht,sub_left_inj.mp h⟩
  closedTri_cover z := by
    obtain ⟨t,a,b,c,ha,hb,hc,hs,h⟩ := T.closedTri_cover (z + x)
    refine ⟨t,a,b,c,ha,hb,hc,hs,?_⟩
    rw [recenter_combo _ _ _ _ hs, ← h, add_sub_cancel_right]
  edges_planar h₁ h₂ hne := by
    rw [Set.disjoint_left]
    rintro z ⟨s,hs,hs',rfl⟩ ⟨t,ht,ht',h⟩
    rw [recenter_seg, recenter_seg] at h
    exact Set.disjoint_left.mp (T.edges_planar h₁ h₂ hne)
      ⟨s,hs,hs',rfl⟩ ⟨t,ht,ht',sub_left_inj.mp h⟩
  edge_two_faces := T.edge_two_faces
  v₁ := T.v₁
  v₂ := T.v₂
  lattice_indep := T.lattice_indep
  shiftV := T.shiftV
  shiftV_zero := T.shiftV_zero
  shiftV_add := T.shiftV_add
  shiftV_pos a v := by rw [T.shiftV_pos]; abel
  shiftV_adj := T.shiftV_adj
  shiftF := T.shiftF
  shiftF_zero := T.shiftF_zero
  shiftF_add := T.shiftF_add
  shiftF_verts := T.shiftF_verts
  fundFaces := T.fundFaces
  fundFaces_nonempty := T.fundFaces_nonempty
  fundFaces_tile := T.fundFaces_tile

/-- Use `x` as origin and the ray at angle `θ` as positive real axis. -/
def reframe (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) : PeriodicTriangulation :=
  (T.recenter x).rotate (-θ)

variable (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ)

theorem reframe_V : (T.reframe θ x).V = T.V := rfl
theorem reframe_G : (T.reframe θ x).G = T.G := rfl

theorem reframe_pos (v : T.V) :
    (T.reframe θ x).pos v = Complex.exp (-(θ * Complex.I)) * (T.pos v - x) := by
  change Complex.exp ((↑(-θ) : ℂ) * Complex.I) * (T.pos v - x) = _
  rw [Complex.ofReal_neg, neg_mul]

theorem reframe_pos_eq_frame (v : T.V) :
    (T.reframe θ x).pos v = frame θ x (T.pos v) := T.reframe_pos θ x v

theorem reframe_embedding :
    (T.reframe θ x).pos = fun v => frame θ x (T.pos v) :=
  funext (T.reframe_pos_eq_frame θ x)

theorem reframe_norm_pos (v : T.V) :
    ‖(T.reframe θ x).pos v‖ = ‖T.pos v - x‖ := by
  rw [reframe_pos_eq_frame, norm_frame]

theorem reframe_norm_sub (v : T.V) (y : ℂ) :
    ‖(T.reframe θ x).pos v - y‖ = ‖T.pos v - unframe θ x y‖ := by
  rw [reframe_pos_eq_frame, norm_frame_sub]

theorem reframe_norm_sub_frame (v : T.V) (y : ℂ) :
    ‖(T.reframe θ x).pos v - frame θ x y‖ = ‖T.pos v - y‖ := by
  rw [reframe_norm_sub, unframe_frame]

theorem reframe_norm_sub_pos (u v : T.V) :
    ‖(T.reframe θ x).pos u - (T.reframe θ x).pos v‖ = ‖T.pos u - T.pos v‖ := by
  rw [reframe_pos_eq_frame, reframe_pos_eq_frame, norm_frame_sub_frame]

@[simp] theorem reframe_dMax : (T.reframe θ x).dMax = T.dMax := by
  rw [reframe, rotate_dMax]
  simp only [dMax, triPos, recenter, triDiam, sub_sub_sub_cancel_right]

@[simp] theorem reframe_aMin : (T.reframe θ x).aMin = T.aMin := by
  rw [reframe, rotate_aMin]
  simp only [aMin, triPos, recenter, triArea, triSignedArea, sub_sub_sub_cancel_right]

@[simp] theorem reframe_dLambda : (T.reframe θ x).dLambda = T.dLambda :=
  (T.recenter x).rotate_dLambda (-θ)

theorem reframe_percMeasure (p : unitInterval) : (T.reframe θ x).percMeasure p = T.percMeasure p :=
  rfl

theorem reframe_critMeasure : (T.reframe θ x).critMeasure = T.critMeasure := rfl

theorem reframe_reimer (p : unitInterval) :
    ReimerInequality (T.reframe θ x) p ↔ ReimerInequality T p := Iff.rfl

theorem reframe_dist (u v : T.V) :
    dist ((T.reframe θ x).pos u) ((T.reframe θ x).pos v) = dist (T.pos u) (T.pos v) := by
  rw [dist_eq_norm, dist_eq_norm, reframe_norm_sub_pos]

/-! ## Finite sets of sites -/

/-- The finite search box used to enumerate vertices can change. Its filtered
result is determined by face incidence and the distance test. -/
private theorem ball_iff (y : ℂ) (r : ℝ) (v : T.V) :
    v ∈ T.ballVertsFinset y r ↔
      (∃ t j, T.triVerts t j = v) ∧ ‖T.pos v - y‖ ≤ r := by
  constructor
  · intro hv
    unfold ballVertsFinset at hv
    obtain ⟨hall,hd⟩ := Finset.mem_filter.mp hv
    obtain ⟨a,_,ht⟩ := Finset.mem_biUnion.mp hall
    obtain ⟨t,_,hj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨⟨_,_,T.shiftF_verts a t j⟩,hd⟩
  · rintro ⟨⟨t,j,hv⟩,hd⟩
    exact T.mem_ballVertsFinset_of_triVert y r hv hd

theorem reframe_ballVertsFinset (y : ℂ) (r : ℝ) :
    (T.reframe θ x).ballVertsFinset y r = T.ballVertsFinset (unframe θ x y) r := by
  ext v
  refine ((T.reframe θ x).ball_iff y r v).trans (Iff.trans ?_
    (T.ball_iff (unframe θ x y) r v).symm)
  rw [reframe_embedding, norm_frame_sub]
  rfl

theorem reframe_annulusVertsFinset (y : ℂ) (r R : ℝ) :
    (T.reframe θ x).annulusVertsFinset y r R =
      T.annulusVertsFinset (unframe θ x y) r R := by
  simp only [annulusVertsFinset, reframe_ballVertsFinset, reframe_embedding, norm_frame_sub]
  rfl

/-! ## Rectangle crossings -/

/-- The very same list witnesses the crossing. Both edge contacts are transported. -/
theorem reframe_hasColorCrossing (c : Bool) (R S₁ S₂ : Set ℂ) (ω : T.V → Bool) :
    HasColorCrossing (T.reframe θ x) c R S₁ S₂ ω ↔
      HasColorCrossing T c (frame θ x ⁻¹' R) (frame θ x ⁻¹' S₁) (frame θ x ⁻¹' S₂) ω := by
  simp only [HasColorCrossing, reframe_embedding, frame_closedSeg, Set.exists_mem_image,
    Set.mem_preimage]
  rfl

variable (φ : ℝ) (y : ℂ) (a b : ℝ)

theorem reframe_horizCross (c : Bool) (ω : T.V → Bool) :
    HasColorCrossing (T.reframe θ x) c (rotatedRect φ y a b)
      (rectLeftSide φ y a b) (rectRightSide φ y a b) ω ↔
    HasColorCrossing T c (rotatedRect (θ + φ) (unframe θ x y) a b)
      (rectLeftSide (θ + φ) (unframe θ x y) a b)
      (rectRightSide (θ + φ) (unframe θ x y) a b) ω := by
  rw [reframe_hasColorCrossing, frame_preimage_rotatedRect,
    frame_preimage_rectLeftSide, frame_preimage_rectRightSide]

theorem reframe_vertCross (c : Bool) (ω : T.V → Bool) :
    HasColorCrossing (T.reframe θ x) c (rotatedRect φ y a b)
      (rectBottomSide φ y a b) (rectTopSide φ y a b) ω ↔
    HasColorCrossing T c (rotatedRect (θ + φ) (unframe θ x y) a b)
      (rectBottomSide (θ + φ) (unframe θ x y) a b)
      (rectTopSide (θ + φ) (unframe θ x y) a b) ω := by
  rw [reframe_hasColorCrossing, frame_preimage_rotatedRect,
    frame_preimage_rectBottomSide, frame_preimage_rectTopSide]

theorem reframe_horizBlackCross :
    horizBlackCross (T.reframe θ x) φ y a b =
      horizBlackCross T (θ + φ) (unframe θ x y) a b :=
  Set.ext fun ω => T.reframe_horizCross θ x φ y a b true ω

theorem reframe_horizWhiteCross :
    horizWhiteCross (T.reframe θ x) φ y a b =
      horizWhiteCross T (θ + φ) (unframe θ x y) a b :=
  Set.ext fun ω => T.reframe_horizCross θ x φ y a b false ω

theorem reframe_vertBlackCross :
    vertBlackCross (T.reframe θ x) φ y a b =
      vertBlackCross T (θ + φ) (unframe θ x y) a b :=
  Set.ext fun ω => T.reframe_vertCross θ x φ y a b true ω

theorem reframe_vertWhiteCross :
    vertWhiteCross (T.reframe θ x) φ y a b =
      vertWhiteCross T (θ + φ) (unframe θ x y) a b :=
  Set.ext fun ω => T.reframe_vertCross θ x φ y a b false ω

/-- All orientations and centers are available in either coordinate system,
with exactly the same scale interval and crossing profile. -/
theorem reframe_rsw_iff (p : unitInterval) (s L : ℝ) (profile : ℝ → ℝ) :
    HasUniformEuclideanRSW (T.reframe θ x) p s L profile ↔
      HasUniformEuclideanRSW T p s L profile := by
  simp only [HasUniformEuclideanRSW, reframe_dMax, reframe_dLambda, reframe_horizBlackCross,
    reframe_horizWhiteCross, reframe_percMeasure]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h ρ r ψ z
    simpa only [add_sub_cancel, unframe_frame] using! h ρ r (ψ - θ) (frame θ x z)
  · intro h ρ r ψ z
    exact h ρ r (θ + ψ) (unframe θ x z)

/-! ## Arms in a domain -/

variable (U : Set ℂ) (c : Bool) {j : ℕ} (word : Fin j → Bool) (r R : ℝ)

theorem reframe_isArmIn (ω : (T.reframe θ x).V → Bool) (l : List (T.reframe θ x).V) :
    IsArmIn (T.reframe θ x) U c y r R ω l ↔
      IsArmIn T (frame θ x ⁻¹' U) c (unframe θ x y) r R ω l := by
  simp only [IsArmIn, reframe_embedding, norm_frame_sub, Set.mem_preimage]
  rfl

theorem reframe_isArmInWithDefects (ω : (T.reframe θ x).V → Bool)
    (D : Finset (T.reframe θ x).V) (l : List (T.reframe θ x).V) :
    IsArmInWithDefects (T.reframe θ x) U c y r R ω D l ↔
      IsArmInWithDefects T (frame θ x ⁻¹' U) c (unframe θ x y) r R ω D l := by
  simp only [IsArmInWithDefects, reframe_embedding, norm_frame_sub, Set.mem_preimage]
  rfl

theorem reframe_unorderedArmEvent :
    unorderedArmEvent (T.reframe θ x) U word y r R =
      unorderedArmEvent T (frame θ x ⁻¹' U) word (unframe θ x y) r R := by
  simp only [unorderedArmEvent, reframe_isArmIn]
  rfl

theorem reframe_isArmIn_univ (ω : T.V → Bool) (l : List T.V) :
    IsArmIn (T.reframe θ x) Set.univ c 0 r R ω l ↔ IsArmIn T Set.univ c x r R ω l := by
  simpa only [Set.preimage_univ, unframe_zero] using!
    T.reframe_isArmIn θ x 0 Set.univ c r R ω l

theorem reframe_unorderedArmEvent_univ :
    unorderedArmEvent (T.reframe θ x) Set.univ word 0 r R =
      unorderedArmEvent T Set.univ word x r R := by
  rw [reframe_unorderedArmEvent, Set.preimage_univ, unframe_zero]

/-- The domain is based at the global origin. The angle ordering, in contrast,
is measured from the center of the annulus, which may be any point. -/
theorem reframe_halfPlaneArmEvent_of_boundary
    (hx : (Complex.exp (-((θ + φ : ℝ) * Complex.I)) * x).im = 0) :
    halfPlaneArmEvent (T.reframe θ x) φ word y r R =
      halfPlaneArmEvent T (θ + φ) word (unframe θ x y) r R := by
  simp only [halfPlaneArmEvent, reframe_isArmIn,
    frame_preimage_rotHalfPlane θ x φ hx, reframe_embedding, comp_coord]
  rfl

theorem reframe_halfPlaneArmEvent (hx : (Complex.exp (-(θ * Complex.I)) * x).im = 0) :
    halfPlaneArmEvent (T.reframe θ x) 0 word 0 r R =
      halfPlaneArmEvent T θ word x r R := by
  simpa only [add_zero, unframe_zero] using!
    T.reframe_halfPlaneArmEvent_of_boundary θ x 0 0 word r R (by rwa [add_zero])

/-- The centers quantified over in `alphaHalfPlane` and the half-plane passes. -/
theorem reframe_halfPlaneArmEvent_at (t : ℝ) :
    halfPlaneArmEvent (T.reframe θ (Complex.exp (θ * Complex.I) * (t : ℂ))) 0 word 0 r R =
      halfPlaneArmEvent T θ word (Complex.exp (θ * Complex.I) * (t : ℂ)) r R :=
  T.reframe_halfPlaneArmEvent θ _ word r R (boundary_point θ t)

theorem reframe_isArmIn_halfPlane (ω : T.V → Bool) (l : List T.V)
    (hx : (Complex.exp (-(θ * Complex.I)) * x).im = 0) :
    IsArmIn (T.reframe θ x) (rotHalfPlane 0) c 0 r R ω l ↔
      IsArmIn T (rotHalfPlane θ) c x r R ω l := by
  have h := frame_preimage_rotHalfPlane θ x 0 (by rwa [add_zero])
  simpa only [h, add_zero, unframe_zero] using!
    T.reframe_isArmIn θ x 0 (rotHalfPlane 0) c r R ω l

theorem reframe_unorderedArmEvent_halfPlane (hx : (Complex.exp (-(θ * Complex.I)) * x).im = 0) :
    unorderedArmEvent (T.reframe θ x) (rotHalfPlane 0) word 0 r R =
      unorderedArmEvent T (rotHalfPlane θ) word x r R := by
  rw [reframe_unorderedArmEvent, frame_preimage_rotHalfPlane θ x 0 (by rwa [add_zero]),
    add_zero, unframe_zero]

theorem reframe_halfPlaneArmEventWithDefects (d : ℕ)
    (hx : (Complex.exp (-((θ + φ : ℝ) * Complex.I)) * x).im = 0) :
    halfPlaneArmEventWithDefects (T.reframe θ x) φ word d y r R =
      halfPlaneArmEventWithDefects T (θ + φ) word d (unframe θ x y) r R := by
  simp only [halfPlaneArmEventWithDefects, reframe_isArmInWithDefects,
    frame_preimage_rotHalfPlane θ x φ hx, reframe_embedding, comp_coord]
  rfl

theorem reframe_halfPlaneArmEventSeparated (I J : Fin j → AngleArc)
    (hx : (Complex.exp (-((θ + φ : ℝ) * Complex.I)) * x).im = 0) :
    halfPlaneArmEventSeparated (T.reframe θ x) φ word I J y r R =
      halfPlaneArmEventSeparated T (θ + φ) word I J (unframe θ x y) r R := by
  simp only [halfPlaneArmEventSeparated, reframe_isArmIn,
    frame_preimage_rotHalfPlane θ x φ hx, reframe_embedding, comp_coord]
  rfl

/-- Translations alone preserve the actual order at the branch cut, at all radii. -/
theorem reframe_zero_armEvent :
    armEvent (T.reframe 0 x) word 0 r R = armEvent T word x r R := by
  simp only [armEvent, reframe_isArmIn, Set.preimage_univ, unframe_zero, reframe_embedding,
    frame, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, sub_zero]
  rfl

end PeriodicTriangulation

theorem HasUniformEuclideanRSW.reframe {T : PeriodicTriangulation} {p : unitInterval}
    {s L : ℝ} {profile : ℝ → ℝ} (h : HasUniformEuclideanRSW T p s L profile)
    (θ : ℝ) (x : ℂ) : HasUniformEuclideanRSW (T.reframe θ x) p s L profile :=
  (T.reframe_rsw_iff θ x p s L profile).mpr h

theorem ReimerInequality.reframe {T : PeriodicTriangulation} {p : unitInterval}
    (h : ReimerInequality T p) (θ : ℝ) (x : ℂ) : ReimerInequality (T.reframe θ x) p := h

end

end PercolationRSW
