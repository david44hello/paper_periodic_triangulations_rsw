-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGrid
public import PercolationRSW.OneArmJoin

@[expose] public section

/-!
# Transverse tiles and their supports

Use the middle half of the normal span of the free crossing. This leaves
room for the unconstrained endpoints of both contacting edges. Even these
endpoints are strictly past level zero, where the free cap applies.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid

open GuardAnnuli ScreenGates
open SweepPass (width width_pos)
open HalfPlanePacking (Box)
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R t η s L : ℝ} {m l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u : Index m η} {i k : Fin m}
  {paths : Fin m → List T.V} {z : Fin m → ℂ} {v : T.V}

def ratio (η : ℝ) := 6 * width η / η

def tile (R : ℝ) (u : Index m η) (i : Fin m) : Box :=
  ⟨center 0 η (8*R) (rounded R u i), Real.pi/2, ratio η, η*(8*R)/2⟩

theorem length_eq (hp : 0 < η) (R : ℝ) :
    ratio η * (η*(8*R)/2) = 3*rad η (8*R) (3/4) := by
  unfold ratio width rad
  field_simp
  ring

theorem depth_le (sc : Scales s L η (8*R) l) : η*(8*R) ≤ rad η (8*R) (3/4) := by
  simpa only [rad, Real.rpow_one] using sc.rad_mono (by norm_num : (3/4 : ℝ) ≤ 1)

theorem ratio_pos (hp : 0 < η) : 0 < ratio η := by
  have hw := width_pos hp
  unfold ratio
  positivity

theorem fits (sc : Scales s L η (8*R) l) (u : Index m η) (i : Fin m) :
    (tile R u i).Fits s L := by
  have hs := max_le_iff.mp sc.size
  have hb := sc.rad_small (by norm_num : (1/16 : ℝ) ≤ 3/4)
  have hd := depth_le sc
  simp only [Box.Fits,tile,length_eq sc.pos]
  exact ⟨ratio_pos sc.pos, by linarith, by linarith [sc.cutoff],
    by linarith, by linarith [sc.cutoff]⟩

theorem rect (x : ℂ) (a b : ℝ) :
    rotatedRect (Real.pi/2) x b a = rotatedRect 0 x a b ∧
    rectLeftSide (Real.pi/2) x b a = rectBottomSide 0 x a b ∧
    rectRightSide (Real.pi/2) x b a = rectTopSide 0 x a b := by
  have he : Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  refine ⟨?_,?_,?_⟩ <;> ext y <;>
    simp [rotatedRect,rectLeftSide,rectRightSide,rectBottomSide,rectTopSide,he,and_comm,abs_sub_comm]

def localPatch (T : PeriodicTriangulation) (R : ℝ) (u : Index m η) (i : Fin m) : Finset T.V :=
  (T.ballVertsFinset (rounded R u i) (3*rad η (8*R) (3/4))).filter fun v =>
    8*R + η*(8*R)/5 ≤ (T.pos v).re ∧ (T.pos v).re ≤ 8*R + 4*(η*(8*R))/5

def patch (T : PeriodicTriangulation) (out : Bool) (R : ℝ) (u : Index m η) (i : Fin m) :
    Finset T.V := localPatch ((faces u i).moved out R T) R u i

private theorem local_mem (sc : Scales s L η (8*R) l)
    (hR : HasUniformEuclideanRSW T p s L profile) {w : T.V} {x : ℂ}
    (he : T.G.Adj v w) (hd : ‖T.pos v - x‖ ≤ T.dMax)
    (hx : x ∈ rotatedRect 0 (tile R u i).center (η*(8*R)/2) (3*rad η (8*R) (3/4))) :
    v ∈ localPatch T R u i := by
  have hn : |normal 0 (x-center 0 η (8*R) (rounded R u i))| ≤ η*(8*R)/2/2 := hx.1
  have ht : |tangent 0 (x-center 0 η (8*R) (rounded R u i))| ≤ 3*rad η (8*R) (3/4)/2 := hx.2
  rw [normal_sub, (center_coord _ _ _ _).1, abs_le] at hn
  rw [tangent_sub, (center_coord _ _ _ _).2] at ht
  have hb := (coord_bounds 0 (x-rounded R u i)).2.2
  have hr : normal 0 (rounded R u i) = 8*R := by simp [normal,rounded]
  rw [normal_sub, tangent_sub, hr, abs_of_nonneg
    (by linarith [sc.M_pos, (sc.mesh hR).1, T.dMax_pos] : 0 ≤ normal 0 x - 8*R)] at hb
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ he ?_, ?_⟩
  · have h := norm_add_le (T.pos v - x) (x-rounded R u i)
    rw [sub_add_sub_cancel] at h
    linarith [depth_le sc, (sc.mesh hR).1, T.dMax_pos]
  · have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
    rw [Complex.sub_re] at hh
    simp [normal] at hn
    constructor <;> linarith [(sc.mesh hR).1, T.dMax_pos]

theorem local_inside (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile)
    (u : Index m η) (i : Fin m) : (tile R u i).Inside T (localPatch T R u i) := by
  have hn : 0 ≤ 3*rad η (8*R) (3/4)/2 := by linarith [sc.rad_pos (3/4)]
  simp only [Box.Inside,tile,length_eq sc.pos,(rect _ _ _).1,(rect _ _ _).2.1,(rect _ _ _).2.2]
  refine ⟨fun v w e hz => local_mem sc hR e (by rw [sub_self,norm_zero]; exact T.dMax_nonneg) hz,
    ?_, ?_⟩
  · intro v w e x hx hL
    exact local_mem sc hR e (Annular.edge_near e hx).1
      ⟨hL.1, by simp only [tile]; rw [hL.2,abs_neg,abs_of_nonneg hn]⟩
  · intro v w e x hx hU
    exact local_mem sc hR e.symm (Annular.edge_near e hx).2
      ⟨hU.1, by simp only [tile]; rw [hU.2,abs_of_nonneg hn]⟩

theorem inside (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile)
    (out : Bool) (u : Index m η) (i : Fin m) :
    (tile R u i).Inside ((faces u i).moved out R T) (patch T out R u i) :=
  local_inside sc (hR.reframe _ _) u i

theorem patch_near (hv : v ∈ patch T out R u i) :
    ‖(faces u i).view out R (T.pos v) - rounded R u i‖ ≤ 3*rad η (8*R) (3/4) := by
  rw [← Face.position]
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2

theorem patch_side (sc : Scales s L η (8*R) l)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hu : Admissible out R t u)
    (hv : v ∈ patch T out R u i) : Side R t (faces u i) (T.pos v) := by
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans (patch_near hv))
  rw [Complex.sub_im] at hy
  obtain ⟨ha,hb⟩ := hu.margin i
  have hg := gap sc
  have hr := sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1/2)
  have wall := ((faces u i).wall_iff out R (12*t) (T.pos v)).mp
    ⟨by linarith [sc.rad_pos (3/4)], by linarith [sc.rad_pos (3/4)]⟩
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans (patch_near hv))
  rw [Complex.sub_re, Face.view_eq] at hx
  change -(3*rad η (8*R) (3/4)) ≤ 8*R + sign out ((faces u i).depth (T.pos v) - R) - 8*R ∧
    8*R + sign out ((faces u i).depth (T.pos v) - R) - 8*R ≤ 3*rad η (8*R) (3/4) at hx
  have hd := sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 3/4)
  refine ⟨?_,?_,wall⟩ <;> cases out <;> simp [sign] at hx <;>
    linarith only [hx,hd,hsmall,sc.rad_pos (3/4)]

theorem patch_level (ht : Size T R t) (hs : Side R t (faces u i) (T.pos v))
    (hv : v ∈ patch T out R u i) :
    η*(8*R)/5 ≤ level out R (T.pos v) ∧ level out R (T.pos v) ≤ 4*(η*(8*R))/5 := by
  have hx := (Finset.mem_filter.mp hv).2
  rw [Face.position,Face.view_eq,hs.depth ht.tp] at hx
  simp only [level] at *
  constructor <;> linarith

/-- A point on another half-side is excluded by uniqueness. Within the
same half-side we use the rounded separation. -/
theorem far (sc : Scales s L η (8*R) l) (hu : Admissible out R t u)
    (hik : i ≠ k) (hf : faces u i = faces u k) (hv : v ∈ patch T out R u i) :
    3*rad η (8*R) (3/4) < ‖(faces u k).view out R (T.pos v) - rounded R u k‖ := by
  have hi := patch_near hv
  rw [hf] at hi
  have h := norm_sub_le ((faces u k).view out R (T.pos v) - rounded R u k)
    ((faces u k).view out R (T.pos v) - rounded R u i)
  rw [sub_sub_sub_cancel_left] at h
  have he := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_im] at he
  linarith [hu.spaced i k hik hf, gap sc, sc.rad_pos (3/4)]

theorem disjoint (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hu : Admissible out R t u) (hik : i ≠ k) :
    Disjoint (patch T out R u i) (patch T out R u k) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have hf := (patch_side sc hsmall hu hv).unique (patch_side sc hsmall hu hw) ht.tp
  exact (far sc hu hik hf hv).not_ge (patch_near hw)

theorem OnGrid.avoid (h : OnGrid T out R t η paths z u) (sc : Scales s L η (8*R) l)
    (ht : Size T R t) (hsmall : rad η (8*R) (1/16) ≤ t/10) (hik : i ≠ k)
    (hv : v ∈ patch T out R u i) : v ∉ paths k := by
  intro hw
  have hu := h.admissible sc
  have hs := patch_side sc hsmall hu hv
  have he := (patch_level ht hs hv).1
  obtain ⟨hk,hk'⟩ := h.cap hw (by linarith [T.dMax_pos, mul_pos sc.pos sc.M_pos])
  linarith [far sc hu hik (hs.unique hk ht.tp) hv, sc.rad_pos (3/4)]

end PercolationRSW.ArmSweep.Flat.Grid
