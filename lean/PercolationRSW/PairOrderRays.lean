-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderPaired

@[expose] public section

/-!
# Actual rays of free endpoints and transverse bars

Project a point along its ray to the target square. On the given
half-side the extra error in the tangential coordinate is at most
the normal displacement. This transfers the planar order to the rays
of the sites themselves, including the first and last vertices.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open GuardAnnuli
open Grid.Both (Valid)

variable {T : PeriodicTriangulation} {m n k : ℕ} {a b h η s L R : ℝ} {out : Bool}
  {u v : Grid.Index m η} {paths : Fin m → List T.V} {z y : Fin m → ℂ}
  {i : Fin m} {x p : ℂ} {f : Face} {l : List T.V} {ω : T.V → Bool} {word : Fin m → Bool}

private theorem radial_view {c : ℝ} (f : Face) (out : Bool) (R : ℝ) (x : ℂ) :
    f.depth ((c : ℂ)*x) = c * f.depth x ∧
    (f.view out R ((c : ℂ)*x)).im - (f.view out R x).im =
      (c-1) * sign (f.2 == out) (f.along x) := by
  rw [Face.view_eq,Face.view_eq]
  have he : f.1.coord ((c : ℂ)*x) = (c : ℂ) * f.1.coord x := by
    cases f.1 <;> apply Complex.ext <;> simp [Axis.coord]
  have scale (b : Bool) (y : ℝ) : sign b (c*y) = c*sign b y := by
    cases b <;> simp [sign]
  simp only [Face.depth,Face.along,he,Complex.re_ofReal_mul,Complex.im_ofReal_mul,scale]
  exact ⟨trivial,by ring⟩

/-- A whole neighborhood in the plane projects into the physical rim window. -/
theorem radial_mem (hr : Valid T R h η s L n)
    (hw : FreeEnd T out R (thickness h R) η f p l)
    (hx : ‖f.view out R x - p‖ ≤ 4*rad η (8*R) (3/4)) :
    ∃ q ∈ window out R η f p, posAngle q = posAngle x := by
  have hp := hr.size.rp
  have hg := Grid.gap hr.sc
  have hm := hr.sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1/2)
  have ht := hr.sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 3/4)
  have hy := (Complex.abs_im_le_norm _).trans hx
  rw [Complex.sub_im,abs_le] at hy
  have hd : |f.depth x - R| ≤ 4*rad η (8*R) (3/4) := by
    have he := (Complex.abs_re_le_norm _).trans hx
    rw [Complex.sub_re,hw.face,Face.view_eq] at he
    cases out <;> simpa [sign,abs_sub_comm] using he
  have hs : Side R (thickness h R) f x := by
    have hd' := abs_le.mp hd
    refine ⟨by linarith [hr.small,hr.size.tp],by linarith [hr.small,hr.size.tp],
      (f.wall_iff out R (12*thickness h R) _).mp ?_⟩
    constructor <;> linarith [hw.margin,hr.sc.rad_pos (3/4)]
  have ed := hs.depth hr.size.tp
  have hb : 0 < box x := by linarith [hs.1,hr.size.small,hr.size.tp]
  let c := R / box x
  have hc : 0 < c := div_pos hp hb
  have ec : c * box x = R := div_mul_cancel₀ _ hb.ne'
  obtain ⟨hdc,he⟩ := radial_view (c := c) f out R x
  rw [ed,ec] at hdc
  have hre : (f.view out R ((c : ℂ)*x)).re = 8*R := by simp [Face.view_eq,hdc,sign]
  have ha : |sign (f.2 == out) (f.along x)| ≤ box x := by
    rw [f.box]
    unfold sign
    split <;> simp
  have hi : |(f.view out R ((c : ℂ)*x)).im - (f.view out R x).im| ≤
      4*rad η (8*R) (3/4) := by
    rw [he,abs_mul]
    refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans ?_
    rw [← abs_of_pos hb,← abs_mul,sub_mul,one_mul,ec,abs_sub_comm,← ed]
    exact hd
  refine ⟨(c : ℂ)*x,?_,by rw [posAngle,posAngle,Complex.arg_ofReal_mul hc]⟩
  rw [← foot_view hre]
  apply foot_mem
  rw [abs_le] at hi ⊢
  constructor <;> linarith

/-- Disks in physical coordinates, centered on the rounded grid rays. -/
def disk (out : Bool) (R : ℝ) (u : Grid.Index m η) (i : Fin m) : Set ℂ :=
  {x | ‖(Grid.faces u i).view out R x - Grid.rounded R u i‖ ≤ 3*rad η (8*R) (3/4)}

theorem disk_ray (hr : Valid T R h η s L n)
    (hg : Grid.OnGrid T out R (thickness h R) η paths z u) (hx : x ∈ disk out R u i) :
    ∃ q ∈ window out R η (Grid.faces u i) (z i), posAngle q = posAngle x := by
  apply radial_mem hr (hg.window i)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Grid.rounded R u i) _).trans ?_
  rw [norm_sub_rev (Grid.rounded R u i) (z i)]
  change ‖(Grid.faces u i).view out R x - Grid.rounded R u i‖ ≤ 3*rad η (8*R) (3/4) at hx
  linarith [hg.near i,hr.sc.rad_pos (3/4)]

theorem last_mem_disk (hr : Valid T R h η s L n)
    (hg : Grid.OnGrid T out R (thickness h R) η paths z u)
    {w : T.V} (hw : w ∈ (paths i).getLast?) : T.pos w ∈ disk out R u i := by
  obtain ⟨q,⟨p,e⟩,_,ball,hn,_⟩ := (hg.window i).suffix
  have hq : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [← e,List.getLast?_append,List.getLast?_eq_some_getLast hq] at hw
  have hm : w ∈ q := List.mem_of_mem_getLast? (by rw [List.getLast?_eq_some_getLast hq]; exact hw)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z i) _).trans ?_
  linarith [ball w hm,hg.near i,hr.sc.rad_pos (3/4)]

theorem patch_mem_disk {w : T.V} (hw : w ∈ Grid.patch T out R u i) :
    T.pos w ∈ disk out R u i := Grid.patch_near hw

theorem cap_mem_disk (hr : Valid T R h η s L n)
    (hg : Grid.OnGrid T out R (thickness h R) η paths z u)
    {w : T.V} (hw : w ∈ paths i) (ho : -T.dMax < level out R (T.pos w)) :
    T.pos w ∈ disk out R u i :=
  (hg.cap hw ho).2.le.trans (by linarith [hr.sc.rad_pos (3/4)])

/-- The disks contain the bars and also all vertices of both end caps.
No angular information about either list endpoint is used as input. -/
theorem ordered_disks (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : Grid.OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : Grid.OnGrid T true b (thickness h b) η paths y v)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) :
    Ordered (disk false a u) (gridSort v) ∧ Ordered (disk true b v) (gridSort v) := by
  obtain ⟨p,q⟩ := grid_sorted ha hb hab hi ho hh
  constructor
  · intro i j hij x hx y hy
    obtain ⟨x',hx',ex⟩ := disk_ray ha hi hx
    obtain ⟨y',hy',ey⟩ := disk_ray ha hi hy
    rw [← ex,← ey]
    exact p hij _ hx' _ hy'
  · intro i j hij x hx y hy
    obtain ⟨x',hx',ex⟩ := disk_ray hb ho hx
    obtain ⟨y',hy',ey⟩ := disk_ray hb ho hy
    rw [← ex,← ey]
    exact q hij _ hx' _ hy'

/-- A form directly in terms of the two endpoint vertices of the final
paired paths. It makes no assertion about the paths before rerouting. -/
theorem ordered_endpoints (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : Grid.OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : Grid.OnGrid T true b (thickness h b) η paths y v)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) :
    let σ := gridSort v
    ∀ i j, i < j →
      (∀ x ∈ (paths (σ i)).head?, ∀ y ∈ (paths (σ j)).head?,
        posAngle (T.pos x) < posAngle (T.pos y)) ∧
      (∀ x ∈ (paths (σ i)).getLast?, ∀ y ∈ (paths (σ j)).getLast?,
        posAngle (T.pos x) < posAngle (T.pos y)) := by
  obtain ⟨p,q⟩ := ordered_disks ha hb hab hi ho hh
  have first (i) (x) (hx : x ∈ (paths i).head?) : T.pos x ∈ disk false a u i :=
    last_mem_disk ha hi (by simpa [rev] using hx)
  intro σ i j hij
  exact ⟨fun x hx y hy => p hij _ (first _ _ hx) _ (first _ _ hy),
    fun x hx y hy => q hij _ (last_mem_disk hb ho hx) _ (last_mem_disk hb ho hy)⟩

end PercolationRSW.ArmSweep.Flat.PairOrder
