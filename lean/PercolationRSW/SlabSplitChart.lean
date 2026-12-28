-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SlabSplitSquare
public import PercolationRSW.SquareGeometry

@[expose] public section

/-!
# A square chart for an upper half-annulus in the box norm

Use the real coordinate on the upper half of the unit diamond to label
rays. Along each ray the second coordinate varies linearly in the box
radius. Clipping both coordinates gives a continuous map on the entire
plane, so disjoint open sets pull back to disjoint ambient open sets.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.ArmSweep.Square.SlabSplit

open Set GuardAnnuli

variable {r R : ℝ} {z : ℂ}

def band (r R : ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ r ≤ box z ∧ box z ≤ R}

def width (z : ℂ) : ℝ := |z.re| + z.im

def coord (r R : ℝ) (z : ℂ) : Q :=
  (projIcc 0 1 zero_le_one ((z.re / max r (width z) + 1) / 2),
    projIcc 0 1 zero_le_one ((box z - r) / (R-r)))

def ray (x : unitInterval) : ℂ := ⟨2*x.val-1, 1-|2*x.val-1|⟩

def radius (r R : ℝ) (y : unitInterval) : ℝ := r + (R-r)*y.val

def point (r R : ℝ) (p : Q) : ℂ :=
  ((radius r R p.2 / box (ray p.1) : ℝ) : ℂ) * ray p.1

private lemma ray_im (x : unitInterval) : 0 ≤ (ray x).im :=
  sub_nonneg.mpr (abs_le.mpr ⟨by linarith [x.property.1],by linarith [x.property.2]⟩)

private lemma width_ray (x : unitInterval) : width (ray x) = 1 := by
  unfold width ray
  dsimp
  ring

private lemma box_ray (x : unitInterval) : 0 < box (ray x) := by
  have hx := width_ray x
  unfold width at hx
  have h₁ : |(ray x).re| ≤ box (ray x) := le_max_left _ _
  have h₂ : (ray x).im ≤ box (ray x) := (le_abs_self _).trans (le_max_right _ _)
  linarith

private lemma scale_box {a : ℝ} (ha : 0 < a) (w : ℂ) :
    box ((a : ℂ) * w) = a * box w := by
  simp only [box,Complex.re_ofReal_mul,Complex.im_ofReal_mul,abs_mul,
    abs_of_pos ha,mul_max_of_nonneg _ _ ha.le]

private lemma scale_width {a : ℝ} (ha : 0 < a) (w : ℂ) :
    width ((a : ℂ) * w) = a * width w := by
  simp only [width,Complex.re_ofReal_mul,Complex.im_ofReal_mul,abs_mul,abs_of_pos ha,mul_add]

theorem continuous_coord (hr : 0 < r) (h : r < R) : Continuous (coord r R) := by
  have hn (z : ℂ) : max r (width z) ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
  have h₁ : Continuous (fun z : ℂ => z.re / max r (width z)) :=
    Complex.continuous_re.div (by unfold width; fun_prop) hn
  have h₂ : Continuous (fun z : ℂ => (box z-r)/(R-r)) :=
    Continuous.div (by unfold box; fun_prop) continuous_const (fun _ => (sub_pos.mpr h).ne')
  exact (continuous_projIcc.comp ((h₁.add continuous_const).div_const 2)).prodMk
    (continuous_projIcc.comp h₂)

theorem continuous_point (r R : ℝ) : Continuous (point r R) := by
  have hc : Continuous ray := by
    have e : ray = fun x : unitInterval =>
        ((2*x.val-1 : ℝ) : ℂ) + ((1-|2*x.val-1| : ℝ) : ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [ray]
    rw [e]
    fun_prop
  have hd : Continuous (fun p : Q => radius r R p.2 / box (ray p.1)) :=
    Continuous.div (by unfold radius; fun_prop) (by unfold box; fun_prop)
      (fun p => (box_ray p.1).ne')
  exact (Complex.continuous_ofReal.comp hd).mul (hc.comp continuous_fst)

private lemma bounds (h : r < R) (y : unitInterval) :
    r ≤ radius r R y ∧ radius r R y ≤ R := by
  unfold radius
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) y.property.1)
  · linarith [mul_le_mul_of_nonneg_left y.property.2 (sub_nonneg.mpr h.le)]

private lemma scale_pos (hr : 0 < r) (h : r < R) (p : Q) :
    0 < radius r R p.2 / box (ray p.1) :=
  div_pos (hr.trans_le (bounds h p.2).1) (box_ray _)

theorem box_point (hr : 0 < r) (h : r < R) (p : Q) :
    box (point r R p) = radius r R p.2 := by
  rw [point,scale_box (scale_pos hr h p),div_mul_cancel₀ _ (box_ray _).ne']

theorem point_mem (hr : 0 < r) (h : r < R) (p : Q) :
    point r R p ∈ band r R := by
  refine ⟨?_,by rw [box_point hr h]; exact bounds h p.2⟩
  rw [point,Complex.im_ofReal_mul]
  exact mul_nonneg (scale_pos hr h p).le (ray_im _)

private lemma width_bound (hz : z ∈ band r R) : r ≤ width z := by
  refine hz.2.1.trans ?_
  unfold box width
  rw [abs_of_nonneg hz.1]
  exact max_le (le_add_of_nonneg_right hz.1) (le_add_of_nonneg_left (abs_nonneg _))

theorem coord_fst (hr : 0 < r) (hz : z ∈ band r R) :
    (coord r R z).1.val = (z.re / width z + 1) / 2 := by
  have hw := hr.trans_le (width_bound hz)
  have hb : |z.re / width z| ≤ 1 := by
    rw [abs_div,abs_of_pos hw,div_le_one hw]
    exact le_add_of_nonneg_right hz.1
  have ha : (z.re / width z + 1) / 2 ∈ unitInterval :=
    ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩
  simp only [coord,max_eq_right (width_bound hz),projIcc_of_mem _ ha]

theorem coord_snd (h : r < R) (hz : z ∈ band r R) :
    (coord r R z).2.val = (box z-r) / (R-r) := by
  have hy : (box z-r) / (R-r) ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.mpr hz.2.1) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hz.2.2 r)⟩
  simp only [coord,projIcc_of_mem _ hy]

theorem coord_point (hr : 0 < r) (h : r < R) (p : Q) :
    coord r R (point r R p) = p := by
  have hp := point_mem hr h p
  apply Prod.ext <;> apply Subtype.ext
  · rw [coord_fst hr hp,point,Complex.re_ofReal_mul,scale_width (scale_pos hr h p),
      width_ray,mul_one,mul_div_cancel_left₀ _ (scale_pos hr h p).ne']
    change (2*p.1.val-1+1)/2 = p.1.val
    ring
  · rw [coord_snd h hp,box_point hr h,radius,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']

theorem point_coord (hr : 0 < r) (h : r < R) (hz : z ∈ band r R) :
    point r R (coord r R z) = z := by
  have hw := hr.trans_le (width_bound hz)
  have e : 2*(coord r R z).1.val-1 = z.re / width z := by
    rw [coord_fst hr hz]
    ring
  have restore : (width z : ℂ) * ray (coord r R z).1 = z := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      simp only [ray,e,mul_div_cancel₀ _ hw.ne']
    · rw [Complex.im_ofReal_mul]
      simp only [ray,e,abs_div,abs_of_pos hw,mul_sub,mul_one,mul_div_cancel₀ _ hw.ne']
      unfold width
      ring
  have rad : radius r R (coord r R z).2 = box z := by
    rw [radius,coord_snd h hz,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
    ring
  have eq : box z = width z * box (ray (coord r R z).1) := by
    rw [← scale_box hw, restore]
  rw [point,rad,eq,mul_div_cancel_right₀ _ (box_ray _).ne',restore]

/-- The box radius increases from the bottom to the top of the square. -/
def chart (hr : 0 < r) (h : r < R) : band r R ≃ₜ Q where
  toFun z := coord r R z.val
  invFun p := ⟨point r R p, point_mem hr h p⟩
  left_inv z := Subtype.ext (point_coord hr h z.property)
  right_inv := coord_point hr h
  continuous_toFun := (continuous_coord hr h).comp continuous_subtypeVal
  continuous_invFun := (continuous_point r R).subtype_mk _

theorem point_bank (r R : ℝ) (b : Bool) : point r R (bank b) = corner R b := by
  cases b <;> apply Complex.ext <;> norm_num [point,bank,ray,radius,box,corner]

theorem coord_interior (hr : 0 < r) (hz : z ∈ band r R) (hi : 0 < z.im) :
    0 < (coord r R z).1.val ∧ (coord r R z).1.val < 1 := by
  rw [coord_fst hr hz]
  have hw := hr.trans_le (width_bound hz)
  have hb : |z.re / width z| < 1 := by
    rw [abs_div,abs_of_pos hw,div_lt_one hw]
    exact lt_add_of_pos_right _ hi
  constructor <;> linarith [abs_lt.mp hb]

theorem coord_bottom (h : r < R) (hz : z ∈ band r R) :
    (coord r R z).2 = 0 ↔ box z = r := by
  rw [Subtype.ext_iff,coord_snd h hz]
  change (box z - r)/(R-r) = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (sub_pos.mpr h).ne',sub_eq_zero]

theorem coord_top (h : r < R) (hz : z ∈ band r R) :
    (coord r R z).2 = 1 ↔ box z = R := by
  rw [Subtype.ext_iff,coord_snd h hz]
  change (box z - r)/(R-r) = 1 ↔ _
  rw [div_eq_one_iff_eq (sub_pos.mpr h).ne',sub_left_inj]

/-- At all points, including the reflex corners, being in the interior is
equivalent to the three strict inequalities. Varying only the radius
detects both square rims. -/
theorem interior_band (hr : 0 < r) (R : ℝ) :
    interior (band r R) = {z | 0 < z.im ∧ r < box z ∧ box z < R} := by
  ext z
  constructor
  · intro hz
    have hp := hr.trans_le (show z ∈ band r R from interior_subset hz).2.1
    have nh := mem_interior_iff_mem_nhds.mp hz
    have nhy : Ici (0 : ℝ) ∈ nhds z.im := by
      let f : ℝ → ℂ := fun y => z + ((y-z.im : ℝ) : ℂ)*Complex.I
      have hf : Continuous f := by unfold f; fun_prop
      have hx : f z.im = z := by simp [f]
      have hpre := (hf.continuousAt (x := z.im)).preimage_mem_nhds
        (show band r R ∈ nhds (f z.im) by rwa [hx])
      refine Filter.mem_of_superset hpre ?_
      intro y hy
      simpa [f,mem_Ici] using (show f y ∈ band r R from hy).1
    have nhr : Icc r R ∈ nhds (box z) := by
      let f : ℝ → ℂ := fun a => ((a / box z : ℝ) : ℂ)*z
      have hf : Continuous f := by unfold f; fun_prop
      have hx : f (box z) = z := by simp [f,hp.ne']
      have hpre := (hf.continuousAt (x := box z)).preimage_mem_nhds
        (show band r R ∈ nhds (f (box z)) by rwa [hx])
      refine Filter.mem_of_superset (Filter.inter_mem hpre (Ioi_mem_nhds hp)) ?_
      rintro a ⟨ha,hpos⟩
      have ha' := (show f a ∈ band r R from ha).2
      unfold f at ha'
      rwa [scale_box (div_pos hpos hp),div_mul_cancel₀ _ hp.ne'] at ha'
    rw [← mem_interior_iff_mem_nhds,interior_Ici] at nhy
    rw [← mem_interior_iff_mem_nhds,interior_Icc] at nhr
    exact ⟨nhy,nhr⟩
  · intro hz
    have hb : Continuous box := by unfold box; fun_prop
    have ho : IsOpen {w : ℂ | 0 < w.im ∧ r < box w ∧ box w < R} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt continuous_const hb).inter (isOpen_lt hb continuous_const))
    refine interior_maximal ?_ ho hz
    exact fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

end PercolationRSW.ArmSweep.Square.SlabSplit
