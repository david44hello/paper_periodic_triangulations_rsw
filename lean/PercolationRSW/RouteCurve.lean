-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatMain

@[expose] public section

/-!
# Normalized paths from a square to a prescribed circle

A single angular interpolation at each Euclidean radius preserves the
order of the rays. The interpolation stops before the final confinement
region. Near the square, each path follows its original ray, including
the portion crossing the transverse bar.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli RadialArm.ArcTubes

variable {out half : Bool} {m : ℕ} {ε η r s a b : ℝ} {i j : Fin m}
  {x y : ℂ} {X : Fin m → ℂ} {θ : Fin m → ℝ}

def ray (t : ℝ) := Complex.exp (t * Complex.I)

@[simp] theorem ray_norm (t : ℝ) : ‖ray t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem polar (z : ℂ) : (‖z‖ : ℂ) * ray (posAngle z) = z := by
  unfold ray posAngle
  split
  · exact Complex.norm_mul_exp_arg_mul_I z
  · rw [show (((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (z.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,Complex.norm_mul_exp_arg_mul_I]

theorem scaled (w : ℂ) (ht : 0 ≤ r) : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

theorem box_scaled (w : ℂ) (ht : 0 ≤ r) : box ((r : ℂ)*w) = r*box w := by
  simp [box,Complex.mul_re,Complex.mul_im,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]

theorem box_low (w : ℂ) : box w ≤ ‖w‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem box_high (w : ℂ) : ‖w‖ ≤ 3/2*box w := by
  have a := (abs_le.mp (show |w.re| ≤ box w from le_max_left _ _))
  have b := (abs_le.mp (show |w.im| ≤ box w from le_max_right _ _))
  have h := Complex.sq_norm w
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg w,mul_nonneg (sub_nonneg.mpr a.2) (by linarith : 0 ≤ box w + w.re),
    mul_nonneg (sub_nonneg.mpr b.2) (by linarith : 0 ≤ box w + w.im)]

def amount (out : Bool) (r : ℝ) :=
  min (max (if out then r-2 else 2-3*r) 0) 1

theorem amount_mem (out : Bool) (r : ℝ) : amount out r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

def heading (out : Bool) (x : ℂ) (b r : ℝ) :=
  blend (amount out r) (posAngle x) b

def atRadius (out : Bool) (x : ℂ) (b r : ℝ) :=
  (r : ℂ) * ray (heading out x b r)

theorem norm_at (h : 0 ≤ r) : ‖atRadius out x b r‖ = r := by
  rw [atRadius,scaled _ h,ray_norm,mul_one]

def start (out : Bool) (x : ℂ) (η : ℝ) := (1 + sign out (8*η)) * ‖x‖

def finish (out : Bool) (ε : ℝ) := if out then (1+ε)*(16/3) else (1-ε)*(3/16)

def range (out : Bool) (x : ℂ) (η ε : ℝ) : Set ℝ :=
  if out then Set.Icc (start out x η) (finish out ε)
  else Set.Icc (finish out ε) (start out x η)

def trace (out : Bool) (x : ℂ) (b η ε : ℝ) : Set ℂ :=
  {z | ∃ r ∈ Set.Icc η (8*η), z = ((1+sign out r : ℝ) : ℂ)*x} ∪
    (atRadius out x b '' range out x η ε)

structure Small (η ε : ℝ) : Prop where
  eta : 0 < η
  tiny : η ≤ 1/1024
  eps : 0 < ε
  small : ε ≤ 1/128

theorem square_norm (hx : box x = 1) : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2 := by
  constructor <;> linarith [box_low x,box_high x]

theorem start_bounds (h : Small η ε) (hx : box x = 1) :
    3/4 ≤ start out x η ∧ start out x η ≤ 7/4 := by
  have hn := square_norm hx
  have hlo : 0 ≤ 8*η*‖x‖ := by have := h.eta; positivity
  have hhi := mul_le_mul_of_nonneg_left hn.2 (by linarith [h.eta] : 0 ≤ 8*η)
  cases out <;> simp [start,sign] <;> constructor <;> linarith [h.tiny]

theorem straight (h : (if out then r ≤ 2 else 2/3 ≤ r)) (hx : box x = 1) :
    atRadius out x b r = ((r/‖x‖ : ℝ) : ℂ) * x := by
  have hm : amount out r = 0 := by
    cases out <;> simp [amount] at * <;> grind
  have hp : ‖x‖ ≠ 0 := ne_of_gt (zero_lt_one.trans_le (square_norm hx).1)
  rw [atRadius,heading,hm,blend]
  simp only [sub_zero,one_mul,zero_mul,add_zero,Complex.ofReal_div]
  calc
    _ = (r : ℂ) / (‖x‖ : ℂ) * ((‖x‖ : ℂ) * ray (posAngle x)) := by
      rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp)]
    _ = _ := by rw [polar]

theorem range_pos (h : Small η ε) (hx : box x = 1) (hr : r ∈ range out x η ε) : 0 < r := by
  cases out
  · have h' : finish false ε ≤ r := hr.1
    simp only [finish,Bool.false_eq_true,↓reduceIte] at h'
    linarith [h.small]
  · have h' : start true x η ≤ r := hr.1
    linarith [(start_bounds (out := true) h hx).1]

theorem radial_start (h : Small η ε) (hx : box x = 1) (hr : r ∈ Set.Icc η (8*η)) :
    0 < 1+sign out r ∧ amount out ((1+sign out r)*‖x‖) = 0 := by
  have hn := square_norm hx
  have h' := mul_le_mul_of_nonneg_left hn.2 (by linarith [hr.1,h.eta] : 0 ≤ r)
  have h'' := mul_nonneg (by linarith [hr.1,h.eta] : 0 ≤ r) (norm_nonneg x)
  constructor
  · cases out <;> simp [sign] <;> linarith [hr.1,hr.2,h.eta,h.tiny]
  · unfold amount
    rw [max_eq_right (by cases out <;> simp [sign] <;> linarith [hr.2,h.tiny]),min_eq_left zero_le_one]

theorem starts_on (h : Small η ε) (hx : box x = 1) :
    atRadius out x b (start out x η) = ((1+sign out (8*η) : ℝ) : ℂ)*x := by
  have hs := start_bounds (out := out) h hx
  have hp : ‖x‖ ≠ 0 := ne_of_gt (zero_lt_one.trans_le (square_norm hx).1)
  have h' : (if out then start out x η ≤ 2 else 2/3 ≤ start out x η) := by
    split <;> linarith
  rw [straight h' hx,start,mul_div_cancel_right₀ _ hp]

theorem trace_angle (h : Small η ε) (hx : box x = 1) (hz : y ∈ trace out x b η ε) :
    0 < ‖y‖ ∧ y = atRadius out x b ‖y‖ := by
  rcases hz with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
  · obtain ⟨hp,he⟩ := radial_start (out := out) h hx hr
    rw [scaled _ hp.le]
    refine ⟨mul_pos hp (zero_lt_one.trans_le (square_norm hx).1),?_⟩
    simp only [atRadius,heading,he,blend,sub_zero,one_mul,zero_mul,add_zero,Complex.ofReal_mul]
    rw [mul_assoc,polar]
  · have hp := range_pos h hx hr
    rw [norm_at hp.le]
    exact ⟨hp,rfl⟩

theorem compact (out : Bool) (x : ℂ) (b η ε : ℝ) : IsCompact (trace out x b η ε) := by
  have hp : Continuous (fun r : ℝ => ((1+sign out r : ℝ) : ℂ)*x) := by
    cases out <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hq : Continuous (atRadius out x b) := by
    cases out <;> unfold atRadius ray heading blend amount <;>
      simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hc : IsCompact (range out x η ε) := by unfold range; split <;> exact isCompact_Icc
  have he : {z | ∃ r ∈ Set.Icc η (8*η), z = ((1+sign out r : ℝ) : ℂ)*x} =
      (fun r : ℝ => ((1+sign out r : ℝ) : ℂ)*x) '' Set.Icc η (8*η) := by
    ext; simp only [Set.mem_ofPred_eq,Set.mem_image]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  unfold trace
  rw [he]
  exact (isCompact_Icc.image hp).union (hc.image hq)

end PercolationRSW.ArmSweep.Flat.Road
