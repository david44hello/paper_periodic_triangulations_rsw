-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteCurve

@[expose] public section

/-!
# Separation and clearance of the normalized center paths

Near the unit square a small distance to any other window would imply
that the two window centers are close. During the angular turn the
Euclidean radius by itself excludes every window.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli RadialArm.ArcTubes

variable {out half : Bool} {m : ℕ} {ε η r s a b d : ℝ} {i j : Fin m}
  {x y z : ℂ} {X : Fin m → ℂ} {θ : Fin m → ℝ}

structure Layout (half : Bool) (X : Fin m → ℂ) (θ : Fin m → ℝ) : Prop where
  unit : ∀ i, box (X i) = 1
  injective : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Function.Injective fun i => ray (blend t (posAngle (X i)) (θ i))
  upper : half = true → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    0 < (ray (blend t (posAngle (X i)) (θ i))).im

theorem Layout.apart (g : Layout half X θ) (h : Small η ε) (out : Bool) :
    Pairwise fun i k => Disjoint (trace out (X i) (θ i) η ε) (trace out (X k) (θ k) η ε) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro y hi hk
  obtain ⟨hp,hi⟩ := trace_angle h (g.unit i) hi
  have he := hi.symm.trans (trace_angle h (g.unit k) hk).2
  exact hik (g.injective _ (amount_mem out ‖y‖)
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') he))

theorem Layout.domain (g : Layout half X θ) (h : Small η ε)
    (hz : y ∈ trace out (X i) (θ i) η ε) : InDomain half y := by
  intro hh
  obtain ⟨hp,he⟩ := trace_angle h (g.unit i) hz
  have hu := g.upper hh i _ (amount_mem out ‖y‖)
  have h' := congrArg Complex.im he
  simp only [atRadius,heading,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero] at h'
  exact h'.symm ▸ mul_pos hp hu

theorem straight_part (h : Small η ε) (hx : box x = 1) (hz : y ∈ trace out x b η ε)
    (hnear : (if out then ‖y‖ ≤ 2 else 2/3 ≤ ‖y‖)) :
    ∃ r : ℝ, 0 < r ∧ y = (r : ℂ)*x ∧ (if out then 1 < r else r < 1) := by
  rcases hz with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
  · refine ⟨_,(radial_start (out := out) h hx hr).1,rfl,?_⟩
    cases out <;> simp [sign] <;> linarith [h.eta,hr.1]
  · have hp := range_pos h hx hr
    rw [norm_at hp.le] at hnear
    have hn := zero_lt_one.trans_le (square_norm hx).1
    refine ⟨_,div_pos hp hn,straight hnear hx,?_⟩
    cases out
    · have hu : r ≤ start false x η := hr.2
      simp only [start,sign,Bool.false_eq_true,↓reduceIte] at hu
      exact (div_lt_one hn).mpr (by linarith [mul_pos h.eta hn])
    · have hl : start true x η ≤ r := hr.1
      simp only [start,sign,↓reduceIte] at hl
      exact (one_lt_div hn).mpr (by linarith [mul_pos h.eta hn])

theorem beyond (h : Small η ε) (hx : box x = 1) (hz : y ∈ trace out x b η ε) :
    0 < level out 1 y := by
  by_cases hnear : (if out then ‖y‖ ≤ 2 else 2/3 ≤ ‖y‖)
  · obtain ⟨r,hr,rfl,hd⟩ := straight_part h hx hz hnear
    rw [level,box_scaled _ hr.le,hx,mul_one]
    cases out <;> simp [sign] at * <;> linarith
  cases out <;> simp [level,sign] at hnear ⊢ <;> linarith [box_low y,box_high y]

theorem clearance (h : Small η ε) (hx : box x = 1) (hz : y ∈ trace out x b η ε)
    (hw : box z = 1) (hs : d ≤ 1/4) (hd : 3*d < ‖x-z‖) : d < ‖y-z‖ := by
  by_contra! hc
  have hn := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hc)
  have near : (if out then ‖y‖ ≤ 2 else 2/3 ≤ ‖y‖) := by
    cases out <;> simp <;> linarith [(square_norm hw).1,(square_norm hw).2]
  obtain ⟨r,hr,rfl,_⟩ := straight_part h hx hz near
  have h₁ := box_le ((r : ℂ)*x) z
  have h₂ := box_le z ((r : ℂ)*x)
  rw [norm_sub_rev] at h₂
  rw [box_scaled _ hr.le,hx,hw] at h₁ h₂
  have hr' : |r-1| ≤ d := abs_le.mpr (by constructor <;> linarith)
  have hv : ‖(r : ℂ)*x-x‖ ≤ d * (3/2) := by
    rw [show (r : ℂ)*x-x = ((r-1 : ℝ) : ℂ)*x by push_cast; ring,norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul hr' (square_norm hx).2 (norm_nonneg _) ((abs_nonneg _).trans hr')
  have hu := norm_sub_le (x-(r : ℂ)*x) (z-(r : ℂ)*x)
  rw [sub_sub_sub_cancel_right,norm_sub_rev x ((r : ℂ)*x),norm_sub_rev z ((r : ℂ)*x)] at hu
  linarith [norm_nonneg ((r : ℂ)*x-z)]

theorem radii (h : Small η ε) (hx : box x = 1) (hz : y ∈ trace out x b η ε) :
    if out then 1 < ‖y‖ ∧ ‖y‖ < 20/3 else 1/8 < ‖y‖ ∧ ‖y‖ < 3/2 := by
  have hd := beyond h hx hz
  have hn := square_norm hx
  rcases hz with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
  · have hp := (radial_start (out := out) h hx hr).1
    rw [scaled _ hp.le]
    have hlo := mul_le_mul_of_nonneg_left hn.1 hp.le
    have hhi := mul_le_mul_of_nonneg_left hn.2 hp.le
    cases out <;> simp only [sign,Bool.false_eq_true,↓reduceIte] at * <;>
      constructor <;> linarith [hr.1,hr.2,h.eta,h.tiny]
  · have hp := range_pos h hx hr
    rw [norm_at hp.le]
    have hn' := mul_pos h.eta (zero_lt_one.trans_le hn.1)
    cases out <;> simp only [range,Set.mem_Icc,start,finish,sign,Bool.false_eq_true,↓reduceIte] at hr ⊢ <;>
      constructor <;> linarith [h.small,h.eps]

theorem final_ray (h : Small η ε) (hx : box x = 1) (hz : y ∈ trace out x b η ε)
    (hw : if out then 32/9 ≤ ‖y‖ else ‖y‖ ≤ 9/32) : y = (‖y‖ : ℂ)*ray b := by
  have he := (trace_angle h hx hz).2
  have ht : amount out ‖y‖ = 1 := by
    unfold amount
    apply min_eq_right
    refine le_trans ?_ (le_max_left _ _)
    cases out <;> simp at hw ⊢ <;> linarith
  simpa only [atRadius,heading,ht,blend,sub_self,zero_mul,one_mul,zero_add] using he

end PercolationRSW.ArmSweep.Flat.Road
