-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairBarsGeometry
public import PercolationRSW.CriticalArms

@[expose] public section

/-!
# Uniform constants for two-ended bar attachment

The guard parameters from the paired trials suffice. There is no need
to repeat a trial here. The common lower threshold is independent of
the radii, the word, its length, and the choice of domain.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.Both

open GuardAnnuli MeasureTheory
open ArmSeparation (Event)
open scoped Classical

variable {T : PeriodicTriangulation} {half : Bool} {a b h η s L : ℝ} {m na nb : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u v : Index m η} {i k : Fin m}
  {ω σ : T.V → Bool} {word : Fin m → Bool} {x : T.V}

open PeriodicTriangulation

/-- No guard annuli need to be sampled for this step. The scale
inequalities with count zero follow from the strip width constraint. -/
theorem valid_of_large {R : ℝ} (hh : h ≤ 1/10000)
    (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ))) (hf : η ^ (1/16 : ℝ) ≤ h/100)
    (hR : HasUniformEuclideanRSW T p s L profile)
    (hr : max 1 (max 1 (20*s) / η) ≤ R) (hL : 8*R ≤ L) :
    Valid T R h η s L 0 := by
  obtain ⟨hr,hbase⟩ := max_le_iff.mp hr
  have hs : max 1 (20*s) ≤ η * (8*R) := by
    rw [mul_comm η]
    exact (div_le_iff₀ he).mp (hbase.trans (by linarith))
  have hp : (η ^ (1/32 : ℝ))^2 = η ^ (1/16 : ℝ) := by
    rw [sq,← Real.rpow_add he]
    norm_num
  have sc : Scales s L η (8*R) 0 := by
    refine ⟨he,hu,hs,hL,?_⟩
    rw [pow_zero,mul_one]
    nlinarith only [hp,hf,hh]
  have hsmall : rad η (8*R) (1/16) ≤ thickness h R/10 := by
    have hp' := sc.rad_pos (1/16)
    unfold rad at hp' ⊢
    unfold thickness
    linarith [mul_le_mul_of_nonneg_right hf sc.M_pos.le]
  have ht : Size T R (thickness h R) := by
    constructor
    · have hm := sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1)
      rw [show rad η (8*R) 1 = η*(8*R) by rw [rad,Real.rpow_one]] at hm
      linarith [(sc.mesh hR).1,T.dMax_pos]
    · unfold thickness
      linarith [mul_le_mul_of_nonneg_right hh sc.M_pos.le]
  exact ⟨ht,sc,hsmall⟩

/-- The input probability is explicitly that of the free pair. The
positive factor is charged once for each end of each arm. -/
theorem large_joined (hh : h ≤ 1/10000) (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ)))
    (hf : η ^ (1/16 : ℝ) ≤ h/100) (hR : HasUniformEuclideanRSW T p s L profile)
    (hr : max 1 (max 1 (20*s) / η) ≤ a) (hab : 4*a ≤ b) (hL : 8*b ≤ L) :
    Valid T a h η s L 0 ∧ Valid T b h η s L 0 ∧
      ∀ {m : ℕ} (word : Fin m → Bool) (half : Bool), ∃ u v : Index m η,
        (T.percMeasure p).real (paired T half a b h η word) * freeFactor profile η ^ (2*m) ≤
          (T.percMeasure p).real (joined T half a b h word u v) := by
  have hle : a ≤ b := by linarith [(max_le_iff.mp hr).1]
  have ha := valid_of_large hh he hu hf hR hr (by linarith)
  have hb := valid_of_large hh he hu hf hR (hr.trans hle) hL
  refine ⟨ha,hb,?_⟩
  intro m word half
  obtain ⟨u,v,_,hp⟩ := optimal_joined ha hb hle hR half word
  exact ⟨u,v,hp⟩

/-- Use the same values of h and η as in the first-success estimate.
No Reimer input is needed after the paired windows have been obtained. -/
theorem critical_joined (T : PeriodicTriangulation) (br : BollobasRiordanLR T)
    (hh : h ≤ 1/10000) (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ)))
    (hf : η ^ (1/16 : ℝ) ≤ h/100) :
    ∃ s r₀ q : ℝ, 1 ≤ r₀ ∧ 0 < q ∧ ∀ {a b : ℝ}, r₀ ≤ a → 4*a ≤ b →
      Valid T a h η s (8*b) 0 ∧ Valid T b h η s (8*b) 0 ∧
      ∀ {m : ℕ} (word : Fin m → Bool) (half : Bool), ∃ u v : Index m η,
        T.critMeasure.real (paired T half a b h η word) * q ^ (2*m) ≤
          T.critMeasure.real (joined T half a b h word u v) := by
  obtain ⟨s,f,_,hpos,rsw⟩ := critical_uniform_rsw_of_br T br
  refine ⟨s,max 1 (max 1 (20*s) / η),freeFactor f η,le_max_left _ _,?_,?_⟩
  · unfold freeFactor ArmSeparation.gridSize
    exact div_pos (hpos _ (ratio_pos he)).1 (by positivity)
  · intro a b hr hab
    exact large_joined hh he hu hf (rsw (8*b)) hr hab le_rfl

end PercolationRSW.ArmSweep.Flat.Grid.Both
