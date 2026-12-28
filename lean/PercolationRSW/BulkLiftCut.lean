-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLift

@[expose] public section

/-!
# Restriction to the actual square rims
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Set GuardAnnuli

variable {a b : ℝ} {x y : ℂ} {A : Set ℂ}

/-- Last visit to the lower level before the first visit to the upper
level. Values at intermediate times are strictly between the levels. -/
theorem cut_times {f : ℝ → ℝ} (hf : Continuous f) (hab : a < b)
    (h₀ : f 0 ≤ a) (h₁ : b ≤ f 1) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ f s = a ∧ f t = b ∧
      ∀ u ∈ Ioo s t, f u ∈ Ioo a b := by
  have compact (u c : ℝ) : IsCompact (Icc 0 u ∩ {v | f v = c}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show b ∈ Icc (f 0) (f 1) from ⟨h₀.trans hab.le,h₁⟩)
  obtain ⟨t,⟨ht,et⟩,first⟩ := (compact 1 b).exists_isLeast ⟨v,hv,ev⟩
  change f t = b at et
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ht.1 hf.continuousOn
    (show a ∈ Icc (f 0) (f t) from ⟨h₀,hab.le.trans_eq et.symm⟩)
  obtain ⟨s,⟨hs,es⟩,last⟩ := (compact t a).exists_isGreatest ⟨w,hw,ew⟩
  change f s = a at es
  have hst : s < t := hs.2.lt_of_ne (fun e => hab.ne (es.symm.trans ((congrArg f e).trans et)))
  refine ⟨s,t,hs.1,hst,ht.2,es,et,?_⟩
  rintro u ⟨hu,hu'⟩
  constructor
  · by_contra! h
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc hu'.le hf.continuousOn
      (show a ∈ Icc (f u) (f t) from ⟨h,hab.le.trans_eq et.symm⟩)
    exact (hu.trans_le hz.1).not_ge (last ⟨⟨hs.1.trans (hu.le.trans hz.1),hz.2⟩,ez⟩)
  · by_contra! h
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc hu.le hf.continuousOn
      (show b ∈ Icc (f s) (f u) from ⟨es.le.trans hab.le,h⟩)
    exact (hz.2.trans_lt hu').not_ge (first ⟨⟨hs.1.trans hz.1,hz.2.trans (hu'.le.trans ht.2)⟩,ez⟩)

/-- Extract a traversal of the actual closed square band from any joining
path across it. Only the portion strictly between the two rims is retained
along with its endpoints. -/
theorem cut (hab : a < b) (hx : box x ≤ a) (hy : b ≤ box y) (hj : JoinedIn A x y) :
    ∃ p, Traversal a b p ∧ range p ⊆ A ∧ ∀ u ∈ Ioo (0 : unitInterval) 1, box (p u) ∈ Ioo a b := by
  let γ := hj.somePath.extend
  let f := box ∘ γ
  have hf : Continuous f := (show Continuous box by unfold box; fun_prop).comp γ.continuous
  obtain ⟨s,t,hs,hst,ht,es,et,mid⟩ := cut_times hf hab
    (by simpa [f,γ] using hx) (by simpa [f,γ] using hy)
  let g (u : unitInterval) := s + u.val * (t-s)
  have hg : Continuous g := by unfold g; fun_prop
  have h₀ : g 0 = s := by simp [g]
  have h₁ : g 1 = t := by simp [g]
  have gm : StrictMono g := fun u v h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (show u.val < v.val from h) (sub_pos.mpr hst)) _
  have inside (u : unitInterval) (hu : u ∈ Ioo (0 : unitInterval) 1) : f (g u) ∈ Ioo a b :=
    mid _ ⟨h₀ ▸ gm hu.1,h₁ ▸ gm hu.2⟩
  refine ⟨γ ∘ g,⟨γ.continuous.comp hg,by simpa only [f,Function.comp_apply,h₀] using es,
    by simpa only [f,Function.comp_apply,h₁] using et,?_⟩,?_,inside⟩
  · intro u
    change f (g u) ∈ Icc a b
    rcases (show (0 : unitInterval) ≤ u from u.property.1).eq_or_lt with rfl|hu
    · rw [h₀,es]
      exact ⟨le_rfl,hab.le⟩
    rcases (show u ≤ (1 : unitInterval) from u.property.2).eq_or_lt with rfl|hu'
    · rw [h₁,et]
      exact ⟨hab.le,le_rfl⟩
    exact Ioo_subset_Icc_self (inside u ⟨hu,hu'⟩)
  · rintro _ ⟨u,rfl⟩
    have hu : g u ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.trans (h₀ ▸ gm.monotone (show (0 : unitInterval) ≤ u from u.property.1)),
        (gm.monotone (show u ≤ (1 : unitInterval) from u.property.2)).trans (h₁.le.trans ht)⟩
    change γ (g u) ∈ A
    rw [show γ (g u) = hj.somePath ⟨g u,hu⟩ from Path.extend_apply _ hu]
    exact hj.somePath_mem _

end PercolationRSW.ArmSweep.Flat.BulkLift
