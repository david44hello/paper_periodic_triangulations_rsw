-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatPictureArc

@[expose] public section

/-!
# Splitting a closed rectangle along an embedded crossing

The first coordinate of the square increases downwards. Its true
bank therefore corresponds to the lower right corner of the strip.
The second coordinate increases from entry to exit.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Set Reroute
open Square (Split)
open Square.SlabSplit (Q Crosscut split_of_chart)

variable {T : PeriodicTriangulation} (D : Strip T)

def point (p : Q) : ℂ :=
  ⟨D.a + (D.b-D.a)*p.2.val, D.d - (D.d-D.c)*p.1.val⟩

def coord (z : ℂ) : Q :=
  (projIcc 0 1 zero_le_one ((D.d-z.im)/(D.d-D.c)),
    projIcc 0 1 zero_le_one ((z.re-D.a)/(D.b-D.a)))

theorem continuous_point : Continuous D.point := by
  have eq : D.point = fun p : Q =>
      ((D.a + (D.b-D.a)*p.2.val : ℝ) : ℂ) +
      ((D.d - (D.d-D.c)*p.1.val : ℝ) : ℂ)*Complex.I := by
    funext p
    apply Complex.ext <;> simp [point]
  rw [eq]
  fun_prop

theorem continuous_coord : Continuous D.coord := by
  have h₁ : Continuous fun z : ℂ => (D.d-z.im)/(D.d-D.c) :=
    (continuous_const.sub Complex.continuous_im).div_const _
  have h₂ : Continuous fun z : ℂ => (z.re-D.a)/(D.b-D.a) :=
    (Complex.continuous_re.sub continuous_const).div_const _
  exact (continuous_projIcc.comp h₁).prodMk (continuous_projIcc.comp h₂)

theorem point_mem (p : Q) : D.point p ∈ D.area := by
  have hx := sub_nonneg.mpr D.ab.le
  have hy := sub_nonneg.mpr D.cd.le
  have hu := mul_le_mul_of_nonneg_left p.2.property.2 hx
  have hv := mul_le_mul_of_nonneg_left p.1.property.2 hy
  have hu' := mul_nonneg hx p.2.property.1
  have hv' := mul_nonneg hy p.1.property.1
  simp only [area,point,Set.mem_ofPred_eq]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

variable {D} {z : ℂ}

lemma coord_fst (hz : z ∈ D.area) :
    (D.coord z).1.val = (D.d-z.im)/(D.d-D.c) := by
  have hy : (D.d-z.im)/(D.d-D.c) ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.mpr hz.2.2.2) (sub_nonneg.mpr D.cd.le),
      (div_le_one (sub_pos.mpr D.cd)).mpr (sub_le_sub_left hz.2.2.1 _)⟩
  simp only [coord,projIcc_of_mem _ hy]

lemma coord_snd (hz : z ∈ D.area) :
    (D.coord z).2.val = (z.re-D.a)/(D.b-D.a) := by
  have hx : (z.re-D.a)/(D.b-D.a) ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr D.ab.le),
      (div_le_one (sub_pos.mpr D.ab)).mpr (sub_le_sub_right hz.2.1 _)⟩
  simp only [coord,projIcc_of_mem _ hx]

theorem point_coord (hz : z ∈ D.area) : D.point (D.coord z) = z := by
  apply Complex.ext
  · change D.a + (D.b-D.a)*(D.coord z).2.val = z.re
    rw [coord_snd hz,mul_div_cancel₀ _ (sub_pos.mpr D.ab).ne']
    ring
  · change D.d - (D.d-D.c)*(D.coord z).1.val = z.im
    rw [coord_fst hz,mul_div_cancel₀ _ (sub_pos.mpr D.cd).ne']
    ring

theorem coord_point (D : Strip T) (p : Q) : D.coord (D.point p) = p := by
  have hp := D.point_mem p
  apply Prod.ext <;> apply Subtype.ext
  · rw [coord_fst hp]
    simp only [point,sub_sub_cancel,mul_div_cancel_left₀ _ (sub_pos.mpr D.cd).ne']
  · rw [coord_snd hp]
    simp only [point,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr D.ab).ne']

theorem point_bank (D : Strip T) : D.point ∘ Square.SlabSplit.bank = D.bank := by
  funext b
  cases b <;> apply Complex.ext <;> simp [point,Square.SlabSplit.bank,bank]

lemma coord_entry (hz : z ∈ D.area) : (D.coord z).2 = 0 ↔ z.re = D.a := by
  rw [Subtype.ext_iff,coord_snd hz]
  change (z.re-D.a)/(D.b-D.a) = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (sub_pos.mpr D.ab).ne',sub_eq_zero]

lemma coord_exit (hz : z ∈ D.area) : (D.coord z).2 = 1 ↔ z.re = D.b := by
  rw [Subtype.ext_iff,coord_snd hz]
  change (z.re-D.a)/(D.b-D.a) = 1 ↔ _
  rw [div_eq_one_iff_eq (sub_pos.mpr D.ab).ne',sub_left_inj]

/-- A proper arc gives the two open sides, with incidence along its
whole trace, by the square crosscut theorem. -/
theorem split_of_arc {γ : unitInterval → ℂ}
    (hc : Continuous γ) (hi : Function.Injective γ) (hw : ∀ t, D.wall (γ t))
    (h₀ : (γ 0).re = D.a) (h₁ : (γ 1).re = D.b)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → D.a < (γ t).re ∧ (γ t).re < D.b) :
    ∃ U, Split D.area (range γ) D.bank U := by
  have hb (t) : γ t ∈ D.area := by
    have hx : D.a ≤ (γ t).re ∧ (γ t).re ≤ D.b := by
      by_cases e₀ : t = 0
      · rw [e₀,h₀]; exact ⟨le_rfl,D.ab.le⟩
      by_cases e₁ : t = 1
      · rw [e₁,h₁]; exact ⟨D.ab.le,le_rfl⟩
      exact ⟨(hint t e₀ e₁).1.le,(hint t e₀ e₁).2.le⟩
    exact ⟨hx.1,hx.2,(hw t).1.le,(hw t).2.le⟩
  have cut : Crosscut (D.coord ∘ γ) := by
    refine ⟨D.continuous_coord.comp hc,?_,?_,?_,?_⟩
    · intro s t he
      exact hi ((point_coord (hb s)).symm.trans
        ((congrArg D.point he).trans (point_coord (hb t))))
    · intro t
      rw [Function.comp_apply,coord_fst (hb t)]
      exact ⟨div_pos (sub_pos.mpr (hw t).2) (sub_pos.mpr D.cd),
        (div_lt_one (sub_pos.mpr D.cd)).mpr (sub_lt_sub_left (hw t).1 _)⟩
    · intro t
      rw [Function.comp_apply,coord_entry (hb t)]
      refine ⟨fun e => ?_,fun e => e.symm ▸ h₀⟩
      by_contra ne
      have nt : t ≠ 1 := by rintro rfl; exact D.ab.ne (e.symm.trans h₁)
      exact (hint t ne nt).1.ne' e
    · intro t
      rw [Function.comp_apply,coord_exit (hb t)]
      refine ⟨fun e => ?_,fun e => e.symm ▸ h₁⟩
      by_contra ne
      have nt : t ≠ 0 := by rintro rfl; exact D.ab.ne (h₀.symm.trans e)
      exact (hint t nt ne).2.ne e
  rw [← D.point_bank]
  exact ⟨_,split_of_chart D.continuous_point D.continuous_coord D.point_mem
    (fun _ => point_coord) D.coord_point hb cut⟩

theorem Attachments.polygonCuts (P : Attachments D) : P.PolygonCuts := by
  intro l hc
  obtain ⟨γ,hc,hi,hr,hw,h₀,h₁,hint⟩ := P.stroke_arc hc
  rw [← hr]
  exact split_of_arc hc hi hw h₀ h₁ hint

end PercolationRSW.ArmSweep.Flat.Strip
