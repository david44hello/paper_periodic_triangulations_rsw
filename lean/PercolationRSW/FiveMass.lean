-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveQuad
public import PercolationRSW.PortAssembly

@[expose] public section

/-!
# A common switching estimate for the two bulk bounds

Only the upper estimate needs a packing of centers. For the lower
estimate use just the central cell and the fixed aspect ratio 40.
Both bounds use the local switch estimate in this quadrilateral.
-/

namespace PercolationRSW.FiveQuad

open MeasureTheory PeriodicTriangulation FiveArmSwitch

def Mass (T : PeriodicTriangulation) : Prop :=
  ∃ q s : ℝ, 0 < q ∧ ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
    ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
      q * alphaArm T halfParam word5Poly r R ≤
        T.critMeasure.real (switchIn (domain T R) (ends T R) true (openDisk x (4*r)))

variable {T : PeriodicTriangulation}

/-- The common domain may also be enlarged by a fixed factor relative to
the packing radius. The target probability still uses the original radii. -/
def MassAt (T : PeriodicTriangulation) (d : ℝ) : Prop :=
  ∃ q s : ℝ, 0 < q ∧ ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
    ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
      q * alphaArm T halfParam word5Poly r R ≤
        T.critMeasure.real (switchIn (domain T (d*R)) (ends T (d*R)) true (openDisk x (4*r)))

theorem Mass.one (h : Mass T) : MassAt T 1 := by simpa only [MassAt, Mass, one_mul] using h

theorem MassAt.upper {d : ℝ} (h : MassAt T d) (hd : 1 ≤ d) :
    ∃ C s : ℝ, 0 < C ∧ 1 ≤ s ∧ ∀ {r R : ℝ}, s ≤ r → r ≤ R →
      alphaArm T halfParam word5Poly r R ≤ C * (r/R)^2 := by
  obtain ⟨q, a, hq, h⟩ := h
  refine ⟨max 1600 (400/q), max 1 (max a (100*T.dMax)), by positivity, le_max_left _ _, ?_⟩
  intro r R hr hR
  simp only [max_le_iff] at hr
  have hr' := zero_lt_one.trans_le hr.1
  rcases le_total R (40*r) with hu | hu
  · exact (ArmCorridors.bulk_upper T halfParam hr' hR hu word5Poly).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hx : R ≤ d*R := le_mul_of_one_le_left (hr'.le.trans hR) hd
  exact (upper_of_local (crosses T (by linarith [hr.2.2, T.dMax_pos] : 20*T.dMax ≤ d*R))
    true halfParam hr' hu hq (h hr.2.1 hu)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem Mass.upper (h : Mass T) :
    ∃ C s : ℝ, 0 < C ∧ 1 ≤ s ∧ ∀ {r R : ℝ}, s ≤ r → r ≤ R →
      alphaArm T halfParam word5Poly r R ≤ C * (r/R)^2 :=
  h.one.upper le_rfl

theorem MassAt.central {d : ℝ} (h : MassAt T d) (hd : 1 ≤ d) (hBR : BollobasRiordanLR T) :
    ∃ p S : ℝ, 0 < p ∧ ∀ R, S ≤ R → 0 < R →
      p ≤ T.critMeasure.real (switchIn (domain T R) (ends T R) true (openDisk 0 (R/10))) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨q, a, hq, h⟩ := h
  obtain ⟨s, f, _, hf, hrsw⟩ := critical_uniform_rsw_of_br T hBR
  have hf' := (hf 960 (by norm_num)).1
  refine ⟨q * (f 960 ^ 5 * ((1/40 : ℝ)^2)), d*(40 * max a (960*s)), by positivity, ?_⟩
  intro R hR hpos
  let u := R/d
  have hp : 0 < u := by unfold u; positivity
  have hu : d*u = R := by unfold u; field_simp
  have hu' : u ≤ R := (le_mul_of_one_le_left hp.le hd).trans_eq hu
  have ha : max a (960*s) ≤ u/40 := by
    have hu'' : 40*max a (960*s) ≤ u := (le_div_iff₀ hd').mpr (by rwa [mul_comm])
    linarith
  have hl := five_arm_lower_comparable_of_uniform_rsw T halfParam (hrsw u)
    ((le_max_right _ _).trans ha) (by linarith : u/40 ≤ u) (by linarith) le_rfl word5Poly
  rw [show u/40/u = (1:ℝ)/40 by field_simp] at hl
  have hm := h (r := u/40) (R := u) ((le_max_left _ _).trans ha) (by linarith)
    0 (fun z hz => by change ‖z - 0‖ < 4*(u/40) at hz; change ‖z - 0‖ < u/2; linarith)
  rw [hu] at hm
  refine ((mul_le_mul_of_nonneg_left hl hq.le).trans hm).trans (measureReal_mono ?_)
  rintro ω ⟨v, hv, hw⟩
  exact ⟨v, by change ‖T.pos v - 0‖ < 4*(u/40) at hv; change ‖T.pos v - 0‖ < R/10; linarith, hw⟩

theorem Mass.central (h : Mass T) (hBR : BollobasRiordanLR T) :
    ∃ p S : ℝ, 0 < p ∧ ∀ R, S ≤ R → 0 < R →
      p ≤ T.critMeasure.real (switchIn (domain T R) (ends T R) true (openDisk 0 (R/10))) :=
  h.one.central le_rfl hBR

theorem five_join (h : Annular.LongArmData T) (hBR : BollobasRiordanLR T) :
    ∃ s K, 4*T.dMax ≤ s ∧ 1 ≤ K ∧ ∀ x : ℂ,
      Annular.Join halfParam x (armEvent T word5Poly x) s K := by
  obtain ⟨s, θ, hs, hb, _⟩ := h.complete hBR (j := 5) (by decide) word5Poly
    (1/40) (1/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs₁, hs₂⟩ := max_le_iff.mp hs
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  exact ⟨s, θ.cost, by linarith [T.dMax_pos], θ.one_le_cost,
    fun x => Annular.join_of_gaps hs₁ (hb x).1⟩

end PercolationRSW.FiveQuad
