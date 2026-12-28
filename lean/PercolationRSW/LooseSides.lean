-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LooseEstimate

@[expose] public section

/-!
# A superlinear bound without three-arm angular order

Keep the two arms of opposite colors up to half the outer radius,
in whichever order their cut sites allow. The third arm has a disjoint
witness. Reimer's inequality, the linear two-arm estimate and a single
positive power for the third arm give the exponent 1+c.
-/

namespace PercolationRSW.Garban.Grid

open MeasureTheory PeriodicTriangulation

noncomputable section

variable {T : PeriodicTriangulation} {a b u C B : ℝ} {c : Bool}

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T halfParam)

theorem half_at_most {j : ℕ} (word : Fin j → Bool) (s : Side) (hab : a < b) :
    P (halfPlaneArmEvent T s.φ word s.base a b) ≤
      alphaHalfPlane T halfParam s.φ word a b := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  have hb : BddAbove (Set.range fun t : ℝ =>
      P (halfPlaneArmEvent T s.φ word (Complex.exp (s.φ * Complex.I) * (t : ℂ)) a b)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [alphaHalfPlane, ite_eq_right (not_le.mpr hab)]
  exact le_ciSup hb s.t

theorem Side.loose_le (s : Side) (hReimer : ReimerInequality T halfParam)
    (ha : 10*T.dMax ≤ a) (hb : 8*a ≤ b)
    (hexit : unorderedArmEvent T (rotHalfPlane s.φ) (sideWord c) s.base a b ⊆
      disjointOccur (halfPlaneArmEvent T s.φ word2BW s.base a (b/2) ∪
        halfPlaneArmEvent T s.φ word2WB s.base a (b/2))
      (armEvent T (fun _ : Fin 1 => !c) s.base a b))
    (hB : 0 < B)
    (hone : alphaArm T halfParam (fun _ : Fin 1 => !c) a b ≤ C * (a/b)^u)
    (hBW : alphaHalfPlane T halfParam s.φ word2BW a (b/2) ≤ B * (a/(b/2)))
    (hWB : alphaHalfPlane T halfParam s.φ word2WB a (b/2) ≤ B * (a/(b/2))) :
    T.critMeasure.real (s.loose T c a b) ≤ 4 * B * C * (a/b) ^ (1+u) := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  let L := halfPlaneArmEvent T s.φ word2BW s.base a (b/2)
  let H := halfPlaneArmEvent T s.φ word2WB s.base a (b/2)
  let A := armEvent T (fun _ : Fin 1 => !c) s.base a b
  have hd := T.dMax_pos
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hhalf : a + T.dMax ≤ b/2 := by linarith
  have hwide : a + T.dMax ≤ b := by linarith
  let S := T.annulusVertsFinset s.base (a - T.dMax) (b/2 + T.dMax)
  let U := T.annulusVertsFinset s.base (a - T.dMax) (b + T.dMax)
  have hp : DependsOnFinset (L ∪ H) S :=
    fun ω σ he => or_congr (ArmLanding.depends_halfPlane hhalf ω σ he)
      (ArmLanding.depends_halfPlane hhalf ω σ he)
  have hc : DependsOnFinset A U := ArmLanding.depends_bulk hwide
  have hmul := hReimer (L ∪ H) A (S ∪ U)
    (dependsOnFinset_mono Finset.subset_union_left hp)
    (dependsOnFinset_mono Finset.subset_union_right hc)
  have h₂ : P (L ∪ H) ≤ 4 * B * (a / b) := by
    have hl : P L ≤ B * (a/(b/2)) :=
      (half_at_most word2BW s (by linarith : a < b/2)).trans hBW
    have hh : P H ≤ B * (a/(b/2)) :=
      (half_at_most word2WB s (by linarith : a < b/2)).trans hWB
    refine ((measureReal_union_le L H).trans (add_le_add hl hh)).trans_eq ?_
    ring
  have h₁ : P A ≤ C * (a/b)^u :=
    (arm_le_alpha _ s.base (by linarith : a < b)).trans hone
  unfold loose critMeasure
  rw [percMeasure_shift_eq T halfParam s.shift (ArmLanding.depends_unordered hwide)]
  refine ((measureReal_mono hexit).trans hmul).trans ?_
  refine (mul_le_mul h₂ h₁ measureReal_nonneg (by positivity)).trans_eq ?_
  rw [Real.rpow_add (div_pos ha' hb'), Real.rpow_one]
  ring

end
end PercolationRSW.Garban.Grid
