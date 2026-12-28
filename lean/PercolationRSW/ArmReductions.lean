-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LongArms
public import PercolationRSW.CriticalFive
public import PercolationRSW.FourArmGrid
public import PercolationRSW.ReimerArms

@[expose] public section

/-!
# Arm estimates and the geometric constructions for Theorem 1.1

The polynomial upper bound for a word of length j and the single-arm
result use the inputs indicated in their types. The last theorem
in this file is conditional. Its five geometric inputs are parts of the
paper's own arguments. They are not cited results.
-/

namespace PercolationRSW

open PeriodicTriangulation

/-- A common positive power per arm, for every word and every orientation.
This does not identify the five-arm exponent or give the strict four-arm exponent. -/
theorem critical_word_decay (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T halfParam) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      ∀ {j : ℕ} (word : Fin j → Bool),
        alphaArm T halfParam word r R ≤ C ^ j * (r / R) ^ (a * j) ∧
        ∀ φ, alphaHalfPlane T halfParam φ word r R ≤ C ^ j * (r / R) ^ (a * j) := by
  obtain ⟨_, s, b, _, _, _, hb, hb', hcir⟩ := thm_thm_2_13_all_scales_rsw T hBR
  exact ReimerArms.critical_alpha_poly hReimer hb hb' (le_max_left 1 (3 * s 7))
    (fun c x r hr => hcir c x r ((le_max_right _ _).trans hr))

/-- Four-arm gluing for the grid is a specialization of the long-annulus
input, with arbitrary fixed admissible separation parameters. -/
theorem four_arm_join_of_landings {T : PeriodicTriangulation}
    (hBR : BollobasRiordanLR T) (hlong : Annular.LongArmData T) :
    ∃ s K, Garban.Grid.OuterJoin T s K := by
  obtain ⟨s, θ, hs, hb, _⟩ := hlong.complete hBR (j := 4) (by decide) word4Alt
    (1/32) (1/32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs₁, hs₂⟩ := max_le_iff.mp hs
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  exact ⟨s, θ.cost, by linarith [T.dMax_pos], θ.one_le_cost,
    fun x => Annular.join_of_gaps hs₁ (hb x).1⟩

/-- The implication to Theorem 1.1. The outstanding local constructions
are required only at long scales. No custom axioms are introduced. -/
theorem theorem_1_1_of_arm_constructions (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hlong : Annular.LongArmData T)
    (hglobal : CriticalFive.Global T) (hswitch : CriticalFive.Switches T)
    (hcells : CriticalFive.Cells T) (hcover : Garban.Grid.CoverGeometry T) :
    Theorem_1_1_Statement T := by
  have h := thm_thm_2_13_all_scales_rsw T hBR
  have hsep : CriticalArmSepQMStatement T := hlong.critical hBR
  have hfive := CriticalFive.of_constructions hBR hsep hglobal hswitch hcells
  obtain ⟨_, _, hjoin⟩ := four_arm_join_of_landings hBR hlong
  exact ⟨h, thm_prop_2_14_part1_one_arm_decay T h, hfive, hcover.strict h hjoin hfive, hsep⟩

end PercolationRSW
