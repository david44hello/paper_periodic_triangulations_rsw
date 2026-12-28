-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.MainStatements

@[expose] public section

/-!
# Uniform lower scale and specialization to the critical measure

The rectangle theorem allows the threshold to depend on aspect ratio. Here we
use the more precise threshold from its proof. Requiring *both* side lengths
to exceed the same fixed base then suffices at every aspect ratio. This keeps
the constants in finite-cutoff arm estimates fixed as the outer radius varies.
-/

namespace PercolationRSW
open PeriodicTriangulation

/-- A single lower scale works simultaneously for all finite cutoffs. -/
theorem critical_uniform_rsw_of_br (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T) :
    ∃ (s : ℝ) (c : ℝ → ℝ), 10 * (T.dMax + T.dLambda) ≤ s ∧
      (∀ ρ : ℝ, 0 < ρ → 0 < c ρ ∧ c ρ ≤ 1 / 2) ∧
      ∀ L : ℝ, HasUniformEuclideanRSW T halfParam s L c := by
  obtain ⟨c, r₀, _, ⟨s, hs, heq⟩, hc, _, hrect, _⟩ :=
    all_scales_rsw_with_base T (bounded_aspect_ratio_of_br T hBR)
  refine ⟨s, c, hs, hc, fun L => ⟨hs, hc, ?_⟩⟩
  intro ρ r θ x hρ hr _ hwidth _
  have hscale : r₀ ρ ≤ r := by
    rw [heq]
    exact max_le hr ((div_le_iff₀ hρ).mpr (by rwa [mul_comm]))
  obtain ⟨hb, hb', hw, hw', _⟩ := hrect ρ θ r x hρ hscale
  exact ⟨hb, hb', hw, hw'⟩

/-- Proposition 2.16 with no upper cutoff, given its uniform finite-cutoff version. -/
theorem critical_arm_sep_of_uniform (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T)
    (hsep : ArmSepQMStatement T) : CriticalArmSepQMStatement T := by
  obtain ⟨s, c, hs, hc, hunif⟩ := critical_uniform_rsw_of_br T hBR
  intro j hj word η η' hη hηj hη' hη'j
  obtain ⟨a, b, r₀, D, ha, hab, hr, hD, h⟩ :=
    hsep s c hs hc hj word η η' hη hηj hη' hη'j
  have hL := fun L => h halfParam L (hunif L)
  refine ⟨a, b, r₀, D, ha, hab, ?_, hD, ?_, ?_, ?_, ?_, ?_⟩
  · exact (max_le_max le_rfl hs).trans hr
  · intro x r R I J hr hR
    exact (hL R).1 x r R I J hr hR le_rfl
  · intro x r R hr hR
    exact (hL (2 * R)).2.1 x r R hr hR le_rfl
  · intro x r m R hr hm hR
    exact (hL R).2.2.1 x r m R hr hm hR le_rfl
  · intro d x r R hr hR
    exact (hL R).2.2.2.1 d x r R hr hR le_rfl
  · intro φ t
    have hH := fun L => (hL L).2.2.2.2 φ t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r R I J hr hR
      exact (hH R).1 r R I J hr hR le_rfl
    · intro r R hr hR
      exact (hH (2 * R)).2.1 r R hr hR le_rfl
    · intro r m R hr hm hR
      exact (hH R).2.2.1 r m R hr hm hR le_rfl
    · intro d r R hr hR
      exact (hH R).2.2.2 d r R hr hR le_rfl

/-- The same cutoff removal for the two five-arm words and all rotated half-planes. -/
theorem critical_five_arm_of_uniform (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T)
    (hfive : FiveArmAndHalfPlaneStatement T) : CriticalFiveArmStatement T := by
  obtain ⟨s, c, hs, hc, hunif⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨a, b, ha, hab, h⟩ := hfive c hc
  obtain ⟨r₅, hr₅, hF⟩ := h s hs
  refine ⟨a, b, r₅, ha, hab, (le_max_left _ _).trans hr₅, ?_⟩
  intro r R hr hR
  exact hF halfParam R (hunif R) hr hR le_rfl

end PercolationRSW
