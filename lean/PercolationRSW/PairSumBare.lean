-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairSum
public import PercolationRSW.TurningPrior

@[expose] public section

/-!
# Uniform synchronized comparison for the bare central landing

The schedule supplies a first-success sum for each window. The lower
estimate for the final event comes from the rectangle input alone.
-/

namespace PercolationRSW.Annular.Turn

open ArmSeparation.PairSum (trials)
open PeriodicTriangulation

variable {T : PeriodicTriangulation} {ε α : ℝ}

local notation "𝓟" => MeasureTheory.Measure.real T.critMeasure

/-- The starting scale is common to all words. Fix the growth factor
before tuning the paired trials, then choose the reboxing cost, including
any grid cardinality. Both domains use the same constants. -/
theorem uniform_bare_pair_sum (hBR : BollobasRiordanLR T) (he : 0 < ε) (hh : 2 * ε ≤ α) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ (j : ℕ) (K : ℝ), 1 ≤ K →
      ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 ≤ C →
        ∃ L : ℝ, 0 < L ∧
          ∀ {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
            Chart φ H x α I U → ∀ (word : Fin j → Bool) {r R : ℝ} {k d : ℕ},
            s ≤ r → ArmSeparation.Window r R k d →
            ∀ {A : Event T} {B : ℕ → Event T},
              𝓟 A ≤ (∑ i ∈ Finset.range (trials d), δ ^ i * 𝓟 (B i)) + δ ^ trials d →
              (∀ i < trials d, 𝓟 (B i) ≤
                C * K ^ i * 𝓟 (bare T H x word U ε r (R / 6))) →
              𝓟 A ≤ L * 𝓟 (bare T H x word U ε r (R / 6)) := by
  obtain ⟨q, s, hq, hs, prior⟩ := bare_prior hBR he hh
  refine ⟨s, hs, fun j K hK => ⟨ArmSeparation.PairSum.budget K q j,
    ArmSeparation.PairSum.budget_pos hK hq j, fun C hC =>
      ⟨ArmSeparation.PairSum.bound C q j, ArmSeparation.PairSum.bound_pos hC hq j, ?_⟩⟩⟩
  intro φ H x I U chart word r R k d hr hw A B hsum hrebox
  exact hsum.trans (ArmSeparation.PairSum.sum_and_absorb hK hq hC
    (prior chart word hr hw) hrebox)

end PercolationRSW.Annular.Turn
