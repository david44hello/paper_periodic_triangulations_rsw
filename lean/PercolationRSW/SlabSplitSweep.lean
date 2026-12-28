-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SlabArcCuts

@[expose] public section

/-!
# The buffered square sweep from the embedded strokes

Each generic drawing gives a proper arc for every crossing. The two
complementary sides of that arc supply the planar input to the catalogue.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.ArmSweep.Square

variable {T : PeriodicTriangulation} {N ε : ℝ}

theorem IsSlabArc.split {f : unitInterval → ℂ}
    (hf : IsSlabArc (lo T N ε) (hi T N ε) f)
    (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax) :
    ∃ U, Split (slab T N ε) (Set.range f) (corner (hi T N ε)) U := by
  refine split_of_arc hn he hf.continuous hf.injective rfl hf.positive hf.inner hf.outer ?_
  exact fun t a b => hf.between t ⟨lt_of_le_of_ne bot_le a.symm,lt_of_le_of_ne le_top b⟩

/-- The sweep and its representation, with no separation assumption. -/
theorem square_sweep_exists (hn : 20*T.dMax ≤ N) :
    ∃ ε : ℝ, ∃ g : Generic T N ε, ∃ P : Attachments T hn g.range,
      ∃ K : Catalogue T hn g.range, P.Represents K.drawing := by
  obtain ⟨ε,g,P,build⟩ := square_sweep hn
  exact ⟨ε,g,P,build (P.polygonCuts_of_generic g)⟩

end PercolationRSW.ArmSweep.Square
