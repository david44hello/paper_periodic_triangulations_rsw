-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SlabArc
public import PercolationRSW.SlabSplit

@[expose] public section

/-!
# Separation for the polygonal strokes of the square sweep

This combines the primal parametrization with the slab separation theorem.
-/

namespace PercolationRSW.ArmSweep.Square.Attachments

set_option autoImplicit false

variable {T : PeriodicTriangulation} {N ε : ℝ}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}

/-- At a generic displacement, every allowed choice of attachments
separates the slab along each proper crossing. -/
theorem polygonCuts_of_generic (P : Attachments T hn he) (g : Generic T N ε) :
    P.PolygonCuts :=
  P.polygonCuts_of_arcs (P.stroke_arc g)

end PercolationRSW.ArmSweep.Square.Attachments
