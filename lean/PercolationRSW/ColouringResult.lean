-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.MainResult
public import PercolationRSW.ColouringLR

@[expose] public section

namespace PercolationRSW

/-- Theorem 1.1 for a periodic planar triangulation given the
large-rectangles property for continuous black crossings of an auxiliary
colouring, its local face data and Reimer's inequality for events supported
on finitely many sites at parameter one half. -/
theorem theorem_1_1_from_colouring (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ)
    (lr : ColouringLR T C) (corr : ColouringCorrespondence T C)
    (re : ReimerInequality T PeriodicTriangulation.halfParam) :
    Theorem_1_1_Statement T :=
  theorem_1_1 T (vertexLR_of_colouring lr corr) re

end PercolationRSW
