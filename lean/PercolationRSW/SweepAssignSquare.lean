-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepAssign
public import PercolationRSW.SquareSweep

@[expose] public section

/-!
# Assignment at the upper half-square

A target may contain the whole chosen crossing together with a gate up
to an anchor beyond the buffered level. The first edge through that level
certifies an exit site, independently of later excursions of the gate.
-/

namespace PercolationRSW.ArmSweep.Assign

set_option autoImplicit false

open GuardAnnuli Reroute Square

variable {T : PeriodicTriangulation} {N ε : ℝ} {m t : ℕ}
  {S : Fin t → Set T.V} {y : Fin t → T.V}
  {ω : T.V → Bool} {word : Fin m → Bool}
  {start : Fin m → T.V} {original : Fin m → List T.V}

/-- Covers anchors on exit sites and anchors beyond the buffered level.
Only upper-half-plane membership is required along the target. -/
theorem Boundary.square (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax)
    (upper : ∀ u, ∀ v ∈ S u, 0 < (T.pos v).im)
    (tip : ∀ u, y u ∈ region T N ε → y u ∈ exitSites T N ε) :
    Boundary (domain T hn he) T.G S y := by
  refine ⟨tip, ?_⟩
  intro u x _ z hz e hx no
  refine ⟨e, upper u z hz, ?_⟩
  by_contra! h
  apply no
  refine ⟨⟨hx, ?_⟩, z, e, upper u z hz, h⟩
  unfold lo
  unfold hi at h
  linarith [box_le (T.pos z) (T.pos x), T.edge_dist_le_dMax e.symm, he.2, T.dMax_pos]

/-- Take an entire crossing and its branch up to a designated exterior
vertex. No side relation between full arms is used. -/
theorem assign_square {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}
    (src : Arms (domain T hn he) ω start word original)
    (H : Targets T.G S y) (upper : ∀ u, ∀ v ∈ S u, 0 < (T.pos v).im)
    (high : ∀ u, hi T N ε ≤ box (T.pos (y u)))
    (mono : ∀ u, ∀ v ∈ S u, ω v = ω (y u))
    (bound : CrossingBound (domain T hn he) ω word S) :
    ∃ index out, Extensions T.G ω start word S y original index out :=
  assign_of_crossings src (le_refl T.G) H
    (Boundary.square hn he upper (fun u hy => ((high u).not_gt hy.2).elim)) mono bound

end PercolationRSW.ArmSweep.Assign
