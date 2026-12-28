-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatCompare
public import PercolationRSW.BareGrow

@[expose] public section

/-!
# The full conclusion from fixed-ratio routing of free ends

The routing hypothesis concerns a family with two separated windows
per arm. Large-scale extension, choosing the successful pair of trials,
and comparison to the original ordered event are all proved here or in
the imported development.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open Annular Annular.Turn PeriodicTriangulation

theorem growth_of_rectangle {T : PeriodicTriangulation} (br : BollobasRiordanLR T)
    {j : ℕ} (word : Fin j → Bool) {A : Fin j → AngleArc} {α ε : ℝ} (g : Pattern A α ε) :
    ∃ K s : ℝ, 1 ≤ K ∧ Growth T word A ε K s := by
  obtain ⟨s,K,_,hK,extend⟩ := bare_grow_iterate br g.pos g.small g.narrow j
  refine ⟨K,s,hK,?_⟩
  intro φ x half pos i r R hr hR
  cases half
  · change φ = 0 at pos
    subst φ
    rw [target_bulk,target_bulk]
    exact extend (chart_bulk x g.bulk le_rfl) word i r R hr hR
  · obtain ⟨t,rfl⟩ := (show ∃ t : ℝ, x = Complex.exp (φ * Complex.I) * (t : ℂ) from pos)
    rw [target_half (boundary_point φ t),target_half (boundary_point φ t)]
    exact extend (chart_half φ t g.upper le_rfl) word i r R hr hR

theorem Routing.guarded {T : PeriodicTriangulation} (h : Routing T) (br : BollobasRiordanLR T)
    (re : ReimerInequality T halfParam) : GuardedData T :=
  PricedData.guarded (h.priced br re (@growth_of_rectangle T br)) br

end PercolationRSW.ArmSweep.Flat

namespace PercolationRSW

/-- This implication uses the cost of routing
two separated free windows to prescribed angles at fixed radius ratios. -/
theorem theorem_1_1_of_window_routing (T : PeriodicTriangulation)
    (br : BollobasRiordanLR T) (re : ReimerInequality T PeriodicTriangulation.halfParam)
    (route : ArmSweep.Flat.Routing T) : Theorem_1_1_Statement T :=
  theorem_1_1_of_guarded T br re (route.guarded br re)

end PercolationRSW
