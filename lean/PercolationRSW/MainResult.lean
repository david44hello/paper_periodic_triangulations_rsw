-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteCost
public import PercolationRSW.OuterChargeMain
public import PercolationRSW.RingArc
public import PercolationRSW.RingCompleteSplit

@[expose] public section

/-!
# Theorem 1.1

Here the hypotheses are the vertex version of the large-rectangles
estimate and Reimer's disjoint-occurrence inequality.
The proof of arm separation uses simultaneous local sweeps, routes
the free ends in geometric order, and restores the prescribed word
at fixed windows in the reserved terminal annuli.
-/

set_option autoImplicit false

namespace PercolationRSW

namespace ArmSweep.Flat

open Annular Annular.Turn PairColor

theorem pattern_exists {j : ℕ} (hj : 0 < j) :
    ∃ (A : Fin j → AngleArc) (α ε : ℝ), Pattern A α ε := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  let α := 1/(8*(j : ℝ))
  have hp : 0 < α := by unfold α; positivity
  have ha : α < 1/(4*(j : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨A,hu,_,hh,_⟩ := RadialArm.common_arcs hj hp hp ha ha
  exact ⟨A,α,min (1/128) (α/128),lt_min (by norm_num) (by positivity),
    min_le_left _ _,min_le_right _ _,hu,hh⟩

theorem Pattern.cuts {T : PeriodicTriangulation} {j : ℕ} {A : Fin j → AngleArc}
    {α ε : ℝ} (g : Pattern A α ε) : PatternCuts T A ε := by
  have one {φ : ℝ} {H : Set ℂ} {x : ℂ} {U : Ends j}
      (chart : Chart φ H x α A U) (r R : ℝ) (hr : T.dMax/ε ≤ r) (hR : 4096*r ≤ R) :
      WindowCuts T x φ U ε r (R/6) := by
    have he := g.pos
    have hm : T.dMax ≤ ε*r := by rw [mul_comm]; exact (div_le_iff₀ he).mp hr
    have hp : 0 < r := pos_of_mul_pos_right (T.dMax_pos.trans_le hm) he.le
    have mesh : T.dMax ≤ r/128 := by linarith [mul_le_mul_of_nonneg_right g.small hp.le]
    obtain ⟨P⟩ := Ring.arcPicture x mesh (by linarith : 256*r ≤ R/6)
    exact P.windowCuts chart he g.small g.narrow hm
  exact ⟨T.dMax/ε,fun x => one (chart_bulk x g.bulk le_rfl),
    fun φ t => one (chart_half φ t g.upper le_rfl)⟩

theorem joined_routes (T : PeriodicTriangulation) : JoinedPermRouting T := by
  intro j hj word
  have : NeZero j := ⟨by omega⟩
  obtain ⟨A,α,ε,g⟩ := pattern_exists (by omega : 0 < j)
  exact ⟨A,α,ε,g,Road.joined_routes T word g,g.cuts⟩

end ArmSweep.Flat

/-- All five parts of Theorem 1.1, with the two estimates as
explicit hypotheses at the critical parameter. -/
theorem theorem_1_1 (T : PeriodicTriangulation) (br : BollobasRiordanLR T)
    (re : ReimerInequality T PeriodicTriangulation.halfParam) :
    Theorem_1_1_Statement T :=
  theorem_1_1_of_joined_perm_routing T br re (ArmSweep.Flat.joined_routes T)

end PercolationRSW
