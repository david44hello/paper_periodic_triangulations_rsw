-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ThreePackingGuarded
public import PercolationRSW.TwoPackingGeometry
public import PercolationRSW.FiveUnified

@[expose] public section

/-!
# Both boundary exponents from the guarded separation construction

The two packings may use different local scales and different windows.
Taking minima of the two lower bounds and a common lower scale is enough.
-/

namespace PercolationRSW

open MeasureTheory PeriodicTriangulation

variable {T : PeriodicTriangulation}

namespace HalfPlanePacking

theorem CellData.weaken {p : unitInterval} {s L η δ η' δ' r R x a : ℝ} {f : ℝ → ℝ}
    {D : Window T} {j : ℕ} {w : Fin j → Bool} {E : Set (T.V → Bool)}
    (h : CellData D p s L f η δ r R w x a E) (hη : η' ≤ η) (hδ : δ' ≤ δ) :
    CellData D p s L f η' δ' r R w x a E := by
  intro t k z hn
  obtain ⟨B, hB⟩ := h t k hn
  exact ⟨B, { hB with
    price := hδ.trans hB.price
    landing := (mul_le_mul_of_nonneg_right hη measureReal_nonneg).trans hB.landing }⟩

end HalfPlanePacking

theorem Annular.GuardedData.cells (h : Annular.GuardedData T) (hBR : BollobasRiordanLR T) :
    CriticalFive.Cells T := by
  intro s f hrsw
  obtain ⟨a, b, S, ha, hb, h₂⟩ := HalfPlanePacking.Two.cells h s f hrsw
  obtain ⟨c, d, U, hc, hd, h₃⟩ :=
    HalfPlanePacking.ThreePackingGeometry.cells_of_guarded hBR h s f hrsw
  refine ⟨min a c, min b d, max S U, lt_min ha hc, lt_min hb hd, ?_⟩
  intro r R hr hR φ
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
  obtain ⟨D, L, hl, ht⟩ := h₂ r R hr₁ hR φ
  obtain ⟨G, M, hm, hu⟩ := h₃ r R hr₂ hR φ
  exact ⟨⟨D, L, hl, fun x hx => (ht x hx).weaken (min_le_left _ _) (min_le_left _ _)⟩,
    ⟨G, M, hm, fun x hx hy => (hu x hx hy).weaken (min_le_right _ _) (min_le_right _ _)⟩⟩

/-- Reduced implication. The two boundary exponents and annular gluing
require no construction beyond the guarded landing input. -/
theorem theorem_1_1_of_guarded_and_mass (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T halfParam)
    (hg : Annular.GuardedData T) (hm : FiveQuad.Mass T) :
    Theorem_1_1_Statement T :=
  theorem_1_1_of_three_constructions T hBR hReimer (hg.long hBR) hm (hg.cells hBR)

end PercolationRSW
