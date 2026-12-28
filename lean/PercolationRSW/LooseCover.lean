-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FourArmGrid

@[expose] public section

/-!
# Unordered flat-side tests with an independent corner radius

The corner radius t r is fixed first. Then choose the annular thickness
δ much smaller. This allows an unordered three-arm upper bound with any
power strictly greater than one.
-/

namespace PercolationRSW.Garban.Grid

noncomputable section

def Side.loose (s : Side) (T : PeriodicTriangulation) (c : Bool) (a b : ℝ) :=
  shiftConfig T s.shift ⁻¹' unorderedArmEvent T (rotHalfPlane s.φ) (sideWord c) s.base a b

def LocalCoverLoose (T : PeriodicTriangulation) (x : ℂ) (c : Bool) (r δ N t : ℝ)
    (E : Set (T.V → Bool)) : Prop :=
  ∃ (z : Fin 4 → ℂ) (m : ℕ) (s : Fin m → Side),
    (∀ k, ‖z k - x‖ ≤ r) ∧ (m : ℝ) * δ ≤ N ∧
    (∀ k, ‖(s k).anchor T - x‖ ≤ r) ∧
    E ⊆ (⋃ k, armEvent T (fun _ : Fin 1 => c) (z k) (2 * t * r) (r / 4)) ∪
        (⋃ k, (s k).loose T c (3 * δ * r) (t * r / 2))

def FlatCoverLoose (T : PeriodicTriangulation) (D U K L B : Finset T.V) (x : ℂ)
    (c : Bool) (r δ N t : ℝ) (E : Set (T.V → Bool)) : Prop :=
  ∃ (z : Fin 4 → ℂ) (m : ℕ) (s : Fin m → Side),
    (∀ k, ‖z k - x‖ ≤ r) ∧ (m : ℝ) * δ ≤ N ∧
    (∀ k, ‖(s k).anchor T - x‖ ≤ r) ∧
    ∀ η ∈ E, ∀ A, A = L ∨ A = B → ∀ v, Blocked T D U K A (view (T := T) c η) v →
      (∀ k, t * r < ‖T.pos v - z k‖) →
      η ∈ ⋃ k, (s k).loose T c (3 * δ * r) (t * r / 2)

end
end PercolationRSW.Garban.Grid
