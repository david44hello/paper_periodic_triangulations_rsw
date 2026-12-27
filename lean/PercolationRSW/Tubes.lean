-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RadialArm

@[expose] public section

/-! # A chain of small disks and the landing conditions at its ends -/

namespace PercolationRSW.RadialArm

/-- The centers walk by steps of at most s. Each closed disk of radius
5s about a center is inside the prescribed region. -/
def Chain (U : Set ℂ) (x : ℂ) (r R s : ℝ) (N : ℕ) : Prop :=
  ∃ f : ℕ → ℂ, ‖f 0 - x‖ + 5 * s < r ∧ R + 5 * s ≤ ‖f N - x‖ ∧
    (∀ i < N, ‖f (i+1) - f i‖ ≤ s) ∧
    ∀ i ≤ N, ∀ z : ℂ, ‖z - f i‖ ≤ 5 * s → z ∈ U

/-- Only sites used as endpoints must lie in the specified angular windows. -/
def Tubes {j : ℕ} (H : Set ℂ) (angle : ℂ → ℝ) (x : ℂ)
    (r R s : ℝ) (N : ℕ) (I J : Fin j → AngleArc) : Prop :=
  ∃ U : Fin j → Set ℂ, Pairwise (fun i k => Disjoint (U i) (U k)) ∧
    (∀ i, Chain (U i) x r R s N) ∧
    ∀ i z, z ∈ U i → z ∈ H ∧
      (‖z - x‖ < r → (I i).lo ≤ angle z ∧ angle z ≤ (I i).hi) ∧
      (R ≤ ‖z - x‖ → (J i).lo ≤ angle z ∧ angle z ≤ (J i).hi)

end PercolationRSW.RadialArm
