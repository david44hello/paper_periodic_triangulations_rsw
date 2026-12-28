-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LooseCover
public import Mathlib.Analysis.Real.Pi.Bounds
public import PercolationRSW.ArmRecoding

@[expose] public section

/-! # Angular windows and local tests for a four-arm landing -/

namespace PercolationRSW.Garban.Grid.Ports

open PeriodicTriangulation

noncomputable section

def angle (i : Fin 4) : ℝ := i.val * (Real.pi / 2)

def near (i : Fin 4) (a : ℝ) : Prop := angle i ≤ a ∧ a ≤ angle i + 1/1024

def point (x : ℂ) (R a : ℝ) := x + Complex.exp (a * Complex.I) * ((R/8 : ℝ) : ℂ)

/-- A fixed angular interval near each coordinate ray. -/
def arcs (i : Fin 4) : AngleArc :=
  ⟨angle i, angle i + 1/1024, by unfold angle; positivity,
    by
      have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
      unfold angle
      linarith [mul_le_mul_of_nonneg_right hi Real.pi_pos.le, Real.pi_gt_three],
    by linarith⟩

def isolated (T : PeriodicTriangulation) (x : ℂ) (r R s : ℝ) (α : Fin 4 → ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ l : Fin 4 → List T.V,
    (∀ i, IsArmIn T Set.univ (word4Alt i) x (r/8) (R/8) ω (l i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
    (∀ i, ∀ v ∈ (l i).getLast?, ‖T.pos v - point x R (α i)‖ < s) ∧
    ∀ i k, word4Alt i ≠ word4Alt k → ∀ v ∈ l i, 2*s ≤ ‖T.pos v - point x R (α k)‖}

/-- One path ends near the port. An opposite path comes close but
ends far away. Both originate near the center. -/
def conflict (T : PeriodicTriangulation) (x : ℂ) (r R s a : ℝ) (c : Bool) :
    Set (T.V → Bool) :=
  {ω | ∃ l k : List T.V,
    IsArmIn T Set.univ c x (r/8) (R/8) ω l ∧
    IsArmIn T Set.univ (!c) x (r/8) (R/8) ω k ∧
    (∀ v ∈ l, v ∉ k) ∧
    (∀ v ∈ l.getLast?, ‖T.pos v - point x R a‖ < s) ∧
    (∀ v ∈ k.getLast?, R/16 ≤ ‖T.pos v - point x R a‖) ∧
    ∃ v ∈ k, ‖T.pos v - point x R a‖ < 2*s}

end
end PercolationRSW.Garban.Grid.Ports
