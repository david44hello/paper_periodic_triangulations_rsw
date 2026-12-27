-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PlanarCrossings

@[expose] public section

/-!
# Transverse crossings of a half-annulus

The end edges may overhang the boundary line. All internal vertices
are in the open half-plane.
-/

namespace PercolationRSW.Annular

noncomputable def frame (φ : ℝ) (x z : ℂ) := Complex.exp (-(φ * Complex.I)) * (z - x)

def Barrier (T : PeriodicTriangulation) (φ : ℝ) (x : ℂ) (c : Bool)
    (r : ℝ) (ω : T.V → Bool) (l : List T.V) : Prop :=
  ∃ hlen : 3 ≤ l.length, IsVertexWalk T.G l ∧
    (∀ v ∈ l, ω v = c ∧ (104/100 : ℝ) * r ≤ ‖T.pos v - x‖ ∧
      ‖T.pos v - x‖ ≤ (196/100 : ℝ) * r) ∧
    (∀ i : ℕ, 0 < i → ∀ hi : i + 1 < l.length, T.pos l[i] ∈ rotHalfPlane φ) ∧
    (frame φ x (T.pos l[0])).re < 0 ∧ (frame φ x (T.pos l[0])).im ≤ 0 ∧
    0 < (frame φ x (T.pos l[l.length - 1])).re ∧
    (frame φ x (T.pos l[l.length - 1])).im ≤ 0

def barrierEvent (T : PeriodicTriangulation) (φ : ℝ) (x : ℂ) (c : Bool) (r : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ l, Barrier T φ x c r ω l}

end PercolationRSW.Annular
