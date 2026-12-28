-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.QuadRays
public import PercolationRSW.FiveArmSwitch

@[expose] public section

/-! # A single five-arm construction for both estimates

Use the four exits of a quadrilateral of side 4R. Split its right exit
into a lower and an upper interval. The intervals keep the rays apart
even after the small recentering used for the covering argument.
-/

namespace PercolationRSW.FiveQuad

open Garban.Grid Garban.Grid.QuadDisk FiveArmSwitch PeriodicTriangulation

noncomputable section

def domain (T : PeriodicTriangulation) (R : ℝ) : Region T := induced T (disk T (2*R))

def ends (T : PeriodicTriangulation) (R : ℝ) : Fin 5 → Set T.V :=
  ![{v | v ∈ side T (2*R) (east T (2*R)) ∧ |(T.pos v).im + R| ≤ R/8},
    {v | v ∈ side T (2*R) (east T (2*R)) ∧ R/2 ≤ (T.pos v).im},
    ↑(side T (2*R) (Escape T (2*R) 1)),
    ↑(side T (2*R) (west T (2*R))),
    ↑(side T (2*R) (Escape T (2*R) (-1)))]

def zone (T : PeriodicTriangulation) (R : ℝ) : Fin 5 → T.V → Prop :=
  ![fun v => lateral T (2*R) 1 v ∧ |(T.pos v).im + R| ≤ R/4,
    fun v => lateral T (2*R) 1 v ∧ R/4 ≤ (T.pos v).im,
    axial T (2*R) 1, lateral T (2*R) (-1), axial T (2*R) (-1)]

theorem crosses (T : PeriodicTriangulation) {R : ℝ} (hR : 20*T.dMax ≤ R) :
    Crossing (domain T R) (ends T R) := by
  intro a b d e ha hb hd he _ _ _ _ p q _ _ hp hq
  have ha' : a ∈ side T (2*R) (east T (2*R)) := ha.elim (fun h => h.1) (fun h => h.1)
  change b ∈ side T (2*R) (Escape T (2*R) 1) at hb
  change d ∈ side T (2*R) (west T (2*R)) at hd
  change e ∈ side T (2*R) (Escape T (2*R) (-1)) at he
  change ∀ v ∈ p.support, v ∈ disk T (2*R) at hp
  change ∀ v ∈ q.support, v ∈ disk T (2*R) at hq
  change T.G.Walk a d at p
  change T.G.Walk b e at q
  obtain ⟨v, hv, hv'⟩ := paths_meet (by linarith [T.dMax_pos]) hd ha' he hb
    p.reverse q.reverse (fun w hw => hp w (by simp at hw; exact hw))
    (fun w hw => hq w (by simp at hw; exact hw))
  simp at hv hv'
  exact ⟨v, hv, hv'⟩

end
end PercolationRSW.FiveQuad
