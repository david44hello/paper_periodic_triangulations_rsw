-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.OuterCharge
public import PercolationRSW.BareGrow

@[expose] public section

/-!
# Synchronized comparison to a single permuted word

The radial growth estimate has one price for all permutations. Grow
the word supplied by each trial, then maximize the probability at the
common radii. This allows the same prior and failure budget as for a
fixed word. In a window with no trials we retain the original word.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open Annular Annular.Turn PeriodicTriangulation
open ArmSeparation (Window)
open PairSchedule (innerRadius outerRadius count)

variable {T : PeriodicTriangulation} {φ ε α h η r R s K C : ℝ} {x : ℂ}
  {j k d : ℕ} {word : Fin j → Bool} {A : Fin j → AngleArc} {half : Bool}

/-- One chart on the original triangulation works for every relabelling. -/
theorem Positioned.chart (pos : Positioned half φ x) (T : PeriodicTriangulation)
    (g : Pattern A α ε) :
    ∃ (H : Set ℂ) (U : Ends j), Chart φ H x α A U ∧
      ∀ (w : Fin j → Bool) (r R : ℝ), target (T.reframe φ x) half w A ε r R =
        bare T H x w U ε r (R/6) := by
  cases half
  · change φ = 0 at pos
    subst φ
    exact ⟨_,_,chart_bulk x g.bulk le_rfl,fun _ _ _ => target_bulk⟩
  · obtain ⟨t,rfl⟩ := (show ∃ t : ℝ, x = Complex.exp (φ * Complex.I) * (t : ℂ) from pos)
    exact ⟨_,_,chart_half φ t g.upper le_rfl,fun _ _ _ => target_half (boundary_point φ t)⟩

/-- The maximizing permutation is chosen once per window. Its value
does not depend on the first successful trial. -/
theorem PermRebox.charge (box : PermRebox T word A ε h η C s)
    (pos : Positioned half φ x) (hC : 0 ≤ C) (hK : 1 ≤ K) (hr : s ≤ r)
    (hw : Window r R k d)
    (grow : ∀ (w : Fin j → Bool) (i : ℕ), 256*(4^i*r) ≤ R/4^i →
      T.critMeasure.real (target (T.reframe φ x) half w A ε (4^i*r) (R/4^i)) ≤
        K^i * T.critMeasure.real (target (T.reframe φ x) half w A ε r R)) :
    ∃ π : Equiv.Perm (Fin j), (count d = 0 → π = 1) ∧
      ∀ i < count d, T.critMeasure.real (atPair (T.reframe φ x) half r R h η word i) ≤
        C * K^i * T.critMeasure.real (target (T.reframe φ x) half (word ∘ π) A ε r R) := by
  classical
  by_cases hz : count d = 0
  · exact ⟨1,fun _ => rfl,fun i hi => by omega⟩
  obtain ⟨π,_,hπ⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin j) =>
      T.critMeasure.real (target (T.reframe φ x) half (word ∘ σ) A ε r R))
    Finset.univ_nonempty
  refine ⟨π,fun h => (hz h).elim,?_⟩
  intro i hi
  have hp := (PairSchedule.window_pos hw).1
  have hd := PairSchedule.radii_gap hw hi
  obtain ⟨ha,_,_⟩ := PairSchedule.radii_bounds hw hi
  have h₁ : innerRadius r i / 32 = 4^i*r := by unfold innerRadius; ring
  have h₂ : 32*outerRadius R i = R/4^i := by unfold outerRadius; ring
  obtain ⟨σ,hσ⟩ := box φ x half _ _ pos (by linarith : s ≤ innerRadius r i) hd
  rw [h₁,h₂] at hσ
  rw [mul_assoc]
  refine hσ.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have gap : 256*(4^i*r) ≤ R/4^i := by rw [← h₁,← h₂]; linarith
  exact (grow (word ∘ σ) i gap).trans (mul_le_mul_of_nonneg_left
    (hπ σ (Finset.mem_univ _)) (pow_nonneg (zero_le_one.trans hK) _))

/-- Choose the growth factor before the trials and pay for the grids
afterwards. No cut condition is needed for this comparison. -/
theorem PermRoutes.compare (route : PermRoutes T word A ε)
    (br : BollobasRiordanLR T) (re : ReimerInequality T halfParam) (g : Pattern A α ε) :
    ∃ s L : ℝ, max 1 (10*(T.dMax+T.dLambda)) ≤ s ∧ 0 < L ∧
      ∀ (φ : ℝ) (x : ℂ) (half : Bool), Positioned half φ x →
      ∀ {r R : ℝ} {k d : ℕ}, s ≤ r → Window r R k d →
        ∃ π : Equiv.Perm (Fin j), (count d = 0 → π = 1) ∧
          T.critMeasure.real (source (T.reframe φ x) half word r R) ≤
            L * T.critMeasure.real (target (T.reframe φ x) half (word ∘ π) A ε r R) := by
  obtain ⟨s,K,_,hK,extend⟩ := bare_grow_iterate br g.pos g.small g.narrow j
  obtain ⟨s₀,_,h₀⟩ := uniform_bare_pair_sum br g.pos (by linarith [g.pos,g.narrow] : 2*ε ≤ α)
  obtain ⟨δ,hδ,h₁⟩ := h₀ j K hK
  obtain ⟨h,η,a,hh,hb,he,hu,hfit,ha,sum⟩ := uniform_first_sum T br re hδ
  obtain ⟨C,b,hC,box⟩ := route h η hh hb he hu hfit
  obtain ⟨L,hL,pay⟩ := h₁ C hC
  refine ⟨max a (max s₀ (max s b)),L,ha.trans (le_max_left _ _),hL,?_⟩
  intro φ x half pos r R k d hr hw
  simp only [max_le_iff] at hr
  obtain ⟨H,U,chart,eq⟩ := pos.chart T g
  obtain ⟨π,hπ,cost⟩ := box.charge pos hC hK hr.2.2.2 hw (by
    intro w i gap
    rw [eq,eq]
    exact extend chart w i r R hr.2.2.1 gap)
  refine ⟨π,hπ,?_⟩
  rw [eq] at cost ⊢
  exact pay chart (word ∘ π) hr.2.1 hw (sum φ x word half hr.1 hw) cost

end PercolationRSW.ArmSweep.Flat
