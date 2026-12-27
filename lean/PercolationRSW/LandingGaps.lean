-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmSeparationInduction
public import PercolationRSW.ArmGluing

@[expose] public section

/-!
# Joining two annuli with landing corridors

A short piece uses corridors directly. For a long piece the probability
cost of reaching the central paths is paid before the final corridors.
Either two successive passes or a synchronized trial can supply it. Two pieces need
only have disjoint supports at their prepared ends. The bridge uses local
monotonicity, which permits both colors in the original event.

All the construction data in this module are hypotheses. In particular the
separation trials and the final geometric glue must be supplied in each domain.
-/

namespace PercolationRSW.Annular

open MeasureTheory
open ArmSeparation (Costs Corridors LongData Window)

noncomputable section

variable {T : PeriodicTriangulation} {x : ℂ} {p : unitInterval}
  {r R m s : ℝ} {A : Family T} {E F : Event T}

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)

structure Parameters where
  outward : Costs
  inward : Costs
  outerCount : ℕ
  innerCount : ℕ
  mass : ℝ
  pos : 0 < mass

namespace Parameters

def rate (θ : Parameters) : ℝ :=
  ArmSeparation.factor θ.outward θ.inward θ.outerCount θ.innerCount θ.mass

theorem rate_pos (θ : Parameters) : 0 < θ.rate :=
  ArmSeparation.factor_pos _ _ _ _ θ.pos

def cost (θ : Parameters) : ℝ := max 1 (θ.rate * θ.rate * θ.mass)⁻¹

theorem one_le_cost (θ : Parameters) : 1 ≤ θ.cost := le_max_left _ _

theorem cost_pos (θ : Parameters) : 0 < θ.cost := zero_lt_one.trans_le θ.one_le_cost

end Parameters

/-- Cost of the central event before paying for the final corridors.
This quantity is independent of the width of the annulus. -/
def Parameters.loss (θ : Parameters) : ℝ :=
  max 1 (θ.outward.bound θ.outerCount * θ.inward.bound θ.innerCount)

theorem Parameters.loss_pos (θ : Parameters) : 0 < θ.loss :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The common output of the two ways of separating arms. A proof of
the probability comparison and actual terminal corridors are both needed. -/
structure CentralRoute (p : unitInterval) (θ : Parameters) (E F : Event T) where
  middle : Event T
  paid : (T.percMeasure p).real E ≤ θ.loss * (T.percMeasure p).real middle
  finish : Corridors T middle F
  mass : θ.mass ≤ (T.percMeasure p).real finish.black * (T.percMeasure p).real finish.white

variable {θ : Parameters}

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

def CentralRoute.of_passes {k d : ℕ} (hw : Window r R k d)
    (e : LongData T p (Fin θ.outerCount) (Fin θ.innerCount)
        θ.outward θ.inward θ.mass k d E F) : CentralRoute p θ E F := by
  have hd := hw.gap
  have h := ArmSeparation.two_pass e.outPass e.inPass (by positivity) (by omega)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact ⟨e.bothFixed,(measureReal_mono e.cut).trans (h.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)),e.finish,e.mass⟩

theorem CentralRoute.lower (e : CentralRoute p θ E F) : θ.rate * P E ≤ P F := by
  calc
    θ.rate * P E = θ.mass * (P E / θ.loss) := by
      change θ.mass / θ.loss * P E = _
      ring
    _ ≤ θ.mass * P e.middle := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ θ.loss_pos).mpr (by rw [mul_comm]; exact e.paid)) θ.pos.le
    _ ≤ P e.middle * (P e.finish.black * P e.finish.white) := by
      rw [mul_comm θ.mass]
      exact mul_le_mul_of_nonneg_left e.mass measureReal_nonneg
    _ ≤ _ := e.finish.prob p

/-- Local trial data for one piece. The size of each finite list of landing
sequences is fixed independently of the number of scales. -/
structure Landing (p : unitInterval) (θ : Parameters) (r R : ℝ) (E F : Event T) : Prop where
  short : R < 256 * r → ∃ e : Corridors T Set.univ F,
    θ.mass ≤ (T.percMeasure p).real e.black * (T.percMeasure p).real e.white
  long : ∀ k d, Window r R k d → Nonempty (CentralRoute p θ E F)

theorem Landing.lower (h : Landing p θ r R E F) (hr : 1 ≤ r) :
    θ.rate * P E ≤ P F := by
  rcases lt_or_ge R (256*r) with hs|hs
  · obtain ⟨e,he⟩ := h.short hs
    exact CentralRoute.lower (θ := θ) ⟨Set.univ,
      (measureReal_mono (Set.subset_univ E)).trans
        (le_mul_of_one_le_left measureReal_nonneg (le_max_left _ _)),e,he⟩
  obtain ⟨k,d,hw⟩ := ArmSeparation.exists_window hr hs
  obtain ⟨e⟩ := h.long k d hw
  exact e.lower

/-- Data at one cut. Inactive blocks may use the certain event. The
independence is required only of the two prepared landing events. -/
structure Gap (p : unitInterval) (θ : Parameters) (x : ℂ) (A : Family T)
    (r R m : ℝ) where
  left : Event T
  right : Event T
  U : Finset T.V
  V : Finset T.V
  disjoint : Disjoint U V
  left_dep : DependsOnFinset left U
  right_dep : DependsOnFinset right V
  inner : Landing p θ r (m / 2) (block x A r (m / 2)) left
  outer : Landing p θ (4 * m) R (block x A (4 * m) R) right
  bridge : Corridors T (left ∩ right) (A r R)
  mass : θ.mass ≤ (T.percMeasure p).real bridge.black * (T.percMeasure p).real bridge.white

theorem Gap.bound (g : Gap p θ x A r R m) (hr : 1 ≤ r) (hm : r / 2 ≤ m) :
    P (block x A r (m / 2)) * P (block x A (4 * m) R) ≤ θ.cost * P (A r R) := by
  have h₁ := g.inner.lower hr
  have h₂ := g.outer.lower (by linarith)
  have hp := θ.rate_pos
  have hq := θ.pos
  have hmul := mul_le_mul h₁ h₂ (mul_nonneg hp.le measureReal_nonneg) measureReal_nonneg
  rw [← percMeasure_inter_eq_mul_of_disjoint T p g.disjoint g.left_dep g.right_dep] at hmul
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right 1 (θ.rate * θ.rate * θ.mass)⁻¹) measureReal_nonneg)
  rw [le_inv_mul_iff₀ (by positivity : 0 < θ.rate * θ.rate * θ.mass)]
  refine le_trans ?_ (g.bridge.prob p)
  refine le_trans ?_ (mul_le_mul hmul g.mass hq.le measureReal_nonneg)
  exact le_of_eq (by ring)

theorem join_of_gaps (hs : 1 ≤ s) (hg : ∀ r R m : ℝ, s ≤ r → 2 * r ≤ R →
    r / 2 ≤ m → m ≤ 2 * R → Nonempty (Gap p θ x A r R m)) :
    Join p x A s θ.cost := by
  intro r R m hr hR hm hu
  obtain ⟨g⟩ := hg r R m hr hR hm hu
  exact g.bound (hs.trans hr) hm

end

end PercolationRSW.Annular
