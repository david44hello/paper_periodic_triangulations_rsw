-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.PlanarCrossings

@[expose] public section

namespace PercolationRSW.ColouringCells

variable {T : PeriodicTriangulation} {C : (T.V → Bool) → Set ℂ}

/-- For fixed dimensions, the sites meeting one closed ball determine the
crossing event at every angle. Fixed black faces need no site information. -/
theorem dependsOnFinset (M : ColouringCells T C) (a b : ℝ) :
    ∃ S : Finset T.V, ∀ θ : ℝ, DependsOnFinset (colourCross T C θ a b) S := by
  have hfin := M.site_finite _ (isCompact_closedBall (0 : ℂ) (a / 2 + b / 2))
  refine ⟨hfin.toFinset, ?_⟩
  intro θ ω σ he
  simp only [colourCross, Set.mem_ofPred_eq]
  refine exists_congr fun γ => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun t => and_congr_left fun ht => ?_
  rw [M.black, M.black]
  refine or_congr (exists_congr fun v => and_congr_left fun hv => ?_) Iff.rfl
  have hball : γ t ∈ Metric.closedBall (0 : ℂ) (a / 2 + b / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact rotatedRect_norm_le ht
  rw [he v (hfin.mem_toFinset.mpr ⟨γ t, hball, hv⟩)]

/-- The continuous black crossing event is measurable in the site configuration. -/
theorem measurable (M : ColouringCells T C) (θ a b : ℝ) :
    MeasurableSet (colourCross T C θ a b) := by
  obtain ⟨S, hS⟩ := M.dependsOnFinset a b
  have heq : colourCross T C θ a b =
      S.restrict ⁻¹' {g : S → Bool | extendFalse S g ∈ colourCross T C θ a b} := by
    ext ω
    exact hS θ ω (extendFalse S (S.restrict ω))
      (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [heq]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

end PercolationRSW.ColouringCells
