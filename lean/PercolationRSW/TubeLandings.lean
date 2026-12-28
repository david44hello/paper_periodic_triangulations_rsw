-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.TubeCrossings

@[expose] public section

/-!
# Landing in different windows at the two ends

Disjoint chains give independent radial events. Only the two actual
endpoints are tested against the windows, so turning inside the annulus
is allowed.
-/

namespace PercolationRSW.RadialArm

open MeasureTheory ArmSeparation

variable {T : PeriodicTriangulation} {x : ℂ} {r R s rStar L₀ : ℝ}
  {j N : ℕ} {H : Set ℂ} {angle : ℂ → ℝ} {I J : Fin j → AngleArc}
  {p : unitInterval} {profile : ℝ → ℝ} {φ : ℝ}

def landed (T : PeriodicTriangulation) (H : Set ℂ) (angle : ℂ → ℝ) (x : ℂ)
    (r R : ℝ) (word : Fin j → Bool) (I J : Fin j → AngleArc) : Event T :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T H (word i) x r R ω (arms i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) ∧
    (∀ i, ∀ v ∈ (arms i).head?, (I i).lo ≤ angle (T.pos v) ∧ angle (T.pos v) ≤ (I i).hi) ∧
    (∀ i, ∀ v ∈ (arms i).getLast?, (J i).lo ≤ angle (T.pos v) ∧ angle (T.pos v) ≤ (J i).hi)}

private theorem landed_of_paths {U : Fin j → Set ℂ} {word : Fin j → Bool}
    (hd : Pairwise (fun i k => Disjoint (U i) (U k)))
    (hu : ∀ i z, z ∈ U i → z ∈ H ∧
      (‖z - x‖ < r → (I i).lo ≤ angle z ∧ angle z ≤ (I i).hi) ∧
      (R ≤ ‖z - x‖ → (J i).lo ≤ angle z ∧ angle z ≤ (J i).hi)) :
    (⋂ i, event T (U i) (word i) x r R) ⊆ landed T H angle x r R word I J := by
  intro ω h
  have path (i : Fin j) := Set.mem_iInter.mp h i
  unfold event at path
  simp only [Set.mem_ofPred_eq] at path
  choose a ha hi ho using path
  have hm (i) (v) (hv : v ∈ a i) := (ha i).choose_spec.2.2.1 v hv
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hl, hn, hw, hc, hint, hs, he⟩ := ha i
    exact ⟨hl, hn, hw, fun v hv => ⟨(hc v hv).1, (hu i _ (hc v hv).2).1⟩, hint, hs, he⟩
  · exact fun i k hik v hv hv' => Set.disjoint_left.mp (hd hik) (hm i v hv).2 (hm k v hv').2
  · exact fun i v hv => (hu i _ (hm i _ (List.mem_of_mem_head? hv)).2).2.1 (hi i v hv)
  · exact fun i v hv => (hu i _ (hm i _ (List.mem_of_mem_getLast? hv)).2).2.2 (ho i v hv)

noncomputable def tubeRate (profile : ℝ → ℝ) (N j : ℕ) : ℝ :=
  ((profile 4 * profile 4) ^ (N+1)) ^ j

theorem tubeRate_pos (h : 0 < profile 4) (N j : ℕ) : 0 < tubeRate profile N j :=
  pow_pos (pow_pos (mul_pos h h) _) _

theorem Tubes.corridors (h : Tubes H angle x r R s N I J)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ profile)
    (hrR : r ≤ R) (hs : rStar ≤ s) (hL : 4*s ≤ L₀) (word : Fin j → Bool) :
    ∃ e : Corridors T Set.univ (landed T H angle x r R word I J),
      tubeRate profile N j ≤ (T.percMeasure p).real e.black * (T.percMeasure p).real e.white := by
  obtain ⟨U, hd, hc, hu⟩ := h
  obtain ⟨e, he⟩ := corridors_of_iInter p hrR hd (landed_of_paths (word := word) hd hu)
  refine ⟨e, ?_⟩
  rw [he]
  exact iInter_lower (pow_nonneg (mul_self_nonneg _) _) hrR hd
    (fun i => (hc i).lower_of_rsw hrR hrsw hs hL)

theorem Tubes.lower (h : Tubes H angle x r R s N I J)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ profile)
    (hrR : r ≤ R) (hs : rStar ≤ s) (hL : 4*s ≤ L₀) (word : Fin j → Bool) :
    tubeRate profile N j ≤ (T.percMeasure p).real (landed T H angle x r R word I J) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  obtain ⟨e, he⟩ := h.corridors hrsw hrR hs hL word
  have hp := e.prob p
  rw [probReal_univ, one_mul] at hp
  exact he.trans hp

/-- Supply separation for short annuli using only radius and angle
geometry and the uniform RSW inequality. -/
theorem Tubes.separation (h : Tubes H angle x r R s N I J)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ profile)
    (hrR : r ≤ R) (hs : rStar ≤ s) (hL : 4*s ≤ L₀) (word : Fin j → Bool) (E : Event T) :
    tubeRate profile N j * (T.percMeasure p).real E ≤
      (T.percMeasure p).real (landed T H angle x r R word I J) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have ht := tubeRate_pos (hrsw.2.1 4 (by norm_num)).1 N j
  exact (mul_le_of_le_one_right ht.le
    ((measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ)).trans
      (h.lower hrsw hrR hs hL word)

end PercolationRSW.RadialArm
