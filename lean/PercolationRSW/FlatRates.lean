-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatMarks
public import PercolationRSW.FlatTail

@[expose] public section

/-!
# Uniform constants for a flat sweep

The overflow cutoff fixes the number of guard tests. After choosing the
annular count we may decrease the guard parameter to meet a geometric
constraint, at the cost of raising only the lower scale threshold.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open MeasureTheory PeriodicTriangulation GuardAnnuli

variable {f : ℝ → ℝ} {s L M η δ h bound : ℝ} {l : ℕ}

/-- A prescribed upper bound on the guard parameter is compatible with
the full probability budget. The threshold is uniform in the model. -/
theorem choose_guard_scales (m : ℕ) (hδ : 0 < δ) (hb : 0 < bound)
    (hf : 0 < f 54 ∧ f 54 ≤ 1/2) :
    ∃ (l : ℕ) (η : ℝ), 0 < l ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧ η ≤ bound ∧
      0 ≤ (1 - f 54 ^ 4)^l ∧ δ/4 + (3 * m + 8) * (1 - f 54 ^ 4)^l ≤ δ ∧
      ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
        ∀ {M L : ℝ}, r₀ ≤ M → M ≤ L → Scales s L η M l := by
  have hd : 0 < min δ 1 := lt_min hδ zero_lt_one
  obtain ⟨a, l, ha, hau, hs, hcost⟩ := choose_scales m hd hf
  have hl : 0 < l := by
    by_contra! hz
    rw [show l = 0 by omega, pow_zero, mul_one] at hcost
    linarith [min_le_right δ (1 : ℝ), Nat.cast_nonneg (α := ℝ) m]
  let η := min a bound
  have hη : 0 < η := lt_min ha hb
  have hle : η ≤ a := min_le_left _ _
  have hq : 0 ≤ 1 - f 54 ^ 4 :=
    sub_nonneg.mpr ((pow_le_pow_left₀ hf.1.le hf.2 4).trans (by norm_num))
  refine ⟨l, η, hl, hη, hle.trans_lt hau, min_le_right _ _, pow_nonneg hq _,
    by linarith [min_le_left δ (1 : ℝ)], fun s => ?_⟩
  refine ⟨max 1 (max 1 (20*s) / η), le_max_left _ _, ?_⟩
  intro M L hM hL
  have hsize : max 1 (20*s) ≤ η*M := by
    rw [mul_comm η M]
    exact (div_le_iff₀ hη).mp (max_le_iff.mp hM).2
  have hpos : 0 ≤ M := zero_le_one.trans (max_le_iff.mp hM).1
  have sc := hs (hsize.trans (mul_le_mul_of_nonneg_right hle hpos)) hL
  exact ⟨hη, hle.trans_lt hau, hsize, hL,
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη.le hle (by norm_num : (0 : ℝ) ≤ 1/32))
      (by positivity : 0 ≤ 8 * (4 : ℝ)^l)).trans sc.count⟩

/-- Both circuits at a fixed center can be tested inside a single ball. -/
theorem corners_ball_dep (sc : Scales s L η M l) (T : PeriodicTriangulation) (x : ℂ) :
    DependsOnFinset (corners T x η M) (T.ballVertsFinset x (2 * rad η M (1/16))) := by
  have dep {a u : ℝ} {c : Bool} (hu : 1/16 ≤ u) :
      DependsOnFinset (band T c x a (rad η M u)) (T.ballVertsFinset x (2 * rad η M (1/16))) := by
    intro σ τ he
    refine band_dep σ τ (fun v hv => he v ?_)
    obtain ⟨hb, _, hr⟩ := Finset.mem_filter.mp hv
    obtain ⟨w, hw⟩ := Square.incident_of_ball hb
    exact T.mem_ballVertsFinset_of_adj _ _ hw (by linarith [sc.rad_mono hu, sc.rad_pos u])
  intro σ τ he
  exact and_congr (dep (by norm_num : (1/16 : ℝ) ≤ 3/32) σ τ he) (dep le_rfl σ τ he)

/-- The support of the joint test stays in the union of the same balls.
No separation of the centers is required. -/
theorem centers_local (sc : Scales s L η M l) (T : PeriodicTriangulation)
    {ι : Type*} [Fintype ι] (Z : ι → ℂ) :
    ∃ S, DependsOnFinset (⋂ i, corners T (Z i) η M) S ∧
      ∀ v ∈ S, ∃ i, ‖T.pos v - Z i‖ ≤ 2 * rad η M (1/16) := by
  classical
  refine ⟨Finset.univ.biUnion (fun i => T.ballVertsFinset (Z i) (2 * rad η M (1/16))), ?_, ?_⟩
  · intro σ τ he
    simp only [Set.mem_iInter]
    exact forall_congr' fun i => corners_ball_dep sc T (Z i) σ τ
      (fun v hv => he v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  · intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- The same parameters work for any four prescribed points, with a
single failure budget for the whole set. This test only needs RSW. -/
theorem uniform_corners (hδ : 0 < δ) (hb : 0 < bound) (hf : 0 < f 54 ∧ f 54 ≤ 1/2) :
    ∃ (l : ℕ) (η : ℝ), 0 < l ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧ η ≤ bound ∧
      ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
        ∀ {T : PeriodicTriangulation} {p : unitInterval} {M L : ℝ},
          HasUniformEuclideanRSW T p s L f → r₀ ≤ M → M ≤ L →
          Scales s L η M l ∧
          (∀ x : ℂ, (T.percMeasure p).real (corners T x η M)ᶜ ≤ δ ∧
            DependsOnFinset (corners T x η M) (T.ballVertsFinset x (2 * rad η M (1/16)))) ∧
          ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 4 → ∀ Z : ι → ℂ,
            (T.percMeasure p).real (⋂ i, corners T (Z i) η M)ᶜ ≤ δ := by
  obtain ⟨l, η, hl, hη, hu, hle, hq, hcost, hs⟩ := choose_guard_scales 0 hδ hb hf
  norm_num at hcost
  refine ⟨l, η, hl, hη, hu, hle, fun s => ?_⟩
  obtain ⟨r₀, hr, hsc⟩ := hs s
  refine ⟨r₀, hr, ?_⟩
  intro T p M L hR hM hL
  have sc := hsc hM hL
  refine ⟨sc, fun x => ⟨(prob_corners_compl sc hR x).trans (by linarith),
    corners_ball_dep sc T x⟩, ?_⟩
  intro ι inst hi Z
  have hi' : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hi
  exact (prob_centers sc hR Z).trans
    ((mul_le_mul_of_nonneg_right hi' (mul_nonneg (by norm_num) hq)).trans (by linarith))

/-- Choose both cutoffs before the base scale. At every admissible
radius the guard bands fit in the stipulated minimum strip depth, and
the rectangle of aspect ratio `2/h` has short side at least `s`. -/
theorem choose_trial_scales (hh : 0 < h) (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < f a ∧ f a ≤ 1/2) :
    ∃ (m l : ℕ) (η : ℝ), 0 < m ∧ 0 < l ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      η^(1/16 : ℝ) ≤ h/100 ∧
      2 * (1 - f (2/h)) ^ ((m+1)/2) + (3 * m + 4) * (1 - f 54 ^ 4)^l ≤ δ ∧
      ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
        ∀ {M L : ℝ}, r₀ ≤ M → M ≤ L →
          Scales s L η M l ∧ 20 * rad η M (1/16) ≤ 4*h*M ∧ s ≤ h*M := by
  obtain ⟨hp, hu⟩ := hf (2/h) (by positivity)
  obtain ⟨m, hm, ht⟩ := ReimerArms.exists_cutoff hp (by linarith) hδ
  obtain ⟨l, η, hl, hη, hsmall, hle, hq, hcost, hs⟩ :=
    choose_guard_scales m hδ (by positivity : 0 < (h/100)^(16 : ℝ)) (hf 54 (by norm_num))
  have hfit := Real.rpow_le_rpow hη.le hle (by norm_num : (0 : ℝ) ≤ 1/16)
  rw [← Real.rpow_mul (by positivity : 0 ≤ h/100),
    show (16 : ℝ) * (1/16) = 1 by norm_num, Real.rpow_one] at hfit
  refine ⟨m, l, η, hm, hl, hη, hsmall, hfit, by linarith [ht m le_rfl], fun s => ?_⟩
  obtain ⟨r₀, hr, hsc⟩ := hs s
  refine ⟨r₀, hr, ?_⟩
  intro M L hM hL
  have sc := hsc hM hL
  have hb : rad η M (1/16) ≤ h/100 * M := mul_le_mul_of_nonneg_right hfit sc.M_pos.le
  have hr := sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1)
  rw [show rad η M 1 = η*M by rw [rad, Real.rpow_one]] at hr
  have hpos := sc.rad_pos (1/16)
  exact ⟨sc, by linarith, by linarith [(max_le_iff.mp sc.size).2]⟩

/-- One choice works for every triangulation with this RSW profile,
every sufficiently large flat strip and every crossing catalogue. -/
theorem uniform_trial (hh : 0 < h) (hsmall : h ≤ 1/100) (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < f a ∧ f a ≤ 1/2) :
    ∃ (m l : ℕ) (η : ℝ), 0 < m ∧ 0 < l ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      η^(1/16 : ℝ) ≤ h/100 ∧
      ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
        ∀ {T : PeriodicTriangulation} {p : unitInterval} {L : ℝ} (D : Strip T),
          HasUniformEuclideanRSW T p s L f → ReimerInequality T p →
          4*h*D.M ≤ D.b - D.a → r₀ ≤ D.M → 2*D.M ≤ L →
          Scales s L η D.M l ∧ 20 * rad η D.M (1/16) ≤ D.b - D.a ∧
          s ≤ h*D.M ∧ 100*T.dMax ≤ η*D.M ∧
          ∀ K : D.Catalogue, (T.percMeasure p).real (K.good m η)ᶜ ≤ δ := by
  obtain ⟨m, l, η, hm, hl, hη, hu, hfit, hcost, hs⟩ := choose_trial_scales hh hδ hf
  refine ⟨m, l, η, hm, hl, hη, hu, hfit, fun s => ?_⟩
  obtain ⟨r₀, hr, hsc⟩ := hs s
  refine ⟨r₀, hr, ?_⟩
  intro T p L D hR hReimer hw hM hL
  obtain ⟨sc, hgap, hbase⟩ := hsc hM (show D.M ≤ L by linarith [D.pos])
  refine ⟨sc, hgap.trans hw, hbase, by linarith [(sc.mesh hR).1, T.dMax_pos], fun K => ?_⟩
  have ht := K.overflow_le hReimer hR hh hsmall hw hbase hL m
  exact (K.prob_good_compl sc hR m).trans ((add_le_add_left ht _).trans hcost)

end PercolationRSW.ArmSweep.Flat
