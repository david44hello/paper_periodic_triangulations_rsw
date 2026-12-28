-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.MainStatements

@[expose] public section

/-!
# Extending arms at either end of an annulus

Proposition 2.16(2) compares each single extension with the original
annulus. The statement extends both ends together. Splitting at
the original radii via upper quasi-multiplicativity recovers the separate
comparisons without trimming paths ordered by their outer endpoints.
-/

namespace PercolationRSW

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

namespace OneEndBounds

variable {μ : Measure Ω} {A : ℝ → ℝ → Set Ω} {a B c C s r R : ℝ}

theorem mono (h : OneEndBounds μ A a B r R) (hl : c ≤ a) (hu : B ≤ C) :
    OneEndBounds μ A c C r R := by
  have lo := mul_le_mul_of_nonneg_right hl (measureReal_nonneg (μ := μ) (s := A r R))
  have hi := mul_le_mul_of_nonneg_right hu (measureReal_nonneg (μ := μ) (s := A r R))
  exact ⟨⟨lo.trans h.1.1, h.1.2.trans hi⟩, ⟨lo.trans h.2.1, h.2.2.trans hi⟩⟩

/-- Direct comparison of the two extended annuli, including the case
of a vanishing arm probability. -/
theorem compare (h : OneEndBounds μ A c C r R) (hc : 0 < c) (hcC : c ≤ C) :
    c / C * μ.real (A (r / 2) R) ≤ μ.real (A r (2 * R)) ∧
    μ.real (A r (2 * R)) ≤ C / c * μ.real (A (r / 2) R) := by
  have hC := hc.trans_le hcC
  have step {x y : ℝ} (hx : x ≤ C * μ.real (A r R)) (hy : c * μ.real (A r R) ≤ y) :
      c * x ≤ C * y := by
    calc
      _ ≤ c * (C * μ.real (A r R)) := mul_le_mul_of_nonneg_left hx hc.le
      _ = C * (c * μ.real (A r R)) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hC.le
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
    exact step h.2.2 h.1.1
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
    exact step h.1.2 h.2.1

/-- Splitting the double extension at `r` or `R` gives the lower bounds.
Splitting each single extension gives the upper bounds. All four products
lie within the cutoff `2 * R`, and only the positive constant `B` is divided out. -/
theorem of_simultaneous [IsProbabilityMeasure μ] (hB : 0 < B) (hs : 0 ≤ s)
    (hr : 2 * s ≤ r) (hR : 2 * r ≤ R)
    (he : a * μ.real (A r R) ≤ μ.real (A (r / 2) (2 * R)))
    (hq : ∀ u v w : ℝ, s ≤ u → 2 * u ≤ v → 2 * v ≤ w → w ≤ 2 * R →
      μ.real (A u w) ≤ B * μ.real (A u v) * μ.real (A v w)) :
    OneEndBounds μ A (a / B) B r R := by
  have prob (u v : ℝ) : μ.real (A u v) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have inner (w : ℝ) (hw : 2 * r ≤ w) (hw' : w ≤ 2 * R) :
      μ.real (A (r / 2) w) ≤ B * μ.real (A r w) := by
    refine (hq (r / 2) r w (by linarith) (by linarith) hw hw').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB.le (prob _ _))
      measureReal_nonneg
  have outer (u : ℝ) (hu : s ≤ u) (hu' : 2 * u ≤ R) :
      μ.real (A u (2 * R)) ≤ B * μ.real (A u R) := by
    refine (hq u R (2 * R) hu hu' le_rfl le_rfl).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg hB.le measureReal_nonneg) (prob _ _)
  have lower {q : ℝ} (h : μ.real (A (r / 2) (2 * R)) ≤ B * q) :
      a / B * μ.real (A r R) ≤ q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm q]
    exact he.trans h
  exact ⟨⟨lower (inner _ (by linarith) le_rfl), outer r (by linarith) hR⟩,
    ⟨lower (outer _ (by linarith) (by linarith)), inner R hR (by linarith)⟩⟩

end OneEndBounds

private theorem extension_width {j : ℕ} (hj : 0 < j) :
    0 < 1 / (8 * (j : ℝ)) ∧ 1 / (8 * (j : ℝ)) < 1 / (4 * (j : ℝ)) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

/- Minimize the lower factor and maximize the upper factor and threshold
over the finite set of words. No extrema over centers or angles are needed. -/
private theorem extension_constants {j : ℕ} {m : ℝ} {a B s : (Fin j → Bool) → ℝ}
    (ha : ∀ w, 0 < a w) (hab : ∀ w, a w ≤ B w) (hs : ∀ w, m ≤ s w) :
    ∃ c C r₀ : ℝ, 0 < c ∧ c ≤ C ∧ m ≤ r₀ ∧
      ∀ w, c ≤ a w / B w ∧ B w ≤ C ∧ s w ≤ r₀ := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun w => a w / B w) Finset.univ_nonempty
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image B Finset.univ_nonempty
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image s Finset.univ_nonempty
  have hB := (ha i).trans_le (hab i)
  refine ⟨a i / B i, max 1 (B k), s l, div_pos (ha i) hB, ?_, hs l, ?_⟩
  · exact ((div_le_one hB).mpr (hab i)).trans (le_max_left _ _)
  · intro w
    exact ⟨hi w (Finset.mem_univ _), (hk w (Finset.mem_univ _)).trans (le_max_right _ _),
      hl w (Finset.mem_univ _)⟩

/-- Recover the two single extensions from the critical arm statement. -/
theorem separate_extensions {T : PeriodicTriangulation} (h : CriticalArmSepQMStatement T) :
    SeparateExtensions T := by
  intro j hj
  obtain ⟨hη, hηj⟩ := extension_width hj
  choose a B s _ ha hab hs _ _ he hq _ hh using fun w => h hj w _ _ hη hηj hη hηj
  obtain ⟨c, C, r₀, hc, hcC, h₀, hw⟩ := extension_constants ha hab hs
  refine ⟨c, C, r₀, hc, hcC, h₀, ?_⟩
  intro word r R hr hR
  obtain ⟨hl, hu, hw₀⟩ := hw word
  have hB := (ha word).trans_le (hab word)
  have hs₀ : 0 ≤ s word := zero_le_one.trans ((max_le_iff.mp (hs word)).1)
  have hr' : 2 * s word ≤ r := by linarith only [hr, hw₀]
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  constructor
  · intro x
    refine OneEndBounds.mono ?_ hl hu
    refine OneEndBounds.of_simultaneous hB hs₀ hr' hR (he word x r R hr' hR).1 ?_
    exact fun u v w hu hv hw _ => (hq word x u v w hu hv hw).2
  · intro φ t
    obtain ⟨_, he', hq', _⟩ := hh word φ t
    refine OneEndBounds.mono ?_ hl hu
    refine OneEndBounds.of_simultaneous hB hs₀ hr' hR (he' r R hr' hR).1 ?_
    exact fun u v w hu hv hw _ => (hq' u v w hu hv hw).2

/-- Finite-cutoff version of Proposition 2.16(2). The same constants work
for all words of length `j`, parameters and cutoffs with the given RSW profile. -/
def UniformSeparateExtensions (T : PeriodicTriangulation) : Prop :=
  ∀ (rStar : ℝ) (cRSW : ℝ → ℝ), 10 * (T.dMax + T.dLambda) ≤ rStar →
    (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) →
    ∀ {j : ℕ}, 0 < j → ∃ c C r₀ : ℝ, 0 < c ∧ c ≤ C ∧ max 1 rStar ≤ r₀ ∧
      ∀ (word : Fin j → Bool) (p : unitInterval) (L₀ : ℝ),
        HasUniformEuclideanRSW T p rStar L₀ cRSW →
        ∀ r R : ℝ, 2 * r₀ ≤ r → 2 * r ≤ R → 2 * R ≤ L₀ →
          (∀ x : ℂ, OneEndBounds (T.percMeasure p) (armEvent T word x) c C r R) ∧
          ∀ φ t : ℝ,
            let x := Complex.exp (φ * Complex.I) * (t : ℂ)
            OneEndBounds (T.percMeasure p) (halfPlaneArmEvent T φ word x) c C r R

/-- Each product used to separate the extensions has outer radius at most `2 * R`. -/
theorem uniform_separate_extensions {T : PeriodicTriangulation} (h : ArmSepQMStatement T) :
    UniformSeparateExtensions T := by
  intro rStar cRSW hStar hRSW j hj
  obtain ⟨hη, hηj⟩ := extension_width hj
  choose a B s _ ha hab hs _ hfull using
    fun w => h rStar cRSW hStar hRSW hj w _ _ hη hηj hη hηj
  obtain ⟨c, C, r₀, hc, hcC, h₀, hw⟩ := extension_constants ha hab hs
  refine ⟨c, C, r₀, hc, hcC, h₀, ?_⟩
  intro word p L₀ hL r R hr hR hcut
  obtain ⟨hl, hu, hw₀⟩ := hw word
  have hB := (ha word).trans_le (hab word)
  have hs₀ : 0 ≤ s word := zero_le_one.trans ((max_le_iff.mp (hs word)).1)
  have hr' : 2 * s word ≤ r := by linarith only [hr, hw₀]
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  obtain ⟨_, he, hq, _, hh⟩ := hfull word p L₀ hL
  constructor
  · intro x
    refine OneEndBounds.mono ?_ hl hu
    refine OneEndBounds.of_simultaneous hB hs₀ hr' hR (he x r R hr' hR hcut).1 ?_
    exact fun u v w hu hv hw hw' => (hq x u v w hu hv hw (hw'.trans hcut)).2
  · intro φ t
    obtain ⟨_, he', hq', _⟩ := hh φ t
    refine OneEndBounds.mono ?_ hl hu
    refine OneEndBounds.of_simultaneous hB hs₀ hr' hR (he' r R hr' hR hcut).1 ?_
    exact fun u v w hu hv hw hw' => (hq' u v w hu hv hw (hw'.trans hcut)).2

end PercolationRSW
