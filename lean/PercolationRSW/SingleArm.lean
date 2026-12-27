-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.DomainJoin

@[expose] public section

/-!
# Single-arm separation with arbitrary windows

An arm at either orientation of the boundary is treated using the same
constants as in the full plane. Each end requires one radial crossing
and one transverse path. For long annuli their joint cost is bounded
independently of the number of scales.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation
open RadialArm (event sector halfSector)

noncomputable section

/-- The fixed-length clause of the critical arm statement. -/
def CriticalArmAt (T : PeriodicTriangulation) (j : ℕ) : Prop :=
  ∀ (word : Fin j → Bool) (η₀ η'₀ : ℝ),
    0 < η₀ → η₀ < 1 / (4 * (j : ℝ)) →
    0 < η'₀ → η'₀ < 1 / (4 * (j : ℝ)) →
    ∃ (c₁ C₁ r₀ : ℝ) (C_def : ℕ → ℝ),
      0 < c₁ ∧ c₁ ≤ C₁ ∧ max 1 (10 * (T.dMax + T.dLambda)) ≤ r₀ ∧ (∀ d : ℕ, 0 < C_def d) ∧
      (∀ (x : ℂ) (r R : ℝ) (arcsIn arcsOut : Fin j → AngleArc),
        r₀ ≤ r → 2 * r ≤ R →
        IsSeparatedArcs η₀ arcsIn → IsSeparatedArcs η'₀ arcsOut →
        c₁ * (T.critMeasure).real (armEvent T word x r R) ≤
          (T.critMeasure).real (armEventSeparated T word arcsIn arcsOut x r R)) ∧
      (∀ (x : ℂ) (r R : ℝ),
        2 * r₀ ≤ r → 2 * r ≤ R →
        c₁ * (T.critMeasure).real (armEvent T word x r R) ≤
          (T.critMeasure).real (armEvent T word x (r / 2) (2 * R)) ∧
        (T.critMeasure).real (armEvent T word x (r / 2) (2 * R)) ≤
          C₁ * (T.critMeasure).real (armEvent T word x r R)) ∧
      (∀ (x : ℂ) (r₁ r₂ r₃ : ℝ),
        r₀ ≤ r₁ → 2 * r₁ ≤ r₂ → 2 * r₂ ≤ r₃ →
        c₁ * (T.critMeasure).real (armEvent T word x r₁ r₂) *
             (T.critMeasure).real (armEvent T word x r₂ r₃) ≤
          (T.critMeasure).real (armEvent T word x r₁ r₃) ∧
        (T.critMeasure).real (armEvent T word x r₁ r₃) ≤
          C₁ * (T.critMeasure).real (armEvent T word x r₁ r₂) *
               (T.critMeasure).real (armEvent T word x r₂ r₃)) ∧
      (∀ (d : ℕ) (x : ℂ) (r R : ℝ),
        r₀ ≤ r → 2 * r ≤ R →
        (T.critMeasure).real (armEventWithDefects T word d x r R) ≤
          C_def d * (1 + Real.log (R / r)) ^ d *
            (T.critMeasure).real (armEvent T word x r R)) ∧
      (∀ (φ t : ℝ),
        let x : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)
        (∀ (r R : ℝ) (arcsIn arcsOut : Fin j → AngleArc),
          r₀ ≤ r → 2 * r ≤ R →
          IsSeparatedHalfPlaneArcs η₀ arcsIn → IsSeparatedHalfPlaneArcs η'₀ arcsOut →
          c₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r R) ≤
            (T.critMeasure).real (halfPlaneArmEventSeparated T φ word arcsIn arcsOut x r R)) ∧
        (∀ (r R : ℝ),
          2 * r₀ ≤ r → 2 * r ≤ R →
          c₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r R) ≤
            (T.critMeasure).real (halfPlaneArmEvent T φ word x (r / 2) (2 * R)) ∧
          (T.critMeasure).real (halfPlaneArmEvent T φ word x (r / 2) (2 * R)) ≤
            C₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r R)) ∧
        (∀ (r₁ r₂ r₃ : ℝ),
          r₀ ≤ r₁ → 2 * r₁ ≤ r₂ → 2 * r₂ ≤ r₃ →
          c₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₂) *
               (T.critMeasure).real (halfPlaneArmEvent T φ word x r₂ r₃) ≤
            (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₃) ∧
          (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₃) ≤
            C₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₂) *
                 (T.critMeasure).real (halfPlaneArmEvent T φ word x r₂ r₃)) ∧
        (∀ (d : ℕ) (r R : ℝ),
          r₀ ≤ r → 2 * r ≤ R →
          (T.critMeasure).real (halfPlaneArmEventWithDefects T φ word d x r R) ≤
            C_def d * (1 + Real.log (R / r)) ^ d *
              (T.critMeasure).real (halfPlaneArmEvent T φ word x r R)))

/-- Lower rectangle estimates uniform in center and orientation. -/
def BlackBoxes (T : PeriodicTriangulation) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ q s₀ : ℝ, 0 < q ∧
    ∀ (θ s : ℝ) (y : ℂ), s₀ ≤ s → q ≤ T.critMeasure.real (horizBlackCross T θ y (ρ * s) s)

def axis (φ t : ℝ) := Complex.exp (φ * Complex.I) * (t : ℂ)

/-- A uniform transverse lower bound at centers in both settings. -/
def TransverseBounds (T : PeriodicTriangulation) : Prop :=
  ∃ d s : ℝ, 0 < d ∧ ∀ (c : Bool) (r : ℝ), s ≤ r →
    (∀ x : ℂ, d ≤ T.critMeasure.real (transverse T Set.univ c x r)) ∧
    ∀ φ t : ℝ, d ≤ T.critMeasure.real (transverse T (rotHalfPlane φ) c (axis φ t) r)

variable {T : PeriodicTriangulation} {H U V : Set ℂ} {x : ℂ} {r R : ℝ}
  {word : Fin 1 → Bool} {I J : Fin 1 → AngleArc}

local notation "P" => Measure.real (PeriodicTriangulation.critMeasure T)

theorem windows_bulk :
    event T (windows x r R Set.univ (sector x (I 0)) (sector x (J 0))) (word 0) x r R ⊆
      armEventSeparated T word I J x r R := by
  intro ω h
  obtain ⟨a, ha, hd, hi, ho⟩ := window_endpoints (word := word) h
  refine ⟨a, ha, hd, ?_, ?_⟩
  · intro i z hz
    have hh := hi i z hz
    rw [Subsingleton.elim i 0] at hz ⊢
    exact ⟨hh.1.le, hh.2.le⟩
  · intro i z hz
    have hh := ho i z hz
    rw [Subsingleton.elim i 0] at hz ⊢
    exact ⟨hh.1.le, hh.2.le⟩

theorem windows_half {φ : ℝ} :
    event T (windows x r R (rotHalfPlane φ) (halfSector φ x (I 0)) (halfSector φ x (J 0)))
        (word 0) x r R ⊆ halfPlaneArmEventSeparated T φ word I J x r R := by
  intro ω h
  obtain ⟨a, ha, hd, hi, ho⟩ := window_endpoints (word := word) h
  refine ⟨a, ha, hd, ?_, ?_⟩
  · intro i z hz
    have hh := (hi i z hz).2
    rw [Subsingleton.elim i 0] at hz ⊢
    exact ⟨hh.1.le, hh.2.le⟩
  · intro i z hz
    have hh := (ho i z hz).2
    rw [Subsingleton.elim i 0] at hz ⊢
    exact ⟨hh.1.le, hh.2.le⟩

set_option maxHeartbeats 900000 in
/-- The same gluing constant works for either domain and both colors. -/
theorem single_arm_of_crossings (hrect : BlackBoxes T) (htrans : TransverseBounds T) :
    CriticalArmAt T 1 := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure; infer_instance
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  intro word η η' hp _ hp' _
  let ε := min (min η η') Real.pi
  have hε : 0 < ε := lt_min (lt_min hp hp') Real.pi_pos
  have he : ε ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have he' : ε ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨q, a, hq, ha, radial⟩ := RadialArm.critical_lower T hrect hε
  obtain ⟨d, b, hd, bars⟩ := htrans
  let s := max (max 1 (10 * (T.dMax + T.dLambda)))
    (max (128 * T.dMax) (max (16 * a) (12 * b)))
  have hbase : max 1 (10 * (T.dMax + T.dLambda)) ≤ s := le_max_left _ _
  have hs : 128 * T.dMax ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsa : 16 * a ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsb : 12 * b ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD := T.dMax_pos
  have hs' : 4 * T.dMax ≤ s := by linarith
  let K := max 1 (q * d ^ 2)⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let c := min ((K ^ 2)⁻¹ * q ^ 2 * d ^ 2) (K ^ 2)⁻¹
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hle : c ≤ (K ^ 2)⁻¹ := min_le_right _ _
  have hsq : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have htop : c ≤ K ^ 2 := hle.trans ((inv_le_one_of_one_le₀ hsq).trans hsq)
  let L : AngleArc := ⟨0, Real.pi, le_rfl, by linarith [Real.pi_pos], Real.pi_pos⟩
  have hL : ε ≤ L.hi - L.lo := by simpa [L] using (show ε ≤ Real.pi from min_le_right _ _)
  have get (m : ℝ) (hm : s / 2 ≤ m) (x : ℂ) :=
    radial (word 0) x L (r := m / 8) (R := 16 * m) hL
      (by linarith) (by linarith) (by linarith)
  have bulk (x : ℂ) : Join halfParam x (unorderedArmEvent T Set.univ word x) s K := by
    apply domain_join hs hq hd
    · intro m hm
      exact (get m hm x).1.trans (measureReal_mono (RadialArm.mono_domain (Set.subset_univ _)))
    · intro r hr
      exact (bars _ r (by linarith)).1 x
  have half (φ t : ℝ) : Join halfParam (axis φ t)
      (unorderedArmEvent T (rotHalfPlane φ) word (axis φ t)) s K := by
    apply domain_join hs hq hd
    · intro m hm
      have hh := (get m hm (axis φ t)).2 φ le_rfl
        (RadialArm.on_boundary φ t).ge
      exact hh.trans (measureReal_mono (RadialArm.mono_domain Set.inter_subset_left))
    · intro r hr
      exact (bars _ r (by linarith)).2 φ t
  have extend {x : ℂ} {A : Family T} (h : Join halfParam x A s K)
      {r R : ℝ} (hr : 2 * (2 * s) ≤ r) (hR : 2 * r ≤ R) :
      c * P (A r R) ≤ P (A (r / 2) (2 * R)) ∧
      P (A (r / 2) (2 * R)) ≤ K ^ 2 * P (A r R) := by
    obtain ⟨hl, hu⟩ := h.extend hs' hK (by linarith : 2 * s ≤ r) hR
    exact ⟨(mul_le_mul_of_nonneg_right hle measureReal_nonneg).trans hl, hu⟩
  have product {x : ℂ} {A : Family T} (h : Join halfParam x A s K)
      {r m R : ℝ} (hr : 2 * s ≤ r) (hm : 2 * r ≤ m) (hR : 2 * m ≤ R) :
      c * P (A r m) * P (A m R) ≤ P (A r R) ∧
      P (A r R) ≤ K ^ 2 * P (A r m) * P (A m R) := by
    obtain ⟨hl, hu⟩ := h.product hs' hK (by linarith : s ≤ r) hm hR
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle measureReal_nonneg)
      measureReal_nonneg).trans hl, hu⟩
  refine ⟨c, K ^ 2, 2 * s, fun n => (3 * K) ^ n * K, hc, htop,
    by linarith, fun n => by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro x r R I J hr hR hi ho
    rw [armEvent_one_eq_unordered]
    have h₁ := (radial (word 0) x (I 0) (r := r) (R := 2*r)
      (he.trans (hi.2.1 0)) (by linarith) (by linarith) (by linarith)).1
    have h₂ := (radial (word 0) x (J 0) (r := R/2) (R := R)
      (he'.trans (ho.2.1 0)) (by linarith) (by linarith) (by linarith)).1
    have hw := (bulk x).window_bound hs' hK hr hR (Set.subset_univ _) (Set.subset_univ _)
      hq.le hd.le h₁ h₂ ((bars _ r (by linarith)).1 x) ((bars _ (R/2) (by linarith)).1 x)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans
      (hw.trans (measureReal_mono windows_bulk))
  · intro x r R hr hR
    simp only [armEvent_one_eq_unordered]
    exact extend (bulk x) hr hR
  · intro x r m R hr hm hR
    simp only [armEvent_one_eq_unordered]
    exact product (bulk x) hr hm hR
  · intro n x r R hr hR
    simp only [armEventWithDefects_eq_faults, armEvent_one_eq_unordered]
    exact (bulk x).defect_bound hs' hK n (by linarith) hR
  · intro φ t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r R I J hr hR hi ho
      rw [halfPlaneArmEvent_one_eq_unordered]
      have h₁ := (radial (word 0) (axis φ t) (I 0) (r := r) (R := 2*r)
        (he.trans (hi.2.1 0).2.2) (by linarith) (by linarith) (by linarith)).2 φ
        (by linarith [(hi.2.1 0).2.1]) (RadialArm.on_boundary φ t).ge
      have h₂ := (radial (word 0) (axis φ t) (J 0) (r := R/2) (R := R)
        (he'.trans (ho.2.1 0).2.2) (by linarith) (by linarith) (by linarith)).2 φ
        (by linarith [(ho.2.1 0).2.1]) (RadialArm.on_boundary φ t).ge
      have hw := (half φ t).window_bound hs' hK hr hR Set.inter_subset_left Set.inter_subset_left
        hq.le hd.le h₁ h₂ ((bars _ r (by linarith)).2 φ t) ((bars _ (R/2) (by linarith)).2 φ t)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans
        (hw.trans (measureReal_mono windows_half))
    · intro r R hr hR
      simp only [halfPlaneArmEvent_one_eq_unordered]
      exact extend (half φ t) hr hR
    · intro r m R hr hm hR
      simp only [halfPlaneArmEvent_one_eq_unordered]
      exact product (half φ t) hr hm hR
    · intro n r R hr hR
      simp only [halfPlaneArmEventWithDefects_eq_faults, halfPlaneArmEvent_one_eq_unordered]
      exact (half φ t).defect_bound hs' hK n (by linarith) hR

end

end PercolationRSW.Annular
