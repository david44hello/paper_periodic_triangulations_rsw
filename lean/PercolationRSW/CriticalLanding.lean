-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LandingGaps
public import PercolationRSW.SingleArmRSW

@[expose] public section

/-!
# Critical separation, extension, quasi-multiplicativity and defect estimates

This is the implication from local separation and gluing constructions to
Proposition 2.16. It does not construct those inputs. The scale and constants
are chosen before the center, the orientation and the radii.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation

noncomputable section

variable {T : PeriodicTriangulation} {θ : Parameters} {s : ℝ}
  {x : ℂ} {A : Family T} {j : ℕ}

def Parameters.lower (θ : Parameters) := min θ.rate (θ.cost ^ 2)⁻¹

theorem Parameters.lower_pos (θ : Parameters) : 0 < θ.lower :=
  lt_min θ.rate_pos (inv_pos.mpr (pow_pos θ.cost_pos _))

theorem Parameters.lower_le (θ : Parameters) : θ.lower ≤ θ.cost ^ 2 := by
  have h := one_le_pow₀ θ.one_le_cost (n := 2)
  exact (min_le_right _ _).trans ((inv_le_one_of_one_le₀ h).trans h)

def Parameters.defect (θ : Parameters) (d : ℕ) := (3 * θ.cost) ^ d * θ.cost

theorem Parameters.defect_pos (θ : Parameters) (d : ℕ) : 0 < θ.defect d :=
  mul_pos (pow_pos (mul_pos (by norm_num) θ.cost_pos) d) θ.cost_pos

def Cuts (θ : Parameters) (s : ℝ) (x : ℂ) (A : Family T) : Prop :=
  ∀ r R m : ℝ, s ≤ r → 2 * r ≤ R → r / 2 ≤ m → m ≤ 2 * R →
    Nonempty (Gap halfParam θ x A r R m)

/-- Both domains use the same trial budgets, and allow arbitrary centers
and arbitrary prescribed pairs of admissible arcs. -/
def CriticalLandingData (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ (word : Fin j → Bool) (η η' : ℝ),
    0 < η → η < 1 / (4 * (j : ℝ)) → 0 < η' → η' < 1 / (4 * (j : ℝ)) →
    ∃ (s : ℝ) (θ : Parameters), max 1 (10 * (T.dMax + T.dLambda)) ≤ s ∧
      (∀ x : ℂ, Cuts θ s x (armEvent T word x) ∧
        ∀ (r R : ℝ) (I J : Fin j → AngleArc), s ≤ r → 2 * r ≤ R →
          IsSeparatedArcs η I → IsSeparatedArcs η' J →
          Landing halfParam θ r R (armEvent T word x r R)
            (armEventSeparated T word I J x r R)) ∧
      ∀ φ t : ℝ,
        let x : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)
        Cuts θ s x (halfPlaneArmEvent T φ word x) ∧
        ∀ (r R : ℝ) (I J : Fin j → AngleArc), s ≤ r → 2 * r ≤ R →
          IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
          Landing halfParam θ r R (halfPlaneArmEvent T φ word x r R)
            (halfPlaneArmEventSeparated T φ word I J x r R)

local notation "P" => Measure.real (PeriodicTriangulation.critMeasure T)

theorem Landing.critical {E F : Event T} {r R : ℝ}
    (h : Landing halfParam θ r R E F) (hr : 1 ≤ r) :
    θ.lower * P E ≤ P F :=
  (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans (h.lower hr)

theorem Cuts.critical (h : Cuts θ s x A) (hs : max 1 (10 * (T.dMax + T.dLambda)) ≤ s) :
    (∀ r R, 2 * s ≤ r → 2 * r ≤ R →
      θ.lower * P (A r R) ≤ P (A (r / 2) (2 * R)) ∧
      P (A (r / 2) (2 * R)) ≤ θ.cost ^ 2 * P (A r R)) ∧
    (∀ r m R, s ≤ r → 2 * r ≤ m → 2 * m ≤ R →
      θ.lower * P (A r m) * P (A m R) ≤ P (A r R) ∧
      P (A r R) ≤ θ.cost ^ 2 * P (A r m) * P (A m R)) ∧
    ∀ (d : ℕ) (r R : ℝ), s ≤ r → 2 * r ≤ R →
      P (faults (A r R) d) ≤ θ.defect d * (1 + Real.log (R / r)) ^ d * P (A r R) := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hs
  have hd : 4 * T.dMax ≤ s := by
    have hl : 0 ≤ T.dLambda := by unfold dLambda; positivity
    linarith [T.dMax_pos]
  have hjoin := join_of_gaps h₁ h
  refine ⟨?_, ?_, fun d _ _ hr hR => hjoin.defect_bound hd θ.one_le_cost d hr hR⟩
  · intro r R hr hR
    obtain ⟨hl, hu⟩ := hjoin.extend hd θ.one_le_cost hr hR
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg).trans hl, hu⟩
  · intro r m R hr hm hR
    obtain ⟨hl, hu⟩ := hjoin.product hd θ.one_le_cost hr hm hR
    exact ⟨(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg)
      measureReal_nonneg).trans hl, hu⟩

/-- The exact critical statement follows from the two local constructions. -/
theorem critical_arm_sep_of_landings (hrsw : AllScalesRSWStatement T)
    (h : CriticalLandingData T) : CriticalArmSepQMStatement T := by
  apply (critical_arm_sep_iff_many hrsw).mpr
  intro j hj word η η' hp hq hp' hq'
  obtain ⟨s, θ, hs, bulk, half⟩ := h hj word η η' hp hq hp' hq'
  have hs' := (max_le_iff.mp hs).1
  have hb := fun x => (bulk x).1.critical hs
  refine ⟨θ.lower, θ.cost ^ 2, s, θ.defect, θ.lower_pos, θ.lower_le, hs, θ.defect_pos,
    ?_, fun x => (hb x).1, fun x => (hb x).2.1, ?_, ?_⟩
  · intro x r R I J hr hR hi hj
    exact ((bulk x).2 r R I J hr hR hi hj).critical (hs'.trans hr)
  · intro d x r R hr hR
    rw [armEventWithDefects_eq_faults]
    exact (hb x).2.2 d r R hr hR
  · intro φ t
    obtain ⟨hc, hl⟩ := half φ t
    obtain ⟨he, hq, hd⟩ := hc.critical hs
    refine ⟨?_, he, hq, ?_⟩
    · intro r R I J hr hR hi hj
      exact (hl r R I J hr hR hi hj).critical (hs'.trans hr)
    · intro d r R hr hR
      rw [halfPlaneArmEventWithDefects_eq_faults]
      exact hd d r R hr hR

end

end PercolationRSW.Annular
