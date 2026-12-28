-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CriticalLanding
public import PercolationRSW.ShortGaps
public import PercolationRSW.CriticalArms

@[expose] public section

/-!
# Restriction of the separation problem to long multi-arm annuli

Only two constructions are needed here. One supplies the two landing
passes for long annuli. The other connects two restricted pieces across a
buffered cut when the full annulus is long. Short annuli use disjoint
turning tubes, and a single arm uses transverse paths at every scale.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation

variable {T : PeriodicTriangulation} {θ : Parameters} {s : ℝ}
  {x : ℂ} {A : Family T} {j : ℕ}

def LongCuts (θ : Parameters) (s : ℝ) (x : ℂ) (A : Family T) : Prop :=
  ∀ r R m : ℝ, s ≤ r → 256 * r ≤ R → r / 2 ≤ m → m ≤ 2 * R →
    Nonempty (Gap halfParam θ x A r R m)

def LongArmData (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ (word : Fin j → Bool) (η η' : ℝ),
    0 < η → η < 1 / (4 * (j : ℝ)) → 0 < η' → η' < 1 / (4 * (j : ℝ)) →
    ∃ (s : ℝ) (θ : Parameters), max 1 (10 * (T.dMax + T.dLambda)) ≤ s ∧
      (∀ x : ℂ, LongCuts θ s x (armEvent T word x) ∧
        ∀ (r R : ℝ) (I J : Fin j → AngleArc), s ≤ r → 2 * r ≤ R →
          IsSeparatedArcs η I → IsSeparatedArcs η' J →
          Long halfParam θ r R (armEvent T word x r R)
            (armEventSeparated T word I J x r R)) ∧
      ∀ φ t : ℝ,
        let x : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)
        LongCuts θ s x (halfPlaneArmEvent T φ word x) ∧
        ∀ (r R : ℝ) (I J : Fin j → AngleArc), s ≤ r → 2 * r ≤ R →
          IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
          Long halfParam θ r R (halfPlaneArmEvent T φ word x r R)
            (halfPlaneArmEventSeparated T φ word I J x r R)

theorem LongArmData.complete (h : LongArmData T) (hBR : BollobasRiordanLR T) :
    CriticalLandingData T := by
  intro j hj word η η' hη hjη hη' hjη'
  have : NeZero j := ⟨by omega⟩
  obtain ⟨s, θ, hs, hb, hh⟩ := h hj word η η' hη hjη hη' hjη'
  obtain ⟨rStar, f, _, hf, hrsw⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨q, a, hq, _, hp⟩ := RadialArm.short_of_rsw T j hη hη' rStar (hf 4 (by norm_num)).1
  obtain ⟨L, hb₁, hb₂, hh₁, hh₂⟩ := RadialArm.common_arcs (j := j) (by omega)
    hη hη' hjη hjη'
  have short {r R : ℝ} (hr : max s a ≤ r) (hR : 2*r ≤ R) (hu : R < 256*r) :=
    hp halfParam R (hrsw R) r R ((max_le_iff.mp hr).2) hR hu.le le_rfl word
  have pos {r : ℝ} (hr : max s a ≤ r) : 0 < r :=
    zero_lt_one.trans_le ((le_max_left _ _).trans (hs.trans ((max_le_iff.mp hr).1)))
  refine ⟨max s a, θ.cap hq, hs.trans (le_max_left _ _), ?_, ?_⟩
  · intro x
    obtain ⟨hg, hl⟩ := hb x
    constructor
    · intro r R m hr hR ha hb
      refine fill_gap (pos hr) ha hb hq ?_ (fun hu => hg _ _ _ (max_le_iff.mp hr).1 hu ha hb)
      intro hu
      exact ((short hr hR hu).1 x L L hb₁ hb₂).mono (RadialArm.separated_subset_bulk hb₂)
    · intro r R I J hr hR hi ho
      exact (hl r R I J (max_le_iff.mp hr).1 hR hi ho).landing hq
        (fun hu => (short hr hR hu).1 x I J hi ho)
  · intro φ t
    obtain ⟨hg, hl⟩ := hh φ t
    constructor
    · intro r R m hr hR ha hb
      refine fill_gap (pos hr) ha hb hq ?_ (fun hu => hg _ _ _ (max_le_iff.mp hr).1 hu ha hb)
      intro hu
      exact ((short hr hR hu).2 φ t L L hh₁ hh₂).mono (RadialArm.separated_subset_half hh₂)
    · intro r R I J hr hR hi ho
      exact (hl r R I J (max_le_iff.mp hr).1 hR hi ho).landing hq
        (fun hu => (short hr hR hu).2 φ t I J hi ho)

theorem LongArmData.critical (h : LongArmData T) (hBR : BollobasRiordanLR T) :
    CriticalArmSepQMStatement T :=
  critical_arm_sep_of_landings (thm_thm_2_13_all_scales_rsw T hBR) (h.complete hBR)

end PercolationRSW.Annular
