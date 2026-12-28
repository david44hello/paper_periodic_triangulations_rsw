-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PortSpec
public import PercolationRSW.TwoExits
public import PercolationRSW.LooseSides
public import PercolationRSW.ArmReductions

@[expose] public section

/-!
# A three-arm test near a four-arm landing

Only the inner block of the four-arm event is retained for independence.
Gluing recovers the probability of the original ordered arms at bounded
cost. The loose test pays a linear two-arm cost and a positive power for
the disjoint third arm.
-/

namespace PercolationRSW.Garban.Grid.Ports

open MeasureTheory PeriodicTriangulation

variable {T : PeriodicTriangulation}

/-- The two one-edge collars are disjoint even after translating the side. -/
theorem loose_block_factor {x : ℂ} {A : Annular.Family T} {r R a b : ℝ}
    {z : Side} {c : Bool} (hw : a + T.dMax ≤ b)
    (hsep : R + b + 2 * T.dMax ≤ ‖z.anchor T - x‖) :
    T.critMeasure.real (Annular.block x A r R ∩ z.loose T c a b) =
      T.critMeasure.real (Annular.block x A r R) * T.critMeasure.real (z.loose T c a b) := by
  refine percMeasure_inter_eq_mul_of_disjoint T halfParam ?_ Annular.dep_block
    (z.loose_depends hw)
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hv'
  have he : T.pos (T.shiftV z.shift w) - z.anchor T = T.pos w - z.base := by
    rw [T.shiftV_pos, Side.anchor]
    abel
  have htri := norm_add_le (z.anchor T - T.pos (T.shiftV z.shift w))
    (T.pos (T.shiftV z.shift w) - x)
  rw [sub_add_sub_cancel, norm_sub_rev (z.anchor T) (T.pos _), he] at htri
  linarith only [hsep, htri, (Annular.mem_collar hv).2, (Finset.mem_filter.mp hw').2.2]

/-- Cut the ordered arms using a block, so no order assertion at the cut
is needed. This comparison is at the original center and both original radii. -/
theorem arm_loose_le {s K r R a b : ℝ} {x : ℂ} {z : Side} {c : Bool}
    (hj : OuterJoin T s K) (hr : s ≤ r) (hR : 2 * r ≤ R)
    (hw : a + T.dMax ≤ b) (hsep : R / 2 + b + 2 * T.dMax ≤ ‖z.anchor T - x‖) :
    T.critMeasure.real (armEvent T word4Alt x r R ∩ z.loose T c a b) ≤
      K * T.critMeasure.real (armEvent T word4Alt x r R) * T.critMeasure.real (z.loose T c a b) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hsub : armEvent T word4Alt x r R ⊆ Annular.block x (armEvent T word4Alt x) r (R/2) :=
    Annular.subset_block le_rfl (by linarith [hj.1, T.dMax_pos])
  refine (measureReal_mono (Set.inter_subset_inter hsub (Set.Subset.refl _))).trans ?_
  rw [loose_block_factor hw hsep]
  exact mul_le_mul_of_nonneg_right ((hj.2.2 x).shorten_outer hj.1 hr hR) measureReal_nonneg

/-- The exponent and the minimum inner radius work for both colors and
all translations and orientations. -/
theorem loose_power (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T halfParam)
    (hfive : CriticalFiveArmStatement T) :
    ∃ C u t : ℝ, 0 < C ∧ 0 < u ∧ 10 * T.dMax ≤ t ∧
      ∀ (z : Side) (c : Bool) {a b : ℝ}, t ≤ a → 8*a ≤ b →
        T.critMeasure.real (z.loose T c a b) ≤ C * (a/b) ^ (1+u) := by
  obtain ⟨u, C, hu, hC, hone⟩ := thm_prop_2_14_part1_one_arm_decay_of_br T hBR
  obtain ⟨_, B, r₅, hb, hb', hr₅, htwo⟩ := hfive
  have hB := hb.trans_le hb'
  refine ⟨4*B*C, u, max (10*T.dMax) r₅, by positivity, hu, le_max_left _ _, ?_⟩
  intro z c a b ha hwide
  obtain ⟨hm, h₅⟩ := max_le_iff.mp ha
  have ha₁ := hr₅.trans h₅
  have hpair := (htwo h₅ (show a ≤ b/2 by linarith)).2.2.2.2 z.φ
  exact z.loose_le hReimer hm hwide
    (unordered_three_subset (φ := z.φ) (t := z.t) (c := c) hm hwide)
    hB (hone _ ha₁ (by linarith)) hpair.1 hpair.2.1

/-- A loose three-arm test near a prescribed port has a superlinear cost
relative to the four-arm event, uniformly in the angular window size. -/
theorem tail (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T halfParam)
    (hfive : CriticalFiveArmStatement T) (hlong : Annular.LongArmData T) :
    ∃ (C u s₀ : ℝ), 0 < C ∧ 0 < u ∧ 0 < s₀ ∧
      ∀ (x : ℂ) (r R η : ℝ) (z : Side) (a : ℝ) (c : Bool),
        s₀ ≤ r → 256*r ≤ R → 0 < η → η ≤ 1/8192 → s₀ ≤ η*R →
        ‖z.anchor T - point x R a‖ ≤ η*R →
        T.critMeasure.real (armEvent T word4Alt x (r/8) (R/8) ∩
          z.loose T c (8*(η*R)) (R/128)) ≤
        C * η ^ (1+u) * T.critMeasure.real (armEvent T word4Alt x (r/8) (R/8)) := by
  obtain ⟨s, K, hj⟩ := four_arm_join_of_landings hBR hlong
  obtain ⟨D, u, t, hD, hu, ht, hlocal⟩ := loose_power hBR hReimer hfive
  have hK := zero_lt_one.trans_le hj.2.1
  have ht' : 0 < t := by linarith [T.dMax_pos]
  refine ⟨K * D * (1024 : ℝ) ^ (1+u), u, max (8*s) t, by positivity, hu,
    ht'.trans_le (le_max_right _ _), ?_⟩
  intro x r R η z a c hr hR hη hsmall hscale hz
  have hs : s ≤ r/8 := by linarith [(max_le_iff.mp hr).1]
  have hr' := ht'.trans_le (max_le_iff.mp hr).2
  have hR' : 0 < R := by linarith
  have hmesh := (max_le_iff.mp hscale).2
  have hδ := mul_le_mul_of_nonneg_right hsmall hR'.le
  have hwide : 8 * (8*(η*R)) ≤ R/128 := by linarith only [hδ]
  have hw : 8*(η*R) + T.dMax ≤ R/128 := by linarith only [ht, hmesh, ht', hwide]
  have hsep : (R/8)/2 + R/128 + 2*T.dMax ≤ ‖z.anchor T - x‖ := by
    have hpoint : ‖point x R a - x‖ = R/8 := by
      rw [point, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri := norm_add_le (point x R a - z.anchor T) (z.anchor T - x)
    rw [sub_add_sub_cancel, hpoint, norm_sub_rev (point x R a) (z.anchor T)] at htri
    linarith only [htri, hz, ht, hmesh, hδ, hR']
  refine (arm_loose_le hj hs (by linarith : 2 * (r/8) ≤ R/8) hw hsep).trans ?_
  have hl := hlocal z c (by linarith : t ≤ 8*(η*R)) hwide
  have hratio : 8*(η*R) / (R/128) = 1024 * η := by field_simp; ring
  rw [hratio, Real.mul_rpow (by norm_num) hη.le] at hl
  refine (mul_le_mul_of_nonneg_left hl (mul_nonneg hK.le measureReal_nonneg)).trans_eq ?_
  ring

end PercolationRSW.Garban.Grid.Ports
