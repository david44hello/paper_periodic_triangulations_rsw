-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.HarrisFKG
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# One-arm decay and auxiliary estimates for the closed-sum argument

Independent blocking events on separated annuli give a power upper bound
on the one-arm probability. The last section proves the shifted density
identity and a convergence lemma for bounded increasing sequences.
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory

/-! ### 1. Proposition 2.14(1): One-Arm Polynomial Decay from Concentric Independent Annuli -/

/-- Algebraic core of Proposition 2.14(1): given `c_circ ∈ (0, 1)` and `k = ⌊log_4(R/r)⌋`
concentric annuli each blocking the one-arm event independently with probability `≥ c_circ`,
the survival probability `(1 - c_circ)^k` is bounded by `C * (r / R)^{c_1}` with
`c_1 = -Real.log (1 - c_circ) / Real.log 4 > 0`. -/
theorem one_arm_geometric_to_power {c_circ : ℝ} (hc0 : 0 < c_circ) (hc1 : c_circ < 1) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ {r R : ℝ}, 0 < r → r ≤ R →
        (1 - c_circ) ^ (Nat.floor (Real.log (R / r) / Real.log 4)) ≤ C * (r / R) ^ c₁ := by
  have h1c_pos : 0 < 1 - c_circ := by linarith
  have h1c_lt1 : 1 - c_circ < 1 := by linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog1c_neg : Real.log (1 - c_circ) < 0 := Real.log_neg h1c_pos h1c_lt1
  let c₁ : ℝ := -Real.log (1 - c_circ) / Real.log 4
  have hc₁_pos : 0 < c₁ := div_pos (neg_pos.mpr hlog1c_neg) hlog4_pos
  refine ⟨c₁, (1 - c_circ)⁻¹, hc₁_pos, inv_pos.mpr h1c_pos, ?_⟩
  intro r R hr hle
  set k : ℕ := Nat.floor (Real.log (R / r) / Real.log 4)
  have hratio_ge1 : 1 ≤ R / r := (one_le_div hr).mpr hle
  have hlog_nonneg : 0 ≤ Real.log (R / r) / Real.log 4 :=
    div_nonneg (Real.log_nonneg hratio_ge1) (le_of_lt hlog4_pos)
  have hk_gt : Real.log (R / r) / Real.log 4 - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (R / r) / Real.log 4)
    linarith
  have hrR_pos : 0 < r / R := div_pos hr (lt_of_lt_of_le hr hle)
  -- Express both sides as `Real.exp`!
  have hLHS : (1 - c_circ) ^ k = Real.exp ((k : ℝ) * Real.log (1 - c_circ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1c_pos, mul_comm]
  have hRHS : (1 - c_circ)⁻¹ * (r / R) ^ c₁ =
      Real.exp ((Real.log (R / r) / Real.log 4 - 1) * Real.log (1 - c_circ)) := by
    rw [Real.rpow_def_of_pos hrR_pos]
    have hinv : (1 - c_circ)⁻¹ = Real.exp (-Real.log (1 - c_circ)) := by
      rw [Real.exp_neg, Real.exp_log h1c_pos]
    rw [hinv, ← Real.exp_add]
    congr 1
    have hlog_inv : Real.log (r / R) = -Real.log (R / r) := by
      rw [Real.log_div (ne_of_gt hr) (ne_of_gt (lt_of_lt_of_le hr hle)),
          Real.log_div (ne_of_gt (lt_of_lt_of_le hr hle)) (ne_of_gt hr)]
      ring
    rw [hlog_inv]
    simp only [c₁]
    ring
  rw [hLHS, hRHS]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Concentric annulus independence product bound: if `E₀, ..., E_{k-1}` are finite-support
events on pairwise disjoint vertex sets `S₀, ..., S_{k-1}`, each occurring with probability
`≥ c_circ`, and an event `A` is disjoint from every `E_j` (every `E_j` blocks `A`), then
`ℙ_p(A) ≤ (1 - c_circ)^k`. -/
theorem prob_le_pow_of_disjoint_blocking_events (T : PeriodicTriangulation) (p : unitInterval)
    {k : ℕ} (E : Fin k → Set (T.V → Bool)) (S : Fin k → Finset T.V)
    {A : Set (T.V → Bool)} {c_circ : ℝ}
    (hdep : ∀ j, DependsOnFinset (E j) (S j))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hprob : ∀ j, c_circ ≤ (T.percMeasure p).real (E j))
    (hblock : ∀ j, Disjoint A (E j)) :
    (T.percMeasure p).real A ≤ (1 - c_circ) ^ k := by
  -- `A ⊆ ⋂ j, (E j)ᶜ`, and the complements `(E j)ᶜ` depend on pairwise disjoint `S j`!
  have hsub : A ⊆ ⋂ j : Fin k, (E j)ᶜ := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro j hj
    exact Set.disjoint_left.mp (hblock j) hω hj
  have hcompl_dep : ∀ j : Fin k, DependsOnFinset (E j)ᶜ (S j) := by
    intro j ω ω' hEq
    simp only [Set.mem_compl_iff]
    exact not_congr (hdep j ω ω' hEq)
  have hcompl_prob : ∀ j : Fin k, (T.percMeasure p).real (E j)ᶜ ≤ 1 - c_circ := by
    intro j
    have hEj := hprob j
    have hmeas : MeasurableSet (E j) := by
      have hpre : E j = (S j).restrict ⁻¹' {f : (S j) → Bool | extendFalse (S j) f ∈ E j} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact hdep j ω _ (fun v hv => by simp [extendFalse, hv, Finset.restrict])
      rw [hpre]
      exact (Finset.measurable_restrict (S j)) MeasurableSet.of_discrete
    have : IsProbabilityMeasure (T.percMeasure p) := by
      unfold PeriodicTriangulation.percMeasure; infer_instance
    rw [measureReal_compl hmeas, probReal_univ]
    linarith
  have hprod : ∀ (I : Finset (Fin k)),
      (T.percMeasure p).real (⋂ j ∈ I, (E j)ᶜ) =
        ∏ j ∈ I, (T.percMeasure p).real (E j)ᶜ := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      have : IsProbabilityMeasure (T.percMeasure p) := by
        unfold PeriodicTriangulation.percMeasure; infer_instance
      simp [Measure.real]
    | @insert a I ha ih =>
      have hInter : (⋂ j ∈ insert a I, (E j)ᶜ) = (E a)ᶜ ∩ (⋂ j ∈ I, (E j)ᶜ) := by
        ext ω; simp
      rw [hInter, Finset.prod_insert ha]
      have hDisjI : Disjoint (S a) (I.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (fun h => ha (h ▸ hj))
      have hDepI : DependsOnFinset (⋂ j ∈ I, (E j)ᶜ) (I.biUnion S) := by
        intro ω ω' hEq
        simp only [Set.mem_iInter]
        exact forall₂_congr fun j hj =>
          hcompl_dep j ω ω' (fun v hv => hEq v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩))
      rw [percMeasure_inter_eq_mul_of_disjoint T p hDisjI (hcompl_dep a) hDepI, ih]
  have hmeas_inter : (T.percMeasure p).real A ≤ (T.percMeasure p).real (⋂ j : Fin k, (E j)ᶜ) := by
    have : IsProbabilityMeasure (T.percMeasure p) := by
      unfold PeriodicTriangulation.percMeasure; infer_instance
    exact measureReal_mono hsub
  have hInterUniv : (⋂ j : Fin k, (E j)ᶜ) = ⋂ j ∈ (Finset.univ : Finset (Fin k)), (E j)ᶜ := by
    ext ω; simp
  rw [hInterUniv, hprod Finset.univ] at hmeas_inter
  have hprod_le : ∀ (I : Finset (Fin k)),
      ∏ j ∈ I, (T.percMeasure p).real (E j)ᶜ ≤ ∏ _j ∈ I, (1 - c_circ) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ (T.percMeasure p).real (E a)ᶜ := ENNReal.toReal_nonneg
      have ha1 : (T.percMeasure p).real (E a)ᶜ ≤ 1 - c_circ := hcompl_prob a
      have hI0 : 0 ≤ ∏ j ∈ I, (T.percMeasure p).real (E j)ᶜ :=
        Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
      exact mul_le_mul ha1 ih hI0 (le_trans ha0 ha1)
  calc (T.percMeasure p).real A
      ≤ ∏ j : Fin k, (T.percMeasure p).real (E j)ᶜ := hmeas_inter
    _ ≤ ∏ _j : Fin k, (1 - c_circ) := hprod_le Finset.univ
    _ = (1 - c_circ) ^ k := by simp

/-! ### 2. Proposition 2.15: Shifted Microscopic Density Formula and Closed-Sum Tail Core -/

/-- **Proposition 2.15 (`prop:closed-sum-tail`), shifted density identity**:
For any `κ ∈ ℂ`,
`A'_q(κ) := (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} |q_t + κ conj(p_t)|^2 = A_q + |κ|^2 A_p + 2 Re(conj(κ) A_{pq})`. -/
theorem PeriodicTriangulation.Aq_shifted_eq (T : PeriodicTriangulation) (κ : ℂ) :
    (3 / (4 * T.fundArea)) *
        ∑ t ∈ T.fundFaces, ‖qCoeff (T.triPos t) + κ * starRingEnd ℂ (pCoeff (T.triPos t))‖ ^ 2 =
      T.Aq + ‖κ‖ ^ 2 * T.Ap + 2 * (starRingEnd ℂ κ * T.Apq).re := by
  unfold PeriodicTriangulation.Ap PeriodicTriangulation.Aq PeriodicTriangulation.Apq
  have hpt : ∀ p q : ℂ,
      ‖q + κ * starRingEnd ℂ p‖ ^ 2 =
        ‖q‖ ^ 2 + ‖κ‖ ^ 2 * ‖p‖ ^ 2 + 2 * (starRingEnd ℂ κ * (p * q)).re := by
    intro p q
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hre : (starRingEnd ℂ κ * (((3 / (4 * T.fundArea) : ℝ) : ℂ) *
      ∑ t ∈ T.fundFaces, pCoeff (T.triPos t) * qCoeff (T.triPos t))).re =
      (3 / (4 * T.fundArea)) *
        ∑ t ∈ T.fundFaces, (starRingEnd ℂ κ * (pCoeff (T.triPos t) * qCoeff (T.triPos t))).re := by
    have h1 : starRingEnd ℂ κ * (((3 / (4 * T.fundArea) : ℝ) : ℂ) *
        ∑ t ∈ T.fundFaces, pCoeff (T.triPos t) * qCoeff (T.triPos t)) =
        ((3 / (4 * T.fundArea) : ℝ) : ℂ) *
          ∑ t ∈ T.fundFaces, starRingEnd ℂ κ * (pCoeff (T.triPos t) * qCoeff (T.triPos t)) := by
      rw [← mul_assoc, mul_comm (starRingEnd ℂ κ), mul_assoc, Finset.mul_sum]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rw [hre]
  ring

/-- **Proposition 2.15 (`prop:closed-sum-tail`), tail convergence**:
For any monotone nondecreasing bounded sequence `Θ_trunc : ℕ → ℝ` (`0 ≤ Θ_trunc s ≤ A_q` for all
`s`) with supremum `Θ = ⨆ s, Θ_trunc s`, we have `Θ ≤ A_q` and `θ(M) := Θ - Θ_trunc M → 0` as
`M → ∞`. -/
theorem closed_sum_tail_tendsto_zero {Θ_trunc : ℕ → ℝ} {Aq : ℝ}
    (hmono : Monotone Θ_trunc) (hbound : ∀ s, Θ_trunc s ≤ Aq) :
    (⨆ s, Θ_trunc s) ≤ Aq ∧
      Filter.Tendsto (fun M => (⨆ s, Θ_trunc s) - Θ_trunc M) Filter.atTop (nhds 0) := by
  have hbdd : BddAbove (Set.range Θ_trunc) := ⟨Aq, by rintro _ ⟨s, rfl⟩; exact hbound s⟩
  refine ⟨ciSup_le hbound, ?_⟩
  have htend := tendsto_atTop_ciSup hmono hbdd
  have hsub := tendsto_const_nhds (x := ⨆ s, Θ_trunc s) |>.sub htend
  simpa using hsub

end PercolationRSW
