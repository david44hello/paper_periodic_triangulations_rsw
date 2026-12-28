-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.HarrisFKG
public import PercolationRSW.InfiniteVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Estimates for the arm and near-return arguments

The packing, covering and exploration bounds use the hypotheses
stated at each lemma. For the mixed four-arm argument this file
gives the arithmetic choice of the exponent in Hölder's inequality.
The local near-return estimate concerns the witness event.
-/

namespace PercolationRSW

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. Proposition 2.17 (`prop:five-arm`): Disjoint-Event Packing & Covering Bounds -/

/-- Disjoint-event packing bound used in Proposition 2.17(1) (5-arm upper bound) and
Proposition 2.17(2) (half-plane 2-arm and 3-arm upper bounds):
if `G : Fin M → Set (T.V → Bool)` are pairwise disjoint measurable events each having
probability `≥ c₀ * α`, then `α ≤ 1 / (c₀ * M)`. -/
theorem arm_upper_of_disjoint_packing (T : PeriodicTriangulation) (p : unitInterval)
    {M : ℕ} (hM : 0 < M) {c₀ α : ℝ} (hc₀ : 0 < c₀)
    (G : Fin M → Set (T.V → Bool))
    (hmeas : ∀ k, MeasurableSet (G k))
    (hdisj : Pairwise fun i j => Disjoint (G i) (G j))
    (hprob : ∀ k, c₀ * α ≤ (T.percMeasure p).real (G k)) :
    α ≤ 1 / (c₀ * (M : ℝ)) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hsum_le : ∑ k : Fin M, (T.percMeasure p).real (G k) ≤ 1 := by
    have hunion : (T.percMeasure p) (⋃ k ∈ (Finset.univ : Finset (Fin M)), G k) =
        ∑ k : Fin M, (T.percMeasure p) (G k) :=
      measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun k _ => hmeas k)
    have hfin : ∀ k : Fin M, (T.percMeasure p) (G k) ≠ ⊤ := fun k => measure_ne_top _ _
    have hreal : ∑ k : Fin M, (T.percMeasure p).real (G k) =
        (T.percMeasure p).real (⋃ k ∈ (Finset.univ : Finset (Fin M)), G k) := by
      rw [Measure.real, hunion, ENNReal.toReal_sum (fun k _ => hfin k)]
      rfl
    rw [hreal]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsum_ge : (M : ℝ) * (c₀ * α) ≤ ∑ k : Fin M, (T.percMeasure p).real (G k) := by
    have h1 : (M : ℝ) * (c₀ * α) = ∑ _k : Fin M, (c₀ * α) := by simp
    rw [h1]
    exact Finset.sum_le_sum fun k _ => hprob k
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hden : 0 < c₀ * (M : ℝ) := mul_pos hc₀ hMpos
  rw [le_div_iff₀ hden]
  nlinarith

/-- Union-bound covering lower bound used in Proposition 2.17(1) (5-arm lower bound):
if an event `E` with `c₀ ≤ ℙ(E)` is covered by `M` events `B : Fin M → Set (T.V → Bool)`
each having probability `≤ C_ext * α`, then `c₀ / (C_ext * M) ≤ α`. -/
theorem arm_lower_of_union_cover (T : PeriodicTriangulation) (p : unitInterval)
    {M : ℕ} (hM : 0 < M) {c₀ C_ext α : ℝ} (hC : 0 < C_ext)
    {E : Set (T.V → Bool)} (B : Fin M → Set (T.V → Bool))
    (hE : c₀ ≤ (T.percMeasure p).real E)
    (hcov : E ⊆ ⋃ k : Fin M, B k)
    (hB : ∀ k, (T.percMeasure p).real (B k) ≤ C_ext * α) :
    c₀ / (C_ext * (M : ℝ)) ≤ α := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have h1 : (T.percMeasure p).real E ≤ ∑ k : Fin M, (T.percMeasure p).real (B k) := by
    have hsub : (T.percMeasure p).real E ≤ (T.percMeasure p).real (⋃ k : Fin M, B k) :=
      measureReal_mono hcov
    have hunion : (T.percMeasure p).real (⋃ k ∈ (Finset.univ : Finset (Fin M)), B k) ≤
        ∑ k : Fin M, (T.percMeasure p).real (B k) :=
      measureReal_biUnion_finset_le Finset.univ B
    have heq : (⋃ k : Fin M, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin M)), B k := by ext ω; simp
    rw [heq] at hsub
    exact le_trans hsub hunion
  have h2 : ∑ k : Fin M, (T.percMeasure p).real (B k) ≤ (M : ℝ) * (C_ext * α) := by
    have hconst : (M : ℝ) * (C_ext * α) = ∑ _k : Fin M, (C_ext * α) := by simp
    rw [hconst]
    exact Finset.sum_le_sum fun k _ => hB k
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hden : 0 < C_ext * (M : ℝ) := mul_pos hC hMpos
  rw [div_le_iff₀ hden]
  nlinarith

/-! ### 2. Proposition 2.18 (`prop:four-arm`): Garban Multiscale 4-Arm Bound -/

/-- **Proposition 2.18, Step 1 (difference-of-conditional-expectations bound, eq. (2.14))**:
When `ℙ(F_j \ E_B) ≤ (1/4) ℙ(F_j)` and `ℙ(F_j \ E_W) ≤ (1/4) ℙ(F_j)`, the conditional FKG
lower bound `2 ρ_j (ℙ(F_j) - ℙ(F_j \ E_B) - ℙ(F_j \ E_W))` is at least `ρ_j ℙ(F_j)`. -/
theorem garban_step1_choice_of_delta {C'' c₁ : ℝ} (hC : 0 < C'') (hc₁ : 0 < c₁) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (2 : ℝ) ^ (-(13 : ℤ)) ∧
      C'' * (δ ^ (c₁ / 4) + δ ^ (1 / 2 : ℝ)) ≤ 1 / 4 := by
  let e : ℝ := min (c₁ / 4) (1 / 2 : ℝ)
  have he_pos : 0 < e := lt_min (by linarith) (by norm_num)
  let t : ℝ := min ((2 : ℝ) ^ (-(14 : ℤ))) ((1 / (8 * C'')) ^ (1 / e))
  have ht_pos : 0 < t := by
    apply lt_min
    · positivity
    · exact Real.rpow_pos_of_pos (by positivity) _
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_lt13 : t < (2 : ℝ) ^ (-(13 : ℤ)) :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨t, ht_pos, ht_lt13, ?_⟩
  have ht_e : t ^ e ≤ 1 / (8 * C'') := by
    have hle : t ≤ (1 / (8 * C'')) ^ (1 / e) := min_le_right _ _
    have hpow := Real.rpow_le_rpow (le_of_lt ht_pos) hle (le_of_lt he_pos)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (8 * C''))] at hpow
    have he1 : 1 / e * e = 1 := one_div_mul_cancel (ne_of_gt he_pos)
    rw [he1, Real.rpow_one] at hpow
    exact hpow
  have h1 : t ^ (c₁ / 4) ≤ t ^ e :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos (le_of_lt ht_lt1) (min_le_left _ _)
  have h2 : t ^ (1 / 2 : ℝ) ≤ t ^ e :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos (le_of_lt ht_lt1) (min_le_right _ _)
  have hsum : t ^ (c₁ / 4) + t ^ (1 / 2 : ℝ) ≤ 2 * (1 / (8 * C'')) := by linarith
  have hmul : C'' * (t ^ (c₁ / 4) + t ^ (1 / 2 : ℝ)) ≤ C'' * (2 * (1 / (8 * C''))) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hC)
  have hsimp : C'' * (2 * (1 / (8 * C''))) = 1 / 4 := by
    field_simp [ne_of_gt hC]
    ring
  linarith

/-- **Proposition 2.18, Step 2 (Garban orthogonality + Cauchy–Schwarz algebra)**:
Given `M` orthogonal centered random variables `Z_j = C_j Y_j` (`|C_j| ≤ 1`, `X^2 = 1`),
`c'' α₄ ≤ E[X Z_j]`, `E[Z_j^2] ≤ C₁ (r / R)^{c₁}`, and `c_M (R / r)^2 ≤ M`,
Cauchy–Schwarz gives `α₄ ≤ (√C₁ / (c'' √c_M)) * (r / R)^{1 + c₁ / 2}` (with `c₄ = c₁ / 2 > 0`). -/
theorem garban_cauchy_schwarz_bound {M : ℕ} {α₄ c'' C₁ c_M r R c₁ sum_EZ sum_EZ2 : ℝ}
    (hM : 0 < M) (hc'' : 0 < c'') (hC₁ : 0 < C₁) (hcM : 0 < c_M)
    (hr : 0 < r) (hR : 0 < R) (hα : 0 ≤ α₄)
    (hM_ge : c_M * (R / r) ^ 2 ≤ (M : ℝ))
    (hlower : (M : ℝ) * (c'' * α₄) ≤ sum_EZ)
    (hCS : sum_EZ ^ 2 ≤ sum_EZ2)
    (hortho : sum_EZ2 ≤ (M : ℝ) * (C₁ * (r / R) ^ c₁)) :
    α₄ ≤ (Real.sqrt C₁ / (c'' * Real.sqrt c_M)) * (r / R) ^ (1 + c₁ / 2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrR_pos : 0 < r / R := div_pos hr hR
  have hsq : ((M : ℝ) * (c'' * α₄)) ^ 2 ≤ (M : ℝ) * (C₁ * (r / R) ^ c₁) := by
    have h0 : 0 ≤ (M : ℝ) * (c'' * α₄) := by positivity
    nlinarith
  have hdivM : (M : ℝ) * (c'' * α₄) ^ 2 ≤ C₁ * (r / R) ^ c₁ := by
    nlinarith
  have hsub : c_M * (R / r) ^ 2 * (c'' * α₄) ^ 2 ≤ C₁ * (r / R) ^ c₁ := by
    have hnn : 0 ≤ (c'' * α₄) ^ 2 := sq_nonneg _
    nlinarith
  have hpow_eq : ((r / R) ^ (1 + c₁ / 2)) ^ 2 = (r / R) ^ 2 * (r / R) ^ c₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hrR_pos)]
    have hexp : (1 + c₁ / 2) * (2 : ℕ) = (2 : ℝ) + c₁ := by push_cast; ring
    rw [hexp, Real.rpow_add hrR_pos, Real.rpow_two]
  have hRHS_sq :
      ((Real.sqrt C₁ / (c'' * Real.sqrt c_M)) * (r / R) ^ (1 + c₁ / 2)) ^ 2 =
      (C₁ / (c'' ^ 2 * c_M)) * ((r / R) ^ 2 * (r / R) ^ c₁) := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hC₁), Real.sq_sqrt (le_of_lt hcM),
      hpow_eq]
  have hα_sq : α₄ ^ 2 ≤ ((Real.sqrt C₁ / (c'' * Real.sqrt c_M)) * (r / R) ^ (1 + c₁ / 2)) ^ 2 := by
    rw [hRHS_sq]
    have hRr_inv : (R / r) ^ 2 * (r / R) ^ 2 = 1 := by
      field_simp [ne_of_gt hr, ne_of_gt hR]
    have hden : 0 < c'' ^ 2 * c_M := by positivity
    have h1 : (c'' ^ 2 * c_M) * α₄ ^ 2 ≤ C₁ * ((r / R) ^ 2 * (r / R) ^ c₁) := by
      have h2 := mul_le_mul_of_nonneg_right hsub (sq_nonneg (r / R))
      have hL : c_M * (R / r) ^ 2 * (c'' * α₄) ^ 2 * (r / R) ^ 2 =
          (c'' ^ 2 * c_M) * α₄ ^ 2 * ((R / r) ^ 2 * (r / R) ^ 2) := by ring
      rw [hL, hRr_inv, mul_one] at h2
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  have hRHS_nn : 0 ≤ (Real.sqrt C₁ / (c'' * Real.sqrt c_M)) * (r / R) ^ (1 + c₁ / 2) := by
    positivity
  nlinarith

/-! ### 3. Lemma 2.22 (`lem:mixed-four-arm`): Hölder Exponent Boost -/

/-- Choice of Hölder exponent in the proof of Lemma 2.22. -/
theorem mixed_four_arm_holder_exponent {c₄ : ℝ} (hc₄ : 0 < c₄) :
    ∃ q c_mix : ℝ, 1 < q ∧ 0 < c_mix ∧ (1 + c₄) * (1 - 1 / q) = 1 + c_mix := by
  let q : ℝ := 2 * (1 + c₄) / c₄
  have hq : 1 < q := by
    rw [one_lt_div hc₄]
    linarith
  refine ⟨q, c₄ / 2, hq, by linarith, ?_⟩
  have hq_ne : q ≠ 0 := ne_of_gt (by linarith)
  have h1c : 1 + c₄ ≠ 0 := by linarith
  simp only [q]
  field_simp [ne_of_gt hc₄, h1c]
  ring

/-! ### 4. Lemma 2.23 (`lem:near-return`): Local Near-Return Bound from Reimer + 5-Arm + 1-Arm -/

/-- **Lemma 2.23 (`lem:near-return`)**:
From Reimer's inequality (`ReimerInequality T halfParam`), the 5-arm upper bound
`α₅(r, R) ≤ C₅ (r / R)^2` (Proposition 2.17(1)), and the 1-arm upper bound
`α₁(r, R) ≤ C₁ (r / R)^{c₁}` (Proposition 2.14(1)), the purely local event
`nearReturnWitness T x s S` satisfies
`ℙ(nearReturnWitness T x s S) ≤ C (s / S)^{2 + c₁}` for all `r₀ ≤ s < S`. -/
theorem near_return_witness_bound (T : PeriodicTriangulation)
    (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    {r₅ C₅ C₁ c₁ : ℝ} (hr₅ : 1 ≤ r₅) (hC₅ : 0 < C₅) (_hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (h5 : ∀ {x : ℂ} {r R : ℝ}, r₅ ≤ r → r < R →
      (T.critMeasure).real (armEvent T word5Poly x r R) ≤ C₅ * (r / R) ^ 2)
    (h5d : ∀ {x : ℂ} {r R : ℝ}, r₅ ≤ r → r < R →
      (T.critMeasure).real (armEvent T word5PolyDual x r R) ≤ C₅ * (r / R) ^ 2)
    (h1B : ∀ {x : ℂ} {r R : ℝ}, r₅ ≤ r → r < R →
      (T.critMeasure).real (armEvent T word1B x r R) ≤ C₁ * (r / R) ^ c₁)
    (h1W : ∀ {x : ℂ} {r R : ℝ}, r₅ ≤ r → r < R →
      (T.critMeasure).real (armEvent T word1W x r R) ≤ C₁ * (r / R) ^ c₁)
    (hfin : ∀ (x : ℂ) (r R : ℝ), ∃ S_fin : Finset T.V,
      DependsOnFinset (armEvent T word5Poly x r R) S_fin ∧
      DependsOnFinset (armEvent T word5PolyDual x r R) S_fin ∧
      DependsOnFinset (armEvent T word1B x r R) S_fin ∧
      DependsOnFinset (armEvent T word1W x r R) S_fin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℂ) {s S : ℝ}, r₅ ≤ s → s < S →
      (T.critMeasure).real (nearReturnWitness T x s S) ≤ C * (s / S) ^ (2 + c₁) := by
  let C : ℝ := max ((40 : ℝ) ^ (2 + c₁)) (2 * C₅ * C₁ * (36 : ℝ) ^ (2 + c₁))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro x s S hs hsS
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs
  have hS_pos : 0 < S := lt_trans hs_pos hsS
  have hsS_pos : 0 < s / S := div_pos hs_pos hS_pos
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure; infer_instance
  unfold nearReturnWitness
  split_ifs with hshort
  · -- Case `S < 40 * s`: trivial bound `1 ≤ 40^(2 + c₁) * (s / S)^(2 + c₁)`
    simp only [probReal_univ]
    have h40 : (1 : ℝ) / 40 ≤ s / S := by
      rw [div_le_div_iff₀ (by norm_num) hS_pos]
      linarith
    have hpow : (1 / 40 : ℝ) ^ (2 + c₁) ≤ (s / S) ^ (2 + c₁) :=
      Real.rpow_le_rpow (by norm_num) h40 (by linarith)
    have hinv : (40 : ℝ) ^ (2 + c₁) * (1 / 40 : ℝ) ^ (2 + c₁) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hle1 : 1 ≤ (40 : ℝ) ^ (2 + c₁) * (s / S) ^ (2 + c₁) := by
      calc (1 : ℝ) = (40 : ℝ) ^ (2 + c₁) * (1 / 40 : ℝ) ^ (2 + c₁) := hinv.symm
        _ ≤ (40 : ℝ) ^ (2 + c₁) * (s / S) ^ (2 + c₁) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    exact le_trans hle1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- Case `40 * s ≤ S`: apply union bound + Reimer + 5-arm + 1-arm!
    have hshort' : 40 * s ≤ S := not_lt.mp hshort
    have h6s_ge : r₅ ≤ 6 * s := by linarith
    have h6s_lt : 6 * s < S / 6 := by linarith
    rcases hfin x (6 * s) (S / 6) with ⟨S_fin, d5, d5d, d1B, d1W⟩
    have hunion := measureReal_union_le (μ := T.critMeasure)
      (s₁ := disjointOccur (armEvent T word5Poly x (6 * s) (S / 6))
                           (armEvent T word1B x (6 * s) (S / 6)))
      (s₂ := disjointOccur (armEvent T word5PolyDual x (6 * s) (S / 6))
                           (armEvent T word1W x (6 * s) (S / 6)))
    have hR1 := hReimer _ _ S_fin d5 d1B
    have hR2 := hReimer _ _ S_fin d5d d1W
    have h5b := h5 (x := x) h6s_ge h6s_lt
    have h5db := h5d (x := x) h6s_ge h6s_lt
    have h1Bb := h1B (x := x) h6s_ge h6s_lt
    have h1Wb := h1W (x := x) h6s_ge h6s_lt
    have hnn1 : 0 ≤ (T.critMeasure).real (armEvent T word1B x (6 * s) (S / 6)) :=
      ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ (T.critMeasure).real (armEvent T word1W x (6 * s) (S / 6)) :=
      ENNReal.toReal_nonneg
    have hp1 : (T.critMeasure).real (armEvent T word5Poly x (6 * s) (S / 6)) *
        (T.critMeasure).real (armEvent T word1B x (6 * s) (S / 6)) ≤
        (C₅ * (6 * s / (S / 6)) ^ 2) * (C₁ * (6 * s / (S / 6)) ^ c₁) :=
      mul_le_mul h5b h1Bb hnn1 (by positivity)
    have hp2 : (T.critMeasure).real (armEvent T word5PolyDual x (6 * s) (S / 6)) *
        (T.critMeasure).real (armEvent T word1W x (6 * s) (S / 6)) ≤
        (C₅ * (6 * s / (S / 6)) ^ 2) * (C₁ * (6 * s / (S / 6)) ^ c₁) :=
      mul_le_mul h5db h1Wb hnn2 (by positivity)
    have hratio : 6 * s / (S / 6) = 36 * (s / S) := by ring
    have hprod_eq :
        2 * ((C₅ * (6 * s / (S / 6)) ^ 2) * (C₁ * (6 * s / (S / 6)) ^ c₁)) =
        (2 * C₅ * C₁ * (36 : ℝ) ^ (2 + c₁)) * (s / S) ^ (2 + c₁) := by
      rw [hratio]
      have hpow : (36 * (s / S)) ^ 2 * (36 * (s / S)) ^ c₁ =
          (36 : ℝ) ^ (2 + c₁) * (s / S) ^ (2 + c₁) := by
        rw [← Real.rpow_two, ← Real.rpow_add (by positivity : (0 : ℝ) < 36 * (s / S)),
            Real.mul_rpow (by norm_num) (le_of_lt hsS_pos)]
      calc 2 * ((C₅ * (36 * (s / S)) ^ 2) * (C₁ * (36 * (s / S)) ^ c₁))
          = (2 * C₅ * C₁) * ((36 * (s / S)) ^ 2 * (36 * (s / S)) ^ c₁) := by ring
        _ = (2 * C₅ * C₁) * ((36 : ℝ) ^ (2 + c₁) * (s / S) ^ (2 + c₁)) := by rw [hpow]
        _ = (2 * C₅ * C₁ * (36 : ℝ) ^ (2 + c₁)) * (s / S) ^ (2 + c₁) := by ring
    have hbound : (T.critMeasure).real
        (disjointOccur (armEvent T word5Poly x (6 * s) (S / 6))
                       (armEvent T word1B x (6 * s) (S / 6)) ∪
         disjointOccur (armEvent T word5PolyDual x (6 * s) (S / 6))
                       (armEvent T word1W x (6 * s) (S / 6))) ≤
        (2 * C₅ * C₁ * (36 : ℝ) ^ (2 + c₁)) * (s / S) ^ (2 + c₁) := by
      unfold PeriodicTriangulation.critMeasure at hunion hp1 hp2 ⊢
      linarith
    exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end PercolationRSW
