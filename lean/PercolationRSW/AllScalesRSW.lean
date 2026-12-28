-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.HarrisFKG
public import PercolationRSW.FiniteBessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Section 2.2: Bounded Aspect Ratio and All-Scales Euclidean RSW (Theorem 1.1(1))

Proves the analytic, probabilistic, and Bessel-energy arguments of Section 2.2.
- **Proposition 2.11 (`prop:br-large-rectangles`)**: Large rectangles `LR_20` from
  `BollobasRiordanLR T` (see `vertexLR_of_colouring`).
- **Lemma 2.12 (`lem:bounded-aspect-ratio`)**:
  - Step 1: Four-crossing FKG + `Λ`-invariance + color-swap + disjoint-annulus independence
    gives `ℙ(E₁ ∩ E₂) ≥ c^8`.
  - Step 3: Finite Bessel energy bound (`finite_bessel_V` + `norm_pCoeff_sq_add_norm_qCoeff_sq_le`)
    and discretization bound yield the uniform aspect-ratio bound `1 / C₀ ≤ m / n ≤ C₀`.
- **Theorem 2.13 (`thm:all-scales-rsw`, Theorem 1.1(1))**:
  - Scale window (eq. (2.10)): `r / (100 C₀^{3/2}) ≤ n ≤ m ≤ r / 100` and `20 m ≤ r / 5`.
  - Staircase FKG lower bound `ℙ(H_B(R)) ≥ min(c^{2K}, 1/2)`.
  - Planar complementarity upper bound `ℙ(H_B(R)) ≤ 1 - c(1/ρ, T)`.
  - Annulus circuit bound `ℙ(AnnulusCircuitEvent T true x r (2r)) ≥ c(7, T)^4 > 0`.
-/

namespace PercolationRSW

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. Proposition 2.11 (`prop:br-large-rectangles`) -/

/-- **Proposition 2.11 (`prop:br-large-rectangles`)**: Large rectangles `LR_20` on any periodic
planar triangulation `T` from Bollobás–Riordan (2010). -/
theorem br_large_rectangles (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T) :
    ∃ c : ℝ, 0 < c ∧
      ∀ L : ℝ, 100 * (T.dMax + T.dLambda) ≤ L →
        ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
          ∃ m n θ : ℝ, L ≤ m ∧ L ≤ n ∧ m * n = A ∧ 0 ≤ θ ∧ θ < Real.pi ∧
            c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n ∧
            c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n) :=
  hBR 20 (by norm_num)

/-! ### 2. Lemma 2.12 (`lem:bounded-aspect-ratio`) -/

/-- **Lemma 2.12, Step 1 (eq. (2.9))**. Let `E₁` and `E₂` depend on disjoint finite vertex sets
`S₁` and `S₂`, respectively. Suppose four increasing events on `S₁` together imply `E₁`, and four
decreasing events on `S₂` together imply `E₂`. If each of the eight events has probability
`≥ c ≥ 0` under the critical measure, then `ℙ(E₁ ∩ E₂) ≥ c^8`. -/
private lemma finset_pow_le_prod {ι : Type*} [DecidableEq ι] (I : Finset ι) {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ I, c ≤ f i) : c ^ I.card ≤ ∏ i ∈ I, f i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a I)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha' ih' (by positivity) (le_trans hc ha')

theorem bounded_aspect_ratio_step1 (T : PeriodicTriangulation) {c : ℝ} (hc : 0 ≤ c)
    {E₁ E₂ : Set (T.V → Bool)} {S₁ S₂ : Finset T.V} (hdisj : Disjoint S₁ S₂)
    (hE₁_dep : DependsOnFinset E₁ S₁) (hE₂_dep : DependsOnFinset E₂ S₂)
    (B : Fin 4 → Set (T.V → Bool)) (W : Fin 4 → Set (T.V → Bool))
    (hB_up : ∀ i, IsUpperSet (B i)) (hB_dep : ∀ i, DependsOnFinset (B i) S₁)
    (hB_prob : ∀ i, c ≤ (T.critMeasure).real (B i))
    (hB_imp : (⋂ i : Fin 4, B i) ⊆ E₁)
    (hW_lo : ∀ i, IsLowerSet (W i)) (hW_dep : ∀ i, DependsOnFinset (W i) S₂)
    (hW_prob : ∀ i, c ≤ (T.critMeasure).real (W i))
    (hW_imp : (⋂ i : Fin 4, W i) ⊆ E₂) :
    c ^ 8 ≤ (T.critMeasure).real (E₁ ∩ E₂) := by
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  have hE₁ : c ^ 4 ≤ (T.critMeasure).real E₁ := by
    have hfkg := harris_fkg_finset T PeriodicTriangulation.halfParam Finset.univ B S₁
      (fun i _ => hB_up i) (fun i _ => hB_dep i)
    have hprod : c ^ 4 ≤ ∏ i : Fin 4, (T.critMeasure).real (B i) := by
      simpa using finset_pow_le_prod (Finset.univ : Finset (Fin 4)) hc (fun i _ => hB_prob i)
    have hInter : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), B i) = ⋂ i : Fin 4, B i := by
      ext ω; simp
    rw [hInter] at hfkg
    exact le_trans hprod (le_trans hfkg (measureReal_mono hB_imp))
  have hE₂ : c ^ 4 ≤ (T.critMeasure).real E₂ := by
    let W' : Fin 4 → Set (T.V → Bool) := fun i => flipConfig ⁻¹' W i
    have hW'_up : ∀ i, IsUpperSet (W' i) := by
      intro i ω₁ ω₂ hle hmem
      have hflip : flipConfig ω₂ ≤ flipConfig ω₁ := by
        intro v
        have hv := hle v
        cases h1 : ω₁ v <;> cases h2 : ω₂ v <;> simp [flipConfig, h1, h2] at hv ⊢
        exact hv
      exact hW_lo i hflip hmem
    have hW'_dep : ∀ i, DependsOnFinset (W' i) S₂ := by
      intro i ω₁ ω₂ hEq
      exact hW_dep i (flipConfig ω₁) (flipConfig ω₂) fun v hv => by simp [flipConfig, hEq v hv]
    have hW'_prob : ∀ i, c ≤ (T.critMeasure).real (W' i) := by
      intro i
      rw [critMeasure_flip_eq T (hW_dep i)]
      exact hW_prob i
    have hfkg := harris_fkg_finset T PeriodicTriangulation.halfParam Finset.univ W' S₂
      (fun i _ => hW'_up i) (fun i _ => hW'_dep i)
    have hprod : c ^ 4 ≤ ∏ i : Fin 4, (T.critMeasure).real (W' i) := by
      simpa using finset_pow_le_prod (Finset.univ : Finset (Fin 4)) hc (fun i _ => hW'_prob i)
    have hInter : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), W' i) =
        flipConfig ⁻¹' (⋂ i : Fin 4, W i) := by
      ext ω; simp [W']
    rw [hInter] at hfkg
    have hW_inter_dep : DependsOnFinset (⋂ i : Fin 4, W i) S₂ := by
      intro ω₁ ω₂ hEq
      simp only [Set.mem_iInter]
      exact forall_congr' fun i => hW_dep i ω₁ ω₂ hEq
    change _ ≤ (T.critMeasure).real _ at hfkg
    rw [critMeasure_flip_eq T hW_inter_dep] at hfkg
    exact le_trans hprod (le_trans hfkg (measureReal_mono hW_imp))
  rw [PeriodicTriangulation.critMeasure,
    percMeasure_inter_eq_mul_of_disjoint T PeriodicTriangulation.halfParam hdisj hE₁_dep hE₂_dep]
  have hc4 : 0 ≤ c ^ 4 := by positivity
  calc c ^ 8 = c ^ 4 * c ^ 4 := by ring
    _ ≤ (T.critMeasure).real E₁ * (T.critMeasure).real E₂ :=
        mul_le_mul hE₁ hE₂ hc4 (le_trans hc4 hE₁)

/-- **Lemma 2.12, Step 3 (Bessel energy bound on `T_sph` for test function `f`)**:
From `finite_bessel_V` (Corollary 2.6) and `norm_pCoeff_sq_add_norm_qCoeff_sq_le` (Lemma 2.5),
if `‖f t‖ ≤ M_f`, every triangle `t ∈ supp` has `triDiam ≤ dMax`, and `supp.card ≤ K`, then
`E_sph ∑_λ |V_λ(f)|^2 ≤ 6 * dMax^2 * M_f^2 * K`. -/
theorem bounded_aspect_ratio_bessel_upper (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (f : T.F → ℂ) (supp : Finset T.F) (M_f dMax : ℝ)
    (hMf : 0 ≤ M_f) (hd : 0 ≤ dMax)
    (hsupp : ∀ t ∈ P.Fpl, t ∉ supp → f t = 0)
    (hf_bound : ∀ t ∈ P.Fpl, ‖f t‖ ≤ M_f)
    (hd_bound : ∀ t ∈ P.Fpl, triDiam (fun j => P.embed (T.verts t j)) ≤ dMax) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Vfield P f ω lam‖ ^ 2 ≤
      6 * dMax ^ 2 * M_f ^ 2 * (supp.card : ℝ) := by
  have hb := finite_bessel_V T P f
  have hsum :
      ∑ t ∈ P.Fpl, ‖f t‖ ^ 2 *
        (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
         ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) ≤
      ∑ t ∈ supp, (4 * dMax ^ 2 * M_f ^ 2) := by
    have h1 :
        ∑ t ∈ P.Fpl, ‖f t‖ ^ 2 *
          (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
           ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) =
        ∑ t ∈ P.Fpl ∩ supp, ‖f t‖ ^ 2 *
          (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
           ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro t ht hnot
      have hts : t ∉ supp := fun h => hnot (Finset.mem_inter.mpr ⟨ht, h⟩)
      simp [hsupp t ht hts]
    rw [h1]
    calc ∑ t ∈ P.Fpl ∩ supp, ‖f t‖ ^ 2 *
            (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
             ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2)
        ≤ ∑ t ∈ P.Fpl ∩ supp, (4 * dMax ^ 2 * M_f ^ 2) := by
          apply Finset.sum_le_sum
          intro t ht
          have htP := (Finset.mem_inter.mp ht).1
          have hnorm := hf_bound t htP
          have hdiam := hd_bound t htP
          have hpq := norm_pCoeff_sq_add_norm_qCoeff_sq_le (fun j => P.embed (T.verts t j))
          have hsqf : ‖f t‖ ^ 2 ≤ M_f ^ 2 := by nlinarith [norm_nonneg (f t)]
          have hsqd : triDiam (fun j => P.embed (T.verts t j)) ^ 2 ≤ dMax ^ 2 := by
            have h0 : 0 ≤ triDiam (fun j => P.embed (T.verts t j)) := by
              unfold triDiam; exact le_trans (norm_nonneg _) (le_max_left _ _)
            nlinarith
          have hsum_le : ‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
              ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 ≤ 4 * dMax ^ 2 := by linarith
          nlinarith [sq_nonneg ‖f t‖]
      _ ≤ ∑ t ∈ supp, (4 * dMax ^ 2 * M_f ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          intro _ _ _; positivity
  have hconst : ∑ _t ∈ supp, (4 * dMax ^ 2 * M_f ^ 2) = 4 * dMax ^ 2 * M_f ^ 2 * (supp.card : ℝ) := by
    simp [mul_comm]
  rw [hconst] at hsum
  linarith

/-- **Lemma 2.12, Step 3 (aspect-ratio conclusion)**:
If `c > 0`, `m ≥ n > 0`, `E` has probability `≥ c^8`, on `E` there is a rim `P` with
`‖V_P(f)‖ ≥ m - C₂ n`, and `E[∑_λ ‖V_λ(f)‖^2] ≤ C₄ m n`, then
`m / n ≤ max (2 * C₂) (max (4 * C₄ / c ^ 8) 1)`. -/
theorem bounded_aspect_ratio_conclusion {c m n C₂ C₄ E_prob E_bessel : ℝ}
    (hc : 0 < c) (hn : 0 < n) (hmn : n ≤ m) (_hC₂ : 0 ≤ C₂) (_hC₄ : 0 ≤ C₄)
    (hprob : c ^ 8 ≤ E_prob)
    (hlower : 2 * C₂ * n ≤ m → E_prob * (m / 2) ^ 2 ≤ E_bessel)
    (hbessel : E_bessel ≤ C₄ * (m * n)) :
    m / n ≤ max (2 * C₂) (max (4 * C₄ / c ^ 8) 1) := by
  by_cases hbig : 2 * C₂ * n ≤ m
  · have h1 := hlower hbig
    have h2 : c ^ 8 * (m / 2) ^ 2 ≤ C₄ * (m * n) := by
      have hm2 : 0 ≤ (m / 2) ^ 2 := sq_nonneg _
      nlinarith
    have hc8 : 0 < c ^ 8 := by positivity
    have hm : 0 < m := lt_of_lt_of_le hn hmn
    have h3 : m / n ≤ 4 * C₄ / c ^ 8 := by
      rw [div_le_div_iff₀ hn hc8]
      nlinarith
    exact le_trans h3 (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hbig' : m < 2 * C₂ * n := not_le.mp hbig
    have h3 : m / n ≤ 2 * C₂ := (div_le_iff₀ hn).mpr (le_of_lt hbig')
    exact le_trans h3 (le_max_left _ _)

/-- **Lemma 2.12, Step 3 (discretization error bound)**:
Given a finite set `E_P` of rim edges whose right-hand triangles lie in a region `K` with
`E_P.card * a_min ≤ Area_K` (`Area_K = 14 m n`), if each edge `e ∈ E_P` satisfies
`‖disc e - cont e‖ ≤ (M_grad / m) * d_max^2`, then
`‖∑ e ∈ E_P, disc e - ∑ e ∈ E_P, cont e‖ ≤ (14 * M_grad * d_max^2 / a_min) * n`. -/
theorem bounded_aspect_ratio_discretization {ι : Type*} (E_P : Finset ι)
    (disc cont : ι → ℂ) {m n M_grad d_max a_min : ℝ}
    (hm : 0 < m) (ha : 0 < a_min) (hM : 0 ≤ M_grad)
    (hcard : (E_P.card : ℝ) * a_min ≤ 14 * m * n)
    (hedge : ∀ e ∈ E_P, ‖disc e - cont e‖ ≤ (M_grad / m) * d_max ^ 2) :
    ‖∑ e ∈ E_P, disc e - ∑ e ∈ E_P, cont e‖ ≤ (14 * M_grad * d_max ^ 2 / a_min) * n := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ e ∈ E_P, (disc e - cont e)‖
      ≤ ∑ e ∈ E_P, ‖disc e - cont e‖ := norm_sum_le E_P _
    _ ≤ ∑ _e ∈ E_P, ((M_grad / m) * d_max ^ 2) := Finset.sum_le_sum hedge
    _ = (E_P.card : ℝ) * ((M_grad / m) * d_max ^ 2) := by simp
    _ ≤ (14 * m * n / a_min) * ((M_grad / m) * d_max ^ 2) := by
        apply mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mpr hcard) (by positivity)
    _ = (14 * M_grad * d_max ^ 2 / a_min) * n := by
        field_simp [ne_of_gt hm, ne_of_gt ha]

/-! ### 3. Theorem 2.13 (`thm:all-scales-rsw`, Theorem 1.1(1)) -/

/-- **Theorem 2.13, scale window (eq. (2.10))**:
Given `C₀ ≥ 1`, `A₀ > 0`, `L > 0`, and `r ≥ 100 * √(C₀ * max A₀ (L^2 * C₀))`, setting
`A = r^2 / (10^4 * C₀)` gives `A₀ ≤ A`, and any `m ≥ n ≥ L` with `m * n = A` and `m / n ≤ C₀`
satisfies `r / (100 * C₀^(3/2)) ≤ n ≤ m ≤ r / 100` and `20 * m ≤ r / 5`. -/
theorem rsw_scale_window {C₀ A₀ L r m n : ℝ}
    (hC₀ : 1 ≤ C₀) (hA₀ : 0 < A₀) (_hL : 0 < L)
    (hr : 100 * Real.sqrt (C₀ * max A₀ (L ^ 2 * C₀)) ≤ r)
    (hm_ge : n ≤ m) (hn_pos : 0 < n)
    (hprod : m * n = r ^ 2 / (10000 * C₀))
    (haspect : m / n ≤ C₀) :
    A₀ ≤ r ^ 2 / (10000 * C₀) ∧
    r / (100 * C₀ ^ (3 / 2 : ℝ)) ≤ n ∧
    m ≤ r / 100 ∧
    20 * m ≤ r / 5 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hmax_pos : 0 ≤ C₀ * max A₀ (L ^ 2 * C₀) := by positivity
  have hr_pos : 0 < r := by
    have h1 : 0 < Real.sqrt (C₀ * max A₀ (L ^ 2 * C₀)) := by
      apply Real.sqrt_pos.mpr
      exact mul_pos hC₀_pos (lt_of_lt_of_le hA₀ (le_max_left _ _))
    linarith
  have hsq : 10000 * (C₀ * max A₀ (L ^ 2 * C₀)) ≤ r ^ 2 := by
    have h1 : (100 * Real.sqrt (C₀ * max A₀ (L ^ 2 * C₀))) ^ 2 ≤ r ^ 2 := by
      nlinarith [Real.sqrt_nonneg (C₀ * max A₀ (L ^ 2 * C₀))]
    rw [mul_pow, Real.sq_sqrt hmax_pos] at h1
    linarith
  have hA_ge : A₀ ≤ r ^ 2 / (10000 * C₀) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10000 * C₀)]
    have hle : A₀ ≤ max A₀ (L ^ 2 * C₀) := le_max_left _ _
    nlinarith
  have hm_pos : 0 < m := lt_of_lt_of_le hn_pos hm_ge
  have hm_sq_le : m ^ 2 ≤ r ^ 2 / 10000 := by
    have h1 : m ≤ C₀ * n := (div_le_iff₀ hn_pos).mp haspect
    have h2 : m ^ 2 ≤ C₀ * (m * n) := by nlinarith
    rw [hprod] at h2
    have h3 : C₀ * (r ^ 2 / (10000 * C₀)) = r ^ 2 / 10000 := by
      field_simp [ne_of_gt hC₀_pos]
    linarith
  have hm_le : m ≤ r / 100 := by
    have h1 : m ^ 2 ≤ (r / 100) ^ 2 := by linarith
    nlinarith
  have h20m : 20 * m ≤ r / 5 := by linarith
  have hn_sq_ge : r ^ 2 / (10000 * C₀ ^ 3) ≤ n ^ 2 := by
    have h1 : m ≤ C₀ * n := (div_le_iff₀ hn_pos).mp haspect
    have h2 : r ^ 2 / (10000 * C₀) ≤ C₀ * n ^ 2 := by nlinarith
    have h3 : r ^ 2 / (10000 * C₀ ^ 3) ≤ r ^ 2 / (10000 * C₀ ^ 2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      have : C₀ ^ 2 ≤ C₀ ^ 3 := by nlinarith
      linarith
    have h4 : r ^ 2 / (10000 * C₀ ^ 2) ≤ n ^ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10000 * C₀ ^ 2)]
      have h5 : r ^ 2 ≤ C₀ * n ^ 2 * (10000 * C₀) := by
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 10000 * C₀)).mp h2
      nlinarith
    exact le_trans h3 h4
  have hC₀_pow : (C₀ ^ (3 / 2 : ℝ)) ^ 2 = C₀ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hC₀_pos)]
    norm_num
  have hn_ge : r / (100 * C₀ ^ (3 / 2 : ℝ)) ≤ n := by
    have hden_pos : 0 < 100 * C₀ ^ (3 / 2 : ℝ) := by positivity
    have hsq_eq : (r / (100 * C₀ ^ (3 / 2 : ℝ))) ^ 2 = r ^ 2 / (10000 * C₀ ^ 3) := by
      rw [div_pow, mul_pow, hC₀_pow]
      ring
    nlinarith [div_nonneg (le_of_lt hr_pos) (le_of_lt hden_pos)]
  exact ⟨hA_ge, hn_ge, hm_le, h20m⟩

/-- **Theorem 2.13, staircase FKG gluing + planar complementarity upper bound**:
Given a finite family of `N ≤ 2 K` increasing crossing events on a finite vertex set `S`, each
having probability `≥ c > 0`, whose intersection implies `H_B(R)`, and given disjointness of
`H_B(R)` and `V_W(R)` (straight-edge planarity), we obtain:
1. `min (c ^ (2 * K)) (1 / 2) ≤ ℙ(H_B(R))`,
2. If `c_dual ≤ ℙ(V_B(R))`, then `ℙ(H_B(R)) ≤ 1 - c_dual`. -/
theorem rsw_staircase_and_upper (T : PeriodicTriangulation)
    {c c_dual : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {K N : ℕ} (hNK : N ≤ 2 * K)
    {H_B V_B V_W : Set (T.V → Bool)} {S : Finset T.V}
    (E : Fin N → Set (T.V → Bool))
    (hE_up : ∀ i, IsUpperSet (E i))
    (hE_dep : ∀ i, DependsOnFinset (E i) S)
    (hE_prob : ∀ i, c ≤ (T.critMeasure).real (E i))
    (hE_imp : (⋂ i : Fin N, E i) ⊆ H_B)
    (_hHB_dep : DependsOnFinset H_B S)
    (hVB_dep : DependsOnFinset V_B S)
    (hVW_eq : V_W = flipConfig ⁻¹' V_B)
    (hdisj : Disjoint H_B V_W)
    (hVB_prob : c_dual ≤ (T.critMeasure).real V_B) :
    min (c ^ (2 * K)) (1 / 2) ≤ (T.critMeasure).real H_B ∧
    (T.critMeasure).real H_B ≤ 1 - c_dual := by
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  constructor
  · have hfkg := harris_fkg_finset T PeriodicTriangulation.halfParam Finset.univ E S
      (fun i _ => hE_up i) (fun i _ => hE_dep i)
    have hInter : (⋂ i ∈ (Finset.univ : Finset (Fin N)), E i) = ⋂ i : Fin N, E i := by
      ext ω; simp
    rw [hInter] at hfkg
    have hprod : c ^ N ≤ ∏ i : Fin N, (T.critMeasure).real (E i) := by
      simpa using finset_pow_le_prod (Finset.univ : Finset (Fin N)) (le_of_lt hc0) (fun i _ => hE_prob i)
    have hpow : c ^ (2 * K) ≤ c ^ N := pow_le_pow_of_le_one (le_of_lt hc0) hc1 hNK
    exact le_trans (min_le_left _ _) (le_trans hpow (le_trans hprod (le_trans hfkg (measureReal_mono hE_imp))))
  · have hVW_prob : c_dual ≤ (T.critMeasure).real V_W := by
      rw [hVW_eq, critMeasure_flip_eq T hVB_dep]
      exact hVB_prob
    have hsub : H_B ⊆ V_Wᶜ := fun ω hω hV => Set.disjoint_left.mp hdisj hω hV
    have hVW_meas : MeasurableSet V_W := by
      have hVW_dep : DependsOnFinset V_W S := by
        rw [hVW_eq]; intro ω₁ ω₂ hEq
        exact hVB_dep (flipConfig ω₁) (flipConfig ω₂) fun v hv => by simp [flipConfig, hEq v hv]
      have hpre : V_W = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ V_W} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact hVW_dep ω _ fun v hv => by simp [extendFalse, hv, Finset.restrict]
      rw [hpre]
      exact (Finset.measurable_restrict S) MeasurableSet.of_discrete
    have hle := measureReal_mono (μ := T.critMeasure) hsub
    rw [measureReal_compl hVW_meas, probReal_univ] at hle
    linarith

/-- **Theorem 2.13, annulus circuit corollary**:
From 4 overlapping aspect-ratio-7 rectangle crossings each having probability `≥ c7 > 0` whose
intersection implies `AnnulusCircuitEvent T true x r (2r)`, Harris–FKG yields
`c7^4 ≤ ℙ(AnnulusCircuitEvent T true x r (2r))`. -/
theorem rsw_annulus_circuit_of_four_rects (T : PeriodicTriangulation) (x : ℂ) (r : ℝ)
    {c7 : ℝ} (hc7 : 0 ≤ c7) {S : Finset T.V}
    (E : Fin 4 → Set (T.V → Bool))
    (hE_up : ∀ i, IsUpperSet (E i))
    (hE_dep : ∀ i, DependsOnFinset (E i) S)
    (hE_prob : ∀ i, c7 ≤ (T.critMeasure).real (E i))
    (hE_imp : (⋂ i : Fin 4, E i) ⊆ AnnulusCircuitEvent T true x r (2 * r)) :
    c7 ^ 4 ≤ (T.critMeasure).real (AnnulusCircuitEvent T true x r (2 * r)) := by
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  have hfkg := harris_fkg_finset T PeriodicTriangulation.halfParam Finset.univ E S
    (fun i _ => hE_up i) (fun i _ => hE_dep i)
  have hInter : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), E i) = ⋂ i : Fin 4, E i := by
    ext ω; simp
  rw [hInter] at hfkg
  have hprod : c7 ^ 4 ≤ ∏ i : Fin 4, (T.critMeasure).real (E i) := by
    simpa using finset_pow_le_prod (Finset.univ : Finset (Fin 4)) hc7 (fun i _ => hE_prob i)
  exact le_trans hprod (le_trans hfkg (measureReal_mono hE_imp))

end PercolationRSW
