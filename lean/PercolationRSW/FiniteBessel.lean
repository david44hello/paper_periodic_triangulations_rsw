-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.FiniteOrthogonality

@[expose] public section

/-!
# Corollary 2.6: Finite Bessel Identities

Proves Corollary 2.6 (`cor:finite-bessel`) from Section 2.1 directly from
Proposition 2.4 (`finite_orthogonality`, `expected_sum_Zval_mul_conj`) and Lemma 2.5
(`triangle_area_identity`):
- eq. (2.5): `E_sph ∑_λ |U_λ(g)|^2 = (3/4) ∑_{t ∈ F_pl} |g(t) p_t|^2`
- eq. (2.6): `E_sph ∑_λ |Q_λ(g)|^2 = (3/4) ∑_{t ∈ F_pl} |g(t) q_t|^2`
- eq. (2.7): `E_sph ∑_λ U_λ(g) Q_λ(h) = (3/4) ∑_{t ∈ F_pl} g(t) h(t) p_t q_t`
- eq. (2.8): `E_sph ∑_λ |V_λ(g)|^2 ≤ (3/2) ∑_{t ∈ F_pl} |g(t)|^2 (|p_t|^2 + |q_t|^2)`
- area identity: `E_sph ∑_λ Re((V_λ(g) - 2 Q_λ(g)) conj(V_λ(g))) = √3 ∑_{t ∈ F_pl} Area(t) |g(t)|^2`
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate
open FiniteSphericalTriangulation

/-- Bilinear expectation identity from Proposition 2.4 (`finite_orthogonality` and
`expected_sum_Zval_mul_conj`): for any `a b : T.F → ℂ`,
`E_sph ∑_λ (∑_{t ∈ F_pl} a t (Z_t)_λ) (∑_{u ∈ F_pl} b u conj((Z_u)_λ)) = (3/4) ∑_{t ∈ F_pl} a t b t`. -/
theorem finite_bessel_bilinear (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (a b : T.F → ℂ) :
    ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        (∑ t ∈ P.Fpl, a t * T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) *
        (∑ u ∈ P.Fpl, b u * starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
      (3 / 4 : ℂ) * ∑ t ∈ P.Fpl, a t * b t := by
  have hexp :
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        (∑ t ∈ P.Fpl, a t * T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) *
        (∑ u ∈ P.Fpl, b u * starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
      ∑ t ∈ P.Fpl, ∑ u ∈ P.Fpl, a t * b u *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
          T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
          starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u) := by
    have h1 : ∀ (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)),
        (∑ t ∈ P.Fpl, a t * T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) *
        (∑ u ∈ P.Fpl, b u * starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
        ∑ t ∈ P.Fpl, ∑ u ∈ P.Fpl, a t * b u *
          (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) := by
      intro ω lam
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    simp_rw [h1]
    have h2 : ∀ ω,
        ∑ lam ∈ T.labelsOf ω, ∑ t ∈ P.Fpl, ∑ u ∈ P.Fpl,
          a t * b u * (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
        ∑ t ∈ P.Fpl, ∑ u ∈ P.Fpl, ∑ lam ∈ T.labelsOf ω,
          a t * b u * (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) := by
      intro ω
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
  rw [hexp, Finset.mul_sum]
  have hterm : ∀ t ∈ P.Fpl,
      ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ P.Fpl, a t * b u *
          ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
            T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u) =
      (3 / 4 : ℂ) * (a t * b t) := by
    intro t ht
    rw [Finset.mul_sum]
    have hinner : ∀ u ∈ P.Fpl,
        ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
          (a t * b u * ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
            T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
        if u = t then (3 / 4 : ℂ) * (a t * b t) else 0 := by
      intro u _
      have hcomm :
          ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
            (a t * b u * ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
              T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
              starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
          a t * b u * (((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
            ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
              T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
              starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) := by ring
      rw [hcomm, expected_sum_Zval_mul_conj, finite_orthogonality]
      by_cases hut : u = t
      · subst hut; simp; ring
      · have htu : t ≠ u := Ne.symm hut
        simp [hut, htu]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' P.Fpl t]
    simp [ht]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Corollary 2.6 (`cor:finite-bessel`), eq. (2.5)**:
`E_sph ∑_λ |U_λ(g)|^2 = (3/4) ∑_{t ∈ F_pl} |g(t) p_t|^2`. -/
theorem finite_bessel_U (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2 =
      (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖g t * pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 := by
  let a : T.F → ℂ := fun t => g t * pCoeff (fun j => P.embed (T.verts t j))
  have hb := congrArg Complex.re (finite_bessel_bilinear T P a (fun t => starRingEnd ℂ (a t)))
  have hLHS : ((((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        (∑ t ∈ P.Fpl, a t * T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) *
        (∑ u ∈ P.Fpl, starRingEnd ℂ (a u) *
          starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u))).re) =
      (1 / (2 ^ Fintype.card T.V : ℝ)) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hconj : (∑ u ∈ P.Fpl, starRingEnd ℂ (a u) *
        starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
        starRingEnd ℂ (T.Ufield P g ω lam) := by
      unfold Ufield
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [a, map_mul]
    have hU : (∑ t ∈ P.Fpl, a t * T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) =
        T.Ufield P g ω lam := rfl
    rw [hU, hconj, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hRHS : (((3 / 4 : ℂ) * ∑ t ∈ P.Fpl, a t * starRingEnd ℂ (a t)).re) =
      (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖a t‖ ^ 2 := by
    have h34 : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    rw [h34, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hLHS, hRHS] at hb
  exact hb

/-- **Corollary 2.6 (`cor:finite-bessel`), eq. (2.6)**:
`E_sph ∑_λ |Q_λ(g)|^2 = (3/4) ∑_{t ∈ F_pl} |g(t) q_t|^2`. -/
theorem finite_bessel_Q (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2 =
      (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖g t * qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 := by
  let b : T.F → ℂ := fun t => g t * qCoeff (fun j => P.embed (T.verts t j))
  have hb := congrArg Complex.re (finite_bessel_bilinear T P (fun t => starRingEnd ℂ (b t)) b)
  have hLHS : ((((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        (∑ t ∈ P.Fpl, starRingEnd ℂ (b t) * T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) *
        (∑ u ∈ P.Fpl, b u *
          starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u))).re) =
      (1 / (2 ^ Fintype.card T.V : ℝ)) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hconj : (∑ t ∈ P.Fpl, starRingEnd ℂ (b t) *
        T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) =
        starRingEnd ℂ (T.Qfield P g ω lam) := by
      unfold Qfield
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [b, map_mul, Complex.conj_conj]
    have hQ : (∑ u ∈ P.Fpl, b u *
        starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) =
        T.Qfield P g ω lam := rfl
    rw [hQ, hconj, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hRHS : (((3 / 4 : ℂ) * ∑ t ∈ P.Fpl, starRingEnd ℂ (b t) * b t).re) =
      (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖b t‖ ^ 2 := by
    have h34 : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    rw [h34, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hLHS, hRHS] at hb
  exact hb

/-- **Corollary 2.6 (`cor:finite-bessel`), eq. (2.7)**:
`E_sph ∑_λ U_λ(g) Q_λ(h) = (3/4) ∑_{t ∈ F_pl} g(t) h(t) p_t q_t`. -/
theorem finite_bessel_UQ (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g h : T.F → ℂ) :
    ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, T.Ufield P g ω lam * T.Qfield P h ω lam =
      (3 / 4 : ℂ) * ∑ t ∈ P.Fpl,
        g t * h t * pCoeff (fun j => P.embed (T.verts t j)) *
          qCoeff (fun j => P.embed (T.verts t j)) := by
  have hb := finite_bessel_bilinear T P
    (fun t => g t * pCoeff (fun j => P.embed (T.verts t j)))
    (fun u => h u * qCoeff (fun j => P.embed (T.verts u j)))
  have hLHS :
      ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, T.Ufield P g ω lam * T.Qfield P h ω lam =
      ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
          (∑ t ∈ P.Fpl, (g t * pCoeff (fun j => P.embed (T.verts t j))) *
            T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) *
          (∑ u ∈ P.Fpl, (h u * qCoeff (fun j => P.embed (T.verts u j))) *
            starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u)) := rfl
  rw [hLHS, hb]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Corollary 2.6 (`cor:finite-bessel`), eq. (2.8)**:
`E_sph ∑_λ |V_λ(g)|^2 ≤ (3/2) ∑_{t ∈ F_pl} |g(t)|^2 (|p_t|^2 + |q_t|^2)`. -/
theorem finite_bessel_V (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Vfield P g ω lam‖ ^ 2 ≤
      (3 / 2 : ℝ) * ∑ t ∈ P.Fpl,
        ‖g t‖ ^ 2 * (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
          ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) := by
  have hpt : ∀ u q : ℂ, ‖u + q‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖q‖ ^ 2) := by
    intro u q
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (u.re - q.re), sq_nonneg (u.im - q.im)]
  have hsum :
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Vfield P g ω lam‖ ^ 2 ≤
      2 * (∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2 +
           ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun lam _ => ?_
    exact hpt (T.Ufield P g ω lam) (T.Qfield P g ω lam)
  have hpos : (0 : ℝ) ≤ 1 / (2 ^ Fintype.card T.V : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hpos
  have hU := finite_bessel_U T P g
  have hQ := finite_bessel_Q T P g
  have hcomb :
      (1 / (2 ^ Fintype.card T.V : ℝ)) *
        (2 * (∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2 +
              ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2)) =
      2 * ((1 / (2 ^ Fintype.card T.V : ℝ)) *
            ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2 +
           (1 / (2 ^ Fintype.card T.V : ℝ)) *
            ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2) := by ring
  rw [hcomb, hU, hQ] at hmul
  have hRHS :
      2 * ((3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖g t * pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
           (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖g t * qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) =
      (3 / 2 : ℝ) * ∑ t ∈ P.Fpl,
        ‖g t‖ ^ 2 * (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
          ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have h32 : (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
    rw [← mul_assoc, h32]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    ring
  linarith

/-- **Corollary 2.6 (`cor:finite-bessel`), area identity**:
`E_sph ∑_λ Re((V_λ(g) - 2 Q_λ(g)) conj(V_λ(g))) = √3 ∑_{t ∈ F_pl} Area(t) |g(t)|^2`. -/
theorem finite_bessel_area_identity (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        ((T.Vfield P g ω lam - 2 * T.Qfield P g ω lam) *
          starRingEnd ℂ (T.Vfield P g ω lam)).re =
      Real.sqrt 3 * ∑ t ∈ P.Fpl,
        triArea (fun j => P.embed (T.verts t j)) * ‖g t‖ ^ 2 := by
  have hpt : ∀ u q : ℂ, (((u + q) - 2 * q) * starRingEnd ℂ (u + q)).re = ‖u‖ ^ 2 - ‖q‖ ^ 2 := by
    intro u q
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hsum :
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        ((T.Vfield P g ω lam - 2 * T.Qfield P g ω lam) *
          starRingEnd ℂ (T.Vfield P g ω lam)).re =
      (∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2) -
      (∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    exact hpt (T.Ufield P g ω lam) (T.Qfield P g ω lam)
  rw [hsum, mul_sub, finite_bessel_U T P g, finite_bessel_Q T P g, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub,
    (triangle_area_identity (P.pos_area t ht)).1]
  field_simp [h3]
  rw [hsq3]
  ring

end PercolationRSW
