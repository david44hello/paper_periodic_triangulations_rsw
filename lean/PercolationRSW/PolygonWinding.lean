-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.PlanarGeometry
public import PercolationRSW.PlanarCrossings
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Section 2.1: Spherical Completion (Lemma 2.10)

The winding number and disk estimates below support the proof of Lemma 2.10.
1. Triangle topology and continuous-curve tracking by primal vertex walks (`closedTriangle_inter_share_vertex`,
   `exists_walk_near_curve`).
2. Simple-polygon winding number dichotomy (`windingSum_eq_zero_or_two_pi`) via exact edge-crossing
   jump identity and diagonal-splitting strong induction on polygon length.
3. Interior disk patch `F_in(cyc)` for any CCW simple primal cycle `cyc` in `T`: dual connectivity,
   exact boundary matching, and the Disk Euler Formula `|V_in| + |F_in| = |E_in| + 1`.
4. Deterministic annulus simple cycle `cyc` in `B(x, R + 2 dMax) \ B(x, R - 2 dMax)` and coning
   to an exterior vertex `v_∞` to construct `FiniteSphericalTriangulation` `T_sph` + `PlanarPatch P`.
-/

namespace PercolationRSW

open scoped BigOperators Classical

/-! ### 1. Triangle Geometry, Closed Triangle Intersections, and Curve Tracking -/

lemma PeriodicTriangulation.triVerts_injective (T : PeriodicTriangulation) (t : T.F) :
    Function.Injective (T.triVerts t) := by
  intro i j hij
  by_contra hne
  exact T.G.loopless.irrefl _ (hij ▸ T.tri_adj t i j hne)

/-- Every vertex of a triangle `t` is within `T.dMax` of every point in `closedTriangle (T.triPos t)`. -/
lemma PeriodicTriangulation.dist_vert_le_dMax_of_mem_closedTriangle (T : PeriodicTriangulation)
    (t : T.F) {z : ℂ} (hz : z ∈ closedTriangle (T.triPos t)) (j : Fin 3) :
    ‖T.pos (T.triVerts t j) - z‖ ≤ T.dMax := by
  rcases hz with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  have hsub : T.pos (T.triVerts t j) -
      ((a : ℂ) * T.triPos t 0 + (b : ℂ) * T.triPos t 1 + (c : ℂ) * T.triPos t 2) =
      (a : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 0)) +
      (b : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 1)) +
      (c : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 2)) := by
    have h1 : (a : ℂ) + (b : ℂ) + (c : ℂ) = 1 := by exact_mod_cast habc
    simp only [PeriodicTriangulation.triPos]
    calc T.pos (T.triVerts t j) - _ = ((a : ℂ) + (b : ℂ) + (c : ℂ)) * T.pos (T.triVerts t j) - _ := by rw [h1, one_mul]
      _ = _ := by ring
  rw [hsub]
  have h1 := norm_add_le
    ((a : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 0)) +
     (b : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 1)))
    ((c : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 2)))
  have h2 := norm_add_le
    ((a : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 0)))
    ((b : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 1)))
  have ha' : ‖(a : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 0))‖ ≤ a * T.dMax := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (T.tri_vertex_dist_le_dMax t j 0) ha
  have hb' : ‖(b : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 1))‖ ≤ b * T.dMax := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (T.tri_vertex_dist_le_dMax t j 1) hb
  have hc' : ‖(c : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 2))‖ ≤ c * T.dMax := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (T.tri_vertex_dist_le_dMax t j 2) hc
  calc ‖(a : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 0)) +
          (b : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 1)) +
          (c : ℂ) * (T.pos (T.triVerts t j) - T.pos (T.triVerts t 2))‖
      ≤ a * T.dMax + b * T.dMax + c * T.dMax := by linarith
    _ = (a + b + c) * T.dMax := by ring
    _ = T.dMax := by rw [habc, one_mul]

private lemma fin3_add1_ne_add2 (j : Fin 3) : j + 1 ≠ j + 2 := by fin_cases j <;> decide
private lemma fin3_add2_ne_add1 (j : Fin 3) : j + 2 ≠ j + 1 := by fin_cases j <;> decide
private lemma fin3_add1_ne_self (j : Fin 3) : j + 1 ≠ j := by fin_cases j <;> decide

private lemma walk_support_isVertexWalk {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : IsVertexWalk G p.support := by
  induction p with
  | nil => intro i hi; simp at hi
  | @cons a b c h p ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      cases p with
      | nil => exact h
      | cons _ _ => exact h
    | succ k =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih k (by simpa using hi)

private lemma arg_pos_of_im_pos {z : ℂ} (him : 0 < z.im) : 0 < Complex.arg z := by
  have hz : z ≠ 0 := fun h => by simp [h] at him
  by_contra hle
  push Not at hle
  have hsin := Complex.sin_arg z
  have hsin_le : Real.sin (Complex.arg z) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt (Complex.neg_pi_lt_arg z))
  have hpos : 0 < z.im / ‖z‖ := div_pos him (norm_pos_iff.mpr hz)
  linarith

private lemma arg_neg_of_im_neg {z : ℂ} (him : z.im < 0) : Complex.arg z < 0 := by
  have hz : z ≠ 0 := fun h => by simp [h] at him
  by_contra hge
  push Not at hge
  have hsin := Complex.sin_arg z
  have hsin_ge : 0 ≤ Real.sin (Complex.arg z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hge (Complex.arg_le_pi z)
  have hneg : z.im / ‖z‖ < 0 := div_neg_of_neg_of_pos him (norm_pos_iff.mpr hz)
  linarith

/-- The 2D cross product `(b - a).re * (c - a).im - (b - a).im * (c - a).re = 2 * triSignedArea ![a, b, c]`. -/
def cross2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma triSignedArea_eq_half_cross2 (v : Fin 3 → ℂ) :
    triSignedArea v = cross2 (v 1 - v 0) (v 2 - v 0) / 2 := rfl

/-- Explicit barycentric coordinates of `z` with respect to a positively oriented triangle `v`. -/
lemma barycentric_unique {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) (z : ℂ) :
    let D : ℝ := 2 * triSignedArea v
    let b : ℝ := cross2 (z - v 0) (v 2 - v 0) / D
    let c : ℝ := cross2 (v 1 - v 0) (z - v 0) / D
    let a : ℝ := 1 - b - c
    z = (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2 ∧
    (∀ a' b' c' : ℝ, a' + b' + c' = 1 →
      z = (a' : ℂ) * v 0 + (b' : ℂ) * v 1 + (c' : ℂ) * v 2 →
      a' = a ∧ b' = b ∧ c' = c) := by
  intro D b c a
  have hD : D ≠ 0 := by simp only [D]; linarith
  have hD_eq : D = (v 1 - v 0).re * (v 2 - v 0).im - (v 1 - v 0).im * (v 2 - v 0).re := by
    simp only [D, triSignedArea]; ring
  have hrec : z = (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, a, b, c, cross2, Complex.sub_re, Complex.sub_im]
      field_simp [hD]
      rw [hD_eq]; simp only [Complex.sub_re, Complex.sub_im]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, a, b, c, cross2, Complex.sub_re, Complex.sub_im]
      field_simp [hD]
      rw [hD_eq]; simp only [Complex.sub_re, Complex.sub_im]; ring
  refine ⟨hrec, ?_⟩
  intro a' b' c' habc' hz'
  have hdz : z - v 0 = (b' : ℂ) * (v 1 - v 0) + (c' : ℂ) * (v 2 - v 0) := by
    have ha' : (a' : ℂ) = 1 - (b' : ℂ) - (c' : ℂ) := by
      have : a' = 1 - b' - c' := by linarith
      rw [this]; push_cast; ring
    rw [hz', ha']; ring
  have hre := congrArg Complex.re hdz
  have him := congrArg Complex.im hdz
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
  have hb' : b' = b := by
    simp only [b, cross2]
    rw [eq_div_iff hD, hD_eq, hre, him]; ring
  have hc' : c' = c := by
    simp only [c, cross2]
    rw [eq_div_iff hD, hD_eq, hre, him]; ring
  exact ⟨by linarith, hb', hc'⟩

/-- For a positively oriented triangle `v`, `openTriangle v` is open in `ℂ`. -/
lemma isOpen_openTriangle {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) :
    IsOpen (openTriangle v) := by
  let D : ℝ := 2 * triSignedArea v
  let fb : ℂ → ℝ := fun z => cross2 (z - v 0) (v 2 - v 0) / D
  let fc : ℂ → ℝ := fun z => cross2 (v 1 - v 0) (z - v 0) / D
  let fa : ℂ → ℝ := fun z => 1 - fb z - fc z
  have heq : openTriangle v = {z | 0 < fa z} ∩ {z | 0 < fb z} ∩ {z | 0 < fc z} := by
    ext z
    simp only [openTriangle, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨a', b', c', ha', hb', hc', habc', hz'⟩
      obtain ⟨_, huniq⟩ := barycentric_unique hpos z
      obtain ⟨rfl, rfl, rfl⟩ := huniq a' b' c' habc' hz'
      exact ⟨⟨ha', hb'⟩, hc'⟩
    · rintro ⟨⟨ha, hb⟩, hc⟩
      exact ⟨fa z, fb z, fc z, ha, hb, hc, by simp only [fa]; ring, (barycentric_unique hpos z).1⟩
  rw [heq]
  have hcb : Continuous fb := by
    unfold fb cross2; fun_prop
  have hcc : Continuous fc := by
    unfold fc cross2; fun_prop
  have hca : Continuous fa := by
    unfold fa; fun_prop
  exact ((isOpen_lt continuous_const hca).inter (isOpen_lt continuous_const hcb)).inter
    (isOpen_lt continuous_const hcc)

/-- For a positively oriented triangle `v`, `closedTriangle v` is compact (hence closed) in `ℂ`. -/
lemma isCompact_closedTriangle (v : Fin 3 → ℂ) : IsCompact (closedTriangle v) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩
  have hS_closed : IsClosed S := by
    have hEq : S = ({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2}) ∩
        {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
      ext ⟨a, b⟩; simp [S, and_assoc]
    rw [hEq]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have hS_comp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  let φ : ℝ × ℝ → ℂ := fun p =>
    ((1 - p.1 - p.2 : ℝ) : ℂ) * v 0 + (p.1 : ℂ) * v 1 + (p.2 : ℂ) * v 2
  have himg : φ '' S = closedTriangle v := by
    ext z
    constructor
    · rintro ⟨⟨b, c⟩, ⟨hb, hc, hbc⟩, rfl⟩
      exact ⟨1 - b - c, b, c, by linarith, hb, hc, by ring, rfl⟩
    · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
      refine ⟨(b, c), ⟨hb, hc, by linarith⟩, ?_⟩
      simp only [φ, show 1 - b - c = a by linarith]
  rw [← himg]
  exact hS_comp.image (by fun_prop)

lemma isClosed_closedTriangle (v : Fin 3 → ℂ) : IsClosed (closedTriangle v) :=
  (isCompact_closedTriangle v).isClosed

/-- Every point of `closedTriangle v` lies in the closure of `openTriangle v`. -/
lemma mem_closure_openTriangle_of_mem_closedTriangle {v : Fin 3 → ℂ} {z : ℂ}
    (hz : z ∈ closedTriangle v) : z ∈ closure (openTriangle v) := by
  rcases hz with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let z₀ : ℂ := ((a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2)
  let b₀ : ℂ := triBarycenter v
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖b₀ - z₀‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w : ℂ := ((1 - δ : ℝ) : ℂ) * z₀ + (δ : ℂ) * b₀
  refine ⟨w, ?_, ?_⟩
  · refine ⟨(1 - δ) * a + δ / 3, (1 - δ) * b + δ / 3, (1 - δ) * c + δ / 3,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    simp only [w, z₀, b₀, triBarycenter]
    push_cast; ring
  · rw [dist_eq_norm]
    have hsub : z₀ - w = -((δ : ℂ) * (b₀ - z₀)) := by simp only [w]; push_cast; ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ ε / (2 * (‖b₀ - z₀‖ + 1)) := min_le_right _ _
    have hpos1 : 0 < ‖b₀ - z₀‖ + 1 := by positivity
    calc δ * ‖b₀ - z₀‖ ≤ (ε / (2 * (‖b₀ - z₀‖ + 1))) * ‖b₀ - z₀‖ :=
          mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
      _ < (ε / (2 * (‖b₀ - z₀‖ + 1))) * (‖b₀ - z₀‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [ne_of_gt hpos1]
      _ < ε := by linarith

/-- If `z ∈ openTriangle (T.triPos t₁)` and `z ∈ closedTriangle (T.triPos t₂)`, then `t₁ = t₂`. -/
lemma PeriodicTriangulation.eq_of_mem_openTriangle_mem_closedTriangle (T : PeriodicTriangulation)
    {t₁ t₂ : T.F} {z : ℂ} (h1 : z ∈ openTriangle (T.triPos t₁))
    (h2 : z ∈ closedTriangle (T.triPos t₂)) : t₁ = t₂ := by
  by_contra hne
  have hcl := mem_closure_openTriangle_of_mem_closedTriangle h2
  have hopen := isOpen_openTriangle (T.tri_pos_area t₁)
  rw [mem_closure_iff] at hcl
  obtain ⟨w, hw1, hw2⟩ := hcl (openTriangle (T.triPos t₁)) hopen h1
  exact Set.disjoint_left.mp (T.openTri_disjoint t₁ t₂ hne) hw1 hw2

/-- Every point of `openTriangle (T.triPos t)` avoids EVERY closed edge of `T.G`. -/
lemma PeriodicTriangulation.openTriangle_disjoint_closedSeg (T : PeriodicTriangulation)
    (t : T.F) {u v : T.V} (hadj : T.G.Adj u v) :
    Disjoint (openTriangle (T.triPos t)) (closedSeg (T.pos u) (T.pos v)) := by
  rw [Set.disjoint_left]
  intro z hz_open hz_seg
  obtain ⟨⟨t', j'⟩, ⟨hu, hv⟩, _⟩ := T.edge_two_faces hadj
  have hz_cl : z ∈ closedTriangle (T.triPos t') := by
    rcases hz_seg with ⟨s, hs0, hs1, rfl⟩
    rw [← hu, ← hv]
    fin_cases j'
    · exact ⟨0, 1 - s, s, le_refl 0, by linarith, hs0, by ring, by
        simp [PeriodicTriangulation.triPos]⟩
    · exact ⟨s, 0, 1 - s, hs0, le_refl 0, by linarith, by ring, by
        simp [PeriodicTriangulation.triPos]; ring⟩
    · exact ⟨1 - s, s, 0, by linarith, hs0, le_refl 0, by ring, by
        simp [PeriodicTriangulation.triPos]⟩
  have hteq : t = t' := T.eq_of_mem_openTriangle_mem_closedTriangle hz_open hz_cl
  subst hteq
  rcases hz_open with ⟨a, b, c, ha, hb, hc, habc, hz_o⟩
  rcases hz_seg with ⟨s, hs0, hs1, hz_s⟩
  obtain ⟨_, huniq⟩ := barycentric_unique (T.tri_pos_area t) z
  have h1 := huniq a b c habc hz_o
  rw [← hu, ← hv] at hz_s
  fin_cases j'
  · have h2 := huniq 0 (1 - s) s (by ring) (by simpa [PeriodicTriangulation.triPos] using hz_s)
    linarith [h1.1, h2.1]
  · have h2 := huniq s 0 (1 - s) (by ring) (by
      rw [hz_s]; simp only [PeriodicTriangulation.triPos, Complex.ofReal_zero, zero_mul, add_zero]
      change ((1 - s : ℝ) : ℂ) * T.pos (T.triVerts t 2) + (s : ℂ) * T.pos (T.triVerts t 0) =
          (s : ℂ) * T.pos (T.triVerts t 0) + ((1 - s : ℝ) : ℂ) * T.pos (T.triVerts t 2)
      ring)
    linarith [h1.2.1, h2.2.1]
  · have h2 := huniq (1 - s) s 0 (by ring) (by simpa [PeriodicTriangulation.triPos] using hz_s)
    linarith [h1.2.2, h2.2.2]

/-- Partition of `closedTriangle v` into open triangle, 3 open sides, and 3 vertices. -/
lemma mem_closedTriangle_iff_open_or_edge_or_vert (v : Fin 3 → ℂ) {z : ℂ}
    (hz : z ∈ closedTriangle v) :
    z ∈ openTriangle v ∨
    (∃ j : Fin 3, z ∈ openSeg (v (j + 1)) (v (j + 2))) ∨
    (∃ j : Fin 3, z = v j) := by
  rcases hz with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · right; right; refine ⟨2, ?_⟩
      have hc1 : c = 1 := by linarith
      simp [ha0, hb0, hc1]
    · by_cases hc0 : c = 0
      · right; right; refine ⟨1, ?_⟩
        have hb1 : b = 1 := by linarith
        simp [ha0, hb1, hc0]
      · right; left; refine ⟨0, c, lt_of_le_of_ne hc (Ne.symm hc0),
          by linarith [lt_of_le_of_ne hb (Ne.symm hb0)], ?_⟩
        have hb_eq : b = 1 - c := by linarith
        simp [ha0, hb_eq]
  · by_cases hb0 : b = 0
    · by_cases hc0 : c = 0
      · right; right; refine ⟨0, ?_⟩
        have ha1 : a = 1 := by linarith
        simp [ha1, hb0, hc0]
      · right; left; refine ⟨1, a, lt_of_le_of_ne ha (Ne.symm ha0),
          by linarith [lt_of_le_of_ne hc (Ne.symm hc0)], ?_⟩
        have hc_eq : c = 1 - a := by linarith
        simp only [hb0, hc_eq, Complex.ofReal_zero, zero_mul, add_zero]
        change (a : ℂ) * v 0 + ((1 - a : ℝ) : ℂ) * v 2 = ((1 - a : ℝ) : ℂ) * v 2 + (a : ℂ) * v 0
        ring
    · by_cases hc0 : c = 0
      · right; left; refine ⟨2, b, lt_of_le_of_ne hb (Ne.symm hb0),
          by linarith [lt_of_le_of_ne ha (Ne.symm ha0)], ?_⟩
        have ha_eq : a = 1 - b := by linarith
        simp [ha_eq, hc0]
      · left
        exact ⟨a, b, c, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0),
          lt_of_le_of_ne hc (Ne.symm hc0), habc, rfl⟩

/-- Two closed triangles in `T` intersect only if they share a vertex! -/
lemma PeriodicTriangulation.closedTriangle_inter_share_vertex (T : PeriodicTriangulation)
    {t₁ t₂ : T.F} {z : ℂ} (h1 : z ∈ closedTriangle (T.triPos t₁))
    (h2 : z ∈ closedTriangle (T.triPos t₂)) :
    ∃ j₁ j₂ : Fin 3, T.triVerts t₁ j₁ = T.triVerts t₂ j₂ := by
  rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t₁) h1 with
    h1o | ⟨j₁, h1e⟩ | ⟨j₁, h1v⟩
  · have hteq := T.eq_of_mem_openTriangle_mem_closedTriangle h1o h2
    subst hteq; exact ⟨0, 0, rfl⟩
  · rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t₂) h2 with
      h2o | ⟨j₂, h2e⟩ | ⟨j₂, h2v⟩
    · have hteq := T.eq_of_mem_openTriangle_mem_closedTriangle h2o h1
      subst hteq; exact ⟨0, 0, rfl⟩
    · have hadj1 : T.G.Adj (T.triVerts t₁ (j₁ + 1)) (T.triVerts t₁ (j₁ + 2)) :=
        T.tri_adj t₁ (j₁ + 1) (j₁ + 2) (fin3_add1_ne_add2 j₁)
      have hadj2 : T.G.Adj (T.triVerts t₂ (j₂ + 1)) (T.triVerts t₂ (j₂ + 2)) :=
        T.tri_adj t₂ (j₂ + 1) (j₂ + 2) (fin3_add1_ne_add2 j₂)
      have heq_edge : s(T.triVerts t₁ (j₁ + 1), T.triVerts t₁ (j₁ + 2)) =
          s(T.triVerts t₂ (j₂ + 1), T.triVerts t₂ (j₂ + 2)) := by
        by_contra hne
        exact Set.disjoint_left.mp (T.edges_planar hadj1 hadj2 hne) h1e h2e
      rw [Sym2.eq_iff] at heq_edge
      rcases heq_edge with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ⟨j₁ + 1, j₂ + 1, ha⟩
      · exact ⟨j₁ + 1, j₂ + 2, ha⟩
    · have hadj1 : T.G.Adj (T.triVerts t₁ (j₁ + 1)) (T.triVerts t₁ (j₁ + 2)) :=
        T.tri_adj t₁ (j₁ + 1) (j₁ + 2) (fin3_add1_ne_add2 j₁)
      rw [h2v] at h1e
      exact False.elim (T.vertex_not_mem_openSeg (t := t₂) (jv := j₂) rfl hadj1 h1e)
  · rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t₂) h2 with
      h2o | ⟨j₂, h2e⟩ | ⟨j₂, h2v⟩
    · have hteq := T.eq_of_mem_openTriangle_mem_closedTriangle h2o h1
      subst hteq; exact ⟨0, 0, rfl⟩
    · have hadj2 : T.G.Adj (T.triVerts t₂ (j₂ + 1)) (T.triVerts t₂ (j₂ + 2)) :=
        T.tri_adj t₂ (j₂ + 1) (j₂ + 2) (fin3_add1_ne_add2 j₂)
      rw [h1v] at h2e
      exact False.elim (T.vertex_not_mem_openSeg (t := t₁) (jv := j₁) rfl hadj2 h2e)
    · exact ⟨j₁, j₂, T.pos_injective (h1v.symm.trans h2v)⟩

/-- Explicit `Finset` of all triangles in `T` having all 3 vertices inside `T.ballVertsFinset x M`. -/
noncomputable def PeriodicTriangulation.ballFacesFinset (T : PeriodicTriangulation)
    (x : ℂ) (M : ℝ) : Finset T.F := by
  classical
  let Vb := T.ballVertsFinset x M
  let pairs := (Vb ×ˢ Vb).filter (fun p : T.V × T.V => T.G.Adj p.1 p.2)
  exact pairs.image (fun p =>
    if h : T.G.Adj p.1 p.2 then (T.edge_two_faces h).choose.1
    else T.fundFaces_nonempty.choose)

lemma PeriodicTriangulation.mem_ballFacesFinset_of_verts_le (T : PeriodicTriangulation)
    (x : ℂ) (M : ℝ) {t : T.F} (h : ∀ j : Fin 3, ‖T.pos (T.triVerts t j) - x‖ ≤ M) :
    t ∈ T.ballFacesFinset x M := by
  classical
  unfold PeriodicTriangulation.ballFacesFinset
  rw [Finset.mem_image]
  have hadj : T.G.Adj (T.triVerts t 1) (T.triVerts t 2) := T.tri_adj t 1 2 (by decide)
  refine ⟨(T.triVerts t 1, T.triVerts t 2), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨T.mem_ballVertsFinset_of_triVert x M rfl (h 1),
            T.mem_ballVertsFinset_of_triVert x M rfl (h 2)⟩, hadj⟩
  · rw [dif_pos hadj]
    have huniq := (T.edge_two_faces hadj).choose_spec.2 (t, 0) ⟨rfl, rfl⟩
    exact (congrArg Prod.fst huniq).symm

/-- Any continuous curve `γ : [0, 1] → ℂ` is tracked within `T.dMax` by a primal vertex walk in `T.G`! -/
lemma PeriodicTriangulation.exists_walk_near_curve (T : PeriodicTriangulation)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Set.Icc 0 1))
    {t_s t_e : T.F} {j_s j_e : Fin 3}
    (hs : γ 0 ∈ closedTriangle (T.triPos t_s))
    (he : γ 1 ∈ closedTriangle (T.triPos t_e)) :
    ∃ (w : List T.V) (hw : 1 ≤ w.length), IsVertexWalk T.G w ∧
      w[0]'(by omega) = T.triVerts t_s j_s ∧
      w[w.length - 1]'(by omega) = T.triVerts t_e j_e ∧
      ∀ v ∈ w, ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖T.pos v - γ s‖ ≤ T.dMax := by
  classical
  -- `γ '' [0, 1]` is compact, hence bounded inside `B(0, M)`.
  have hcomp : IsCompact (γ '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  let F_γ : Finset T.F := (T.ballFacesFinset 0 (M + T.dMax)).filter
    (fun t => ∃ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedTriangle (T.triPos t))
  have hmem_Fγ : ∀ {t : T.F}, (∃ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedTriangle (T.triPos t)) →
      t ∈ F_γ := by
    intro t ⟨s, hsIcc, hzt⟩
    rw [Finset.mem_filter]
    refine ⟨T.mem_ballFacesFinset_of_verts_le 0 (M + T.dMax) fun j => ?_, ⟨s, hsIcc, hzt⟩⟩
    have hnorm_s : ‖γ s‖ ≤ M := by
      have := hM ⟨s, hsIcc, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hd := T.dist_vert_le_dMax_of_mem_closedTriangle t hzt j
    simpa only [sub_zero] using le_trans (by
      calc ‖T.pos (T.triVerts t j)‖ = ‖(T.pos (T.triVerts t j) - γ s) + γ s‖ := by ring_nf
        _ ≤ ‖T.pos (T.triVerts t j) - γ s‖ + ‖γ s‖ := norm_add_le _ _) (by linarith)
  let S_V : Set T.V := {v | ∃ t ∈ F_γ, ∃ j : Fin 3, T.triVerts t j = v}
  have hts_mem : t_s ∈ F_γ := hmem_Fγ ⟨0, ⟨le_refl 0, zero_le_one⟩, hs⟩
  have hte_mem : t_e ∈ F_γ := hmem_Fγ ⟨1, ⟨zero_le_one, le_refl 1⟩, he⟩
  let u_s : S_V := ⟨T.triVerts t_s j_s, t_s, hts_mem, j_s, rfl⟩
  let u_e : S_V := ⟨T.triVerts t_e j_e, t_e, hte_mem, j_e, rfl⟩
  let G_S := T.G.induce S_V
  let F₁ : Finset T.F := F_γ.filter (fun t => ∃ (j : Fin 3) (h : T.triVerts t j ∈ S_V),
    G_S.Reachable u_s ⟨T.triVerts t j, h⟩)
  let F₂ : Finset T.F := F_γ \ F₁
  -- Any triangle in `F_γ` sharing a vertex with `F₁` lies in `F₁`!
  have hF₁_all : ∀ {t : T.F} (ht : t ∈ F₁) (j : Fin 3),
      ∃ h : T.triVerts t j ∈ S_V, G_S.Reachable u_s ⟨T.triVerts t j, h⟩ := by
    intro t ht j
    have htγ : t ∈ F_γ := (Finset.mem_filter.mp ht).1
    obtain ⟨k, hkS, hreach⟩ := (Finset.mem_filter.mp ht).2
    have hjS : T.triVerts t j ∈ S_V := ⟨t, htγ, j, rfl⟩
    refine ⟨hjS, ?_⟩
    by_cases hjk : k = j
    · subst hjk; exact hreach
    · exact hreach.trans (SimpleGraph.Adj.reachable (T.tri_adj t k j hjk))
  let A : Set ℂ := ⋃ t ∈ (F₁ : Set T.F), closedTriangle (T.triPos t)
  let B : Set ℂ := ⋃ t ∈ (F₂ : Set T.F), closedTriangle (T.triPos t)
  have hA_closed : IsClosed A :=
    F₁.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTriangle (T.triPos t)
  have hB_closed : IsClosed B :=
    F₂.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTriangle (T.triPos t)
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    simp only [A, B, Set.mem_iUnion, Finset.mem_coe] at hzA hzB
    rcases hzA with ⟨t₁, ht₁, hz1⟩
    rcases hzB with ⟨t₂, ht₂, hz2⟩
    obtain ⟨j₁, j₂, hveq⟩ := T.closedTriangle_inter_share_vertex hz1 hz2
    obtain ⟨hS1, hreach1⟩ := hF₁_all ht₁ j₁
    have ht₂_γ : t₂ ∈ F_γ := (Finset.mem_sdiff.mp ht₂).1
    have ht₂_not : t₂ ∉ F₁ := (Finset.mem_sdiff.mp ht₂).2
    exact ht₂_not (Finset.mem_filter.mpr ⟨ht₂_γ, j₂, hveq ▸ hS1, by
      simpa only [← hveq] using hreach1⟩)
  -- `γ '' [0, 1] ⊆ A ∪ B` and `γ 0 ∈ A`, so by connectedness `γ 1 ∈ A`!
  have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    rintro z ⟨s, hsIcc, rfl⟩
    obtain ⟨t, ht⟩ := T.closedTri_cover (γ s)
    have htγ : t ∈ F_γ := hmem_Fγ ⟨s, hsIcc, ht⟩
    by_cases ht1 : t ∈ F₁
    · exact Or.inl (Set.mem_biUnion ht1 ht)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨htγ, ht1⟩) ht)
  have h0A : γ 0 ∈ A := by
    have hts1 : t_s ∈ F₁ := Finset.mem_filter.mpr ⟨hts_mem, j_s, u_s.2, SimpleGraph.Reachable.refl u_s⟩
    exact Set.mem_biUnion hts1 hs
  have hconn : IsConnected (γ '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image _ hγ
  have h1A : γ 1 ∈ A := by
    have hpre := hconn.isPreconnected
    have hdisj_inter : (γ '' Set.Icc (0 : ℝ) 1) ∩ (A ∩ B) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hAB_disj, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre A B hA_closed hB_closed hsub hdisj_inter with hA | hB
    · exact hA ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hAB_disj h0A (hB ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩))
  -- Extract `G_S.Reachable u_s u_e` from `γ 1 ∈ A`!
  simp only [A, Set.mem_iUnion, Finset.mem_coe] at h1A
  rcases h1A with ⟨t₁, ht₁, h1t₁⟩
  obtain ⟨j₁, j₂, hveq⟩ := T.closedTriangle_inter_share_vertex h1t₁ he
  obtain ⟨hS1, hreach1⟩ := hF₁_all ht₁ j₁
  have hreach_e : G_S.Reachable u_s u_e := by
    have hmid : G_S.Reachable u_s ⟨T.triVerts t_e j₂, hveq ▸ hS1⟩ := by
      simpa only [← hveq] using hreach1
    by_cases hj2e : j₂ = j_e
    · subst hj2e; exact hmid
    · exact hmid.trans (SimpleGraph.Adj.reachable (T.tri_adj t_e j₂ j_e hj2e))
  obtain ⟨p⟩ := hreach_e
  let w : List T.V := p.support.map Subtype.val
  have hw_len : 1 ≤ w.length := by simp [w]
  refine ⟨w, hw_len, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [w, List.length_map] at hi
    simp only [w, List.getElem_map]
    exact walk_support_isVertexWalk p i hi
  · simp [w, u_s]
  · have hne_w : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : w.getLast hne_w = T.triVerts t_e j_e := by
      change (p.support.map Subtype.val).getLast _ = T.triVerts t_e j_e
      rw [List.getLast_map, SimpleGraph.Walk.getLast_support]
    rw [← List.getLast_eq_getElem hne_w]
    exact hlast
  · intro v hv
    simp only [w, List.mem_map] at hv
    rcases hv with ⟨⟨v', t, htγ, j, rfl⟩, _, rfl⟩
    obtain ⟨s, hsIcc, hzs⟩ := (Finset.mem_filter.mp htγ).2
    exact ⟨s, hsIcc, T.dist_vert_le_dMax_of_mem_closedTriangle t hzs j⟩

/-- **Star-boundary lemma:** If `F_in : Finset T.F` is a finite set of triangles, `t₁ ∈ F_in`,
`t₂ ∉ F_in`, and `t₁, t₂` share a vertex `w`, then there exist `t_a ∈ F_in` and `t_b ∉ F_in`
sharing an edge `(w, u)` incident to `w`! -/
lemma PeriodicTriangulation.exists_boundary_edge_at_shared_vertex (T : PeriodicTriangulation)
    (F_in : Finset T.F) {w : T.V} {t₁ t₂ : T.F} {j₁ j₂ : Fin 3}
    (ht₁ : t₁ ∈ F_in) (ht₂ : t₂ ∉ F_in)
    (hw₁ : T.triVerts t₁ j₁ = w) (hw₂ : T.triVerts t₂ j₂ = w) :
    ∃ (t_a : T.F) (j_a : Fin 3), t_a ∈ F_in ∧
      (T.triVerts t_a (j_a + 1) = w ∨ T.triVerts t_a (j_a + 2) = w) ∧
      (T.edge_two_faces (T.tri_adj t_a (j_a + 2) (j_a + 1) (fin3_add2_ne_add1 j_a))).choose.1 ∉ F_in := by
  classical
  -- All triangles within `2 * T.dMax` of `T.pos w` form a finite set `F_near`.
  let F_near : Finset T.F := T.ballFacesFinset (T.pos w) (2 * T.dMax)
  have hmem_near : ∀ t : T.F, (∃ z, ‖z - T.pos w‖ ≤ T.dMax ∧ z ∈ closedTriangle (T.triPos t)) →
      t ∈ F_near := by
    intro t ⟨z, hz, hzt⟩
    refine T.mem_ballFacesFinset_of_verts_le (T.pos w) (2 * T.dMax) fun j => ?_
    have hd := T.dist_vert_le_dMax_of_mem_closedTriangle t hzt j
    calc ‖T.pos (T.triVerts t j) - T.pos w‖
        = ‖(T.pos (T.triVerts t j) - z) + (z - T.pos w)‖ := by ring_nf
      _ ≤ ‖T.pos (T.triVerts t j) - z‖ + ‖z - T.pos w‖ := norm_add_le _ _
      _ ≤ 2 * T.dMax := by linarith
  -- Partition `F_near` into those containing `w` vs those NOT containing `w`.
  let F_star : Finset T.F := F_near.filter (fun t => ∃ j : Fin 3, T.triVerts t j = w)
  let F_avoid : Finset T.F := F_near \ F_star
  -- `T.pos w` has positive distance `ε₀` from the closed set `⋃ t ∈ F_avoid, closedTriangle t`,
  -- and also positive distance from all other vertices of triangles in `F_star`.
  let K_avoid : Set ℂ := ⋃ t ∈ (F_avoid : Set T.F), closedTriangle (T.triPos t)
  have hK_closed : IsClosed K_avoid :=
    F_avoid.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTriangle (T.triPos t)
  have hw_not_K : T.pos w ∉ K_avoid := by
    intro hmem
    simp only [K_avoid, Set.mem_iUnion, Finset.mem_coe] at hmem
    rcases hmem with ⟨t, ht, hwt⟩
    have hwt1 : T.pos w ∈ closedTriangle (T.triPos t₁) := by
      rw [← hw₁]
      fin_cases j₁
      · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
      · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
      · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
    -- Since `T.pos w` is a vertex of `t₁` and lies in `closedTriangle t`, `w` must be a vertex of `t`!
    rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t) hwt with ho | ⟨j, he⟩ | ⟨j, hv⟩
    · have hteq := T.eq_of_mem_openTriangle_mem_closedTriangle ho hwt1
      subst hteq
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, j₁, hw₁⟩)
    · exact T.vertex_not_mem_openSeg (t := t₁) (jv := j₁) hw₁
        (T.tri_adj t (j + 1) (j + 2) (fin3_add1_ne_add2 j)) he
    · exact (Finset.mem_sdiff.mp ht).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, j, T.pos_injective hv.symm⟩)
  obtain ⟨r₁, hr₁_pos, hr₁_disj⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl (T.pos w) hw_not_K
  -- Also ensure `r₂` is strictly smaller than the distance from `w` to every other vertex in `F_star`.
  let otherV : Finset T.V := (F_star.biUnion fun t =>
    (Finset.univ : Finset (Fin 3)).image (T.triVerts t)).erase w
  have hr₂ : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ u ∈ otherV, r₂ < ‖T.pos u - T.pos w‖ := by
    by_cases hne : otherV.Nonempty
    · let m := otherV.inf' hne (fun u => ‖T.pos u - T.pos w‖)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro u hu
        exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
          (Finset.mem_erase.mp hu).1 (T.pos_injective h))
      exact ⟨m / 2, by linarith, fun u hu =>
        lt_of_lt_of_le (show m / 2 < m by linarith) (Finset.inf'_le (fun u => ‖T.pos u - T.pos w‖) hu)⟩
    · exact ⟨1, one_pos, fun u hu => False.elim (hne ⟨u, hu⟩)⟩
  rcases hr₂ with ⟨r₂, hr₂_pos, hr₂_lt⟩
  let ε : ℝ := min (min (r₁ / 2) (r₂ / 2)) (T.dMax / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith [T.dMax_pos])
  -- Consider the circle `C_ε = {T.pos w + ε e^{iθ} | θ ∈ [0, 2π]}` (connected!).
  let γ : ℝ → ℂ := fun θ => T.pos w + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hγ_dist : ∀ θ : ℝ, ‖γ θ - T.pos w‖ = ε := by
    intro θ
    simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Every point `γ θ` lies in `closedTriangle t` for some `t ∈ F_star`!
  have hγ_in_star : ∀ θ : ℝ, ∃ t ∈ F_star, γ θ ∈ closedTriangle (T.triPos t) := by
    intro θ
    obtain ⟨t, ht⟩ := T.closedTri_cover (γ θ)
    have ht_near : t ∈ F_near := hmem_near t ⟨γ θ, by
      rw [hγ_dist θ]; exact le_trans (min_le_right _ _) (by linarith [T.dMax_pos]), ht⟩
    by_cases hts : t ∈ F_star
    · exact ⟨t, hts, ht⟩
    · exfalso
      have hta : t ∈ F_avoid := Finset.mem_sdiff.mpr ⟨ht_near, hts⟩
      have hball : γ θ ∈ Metric.ball (T.pos w) r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, hγ_dist θ]
        exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
      exact hr₁_disj hball (Set.mem_biUnion hta ht)
  -- `γ '' [0, 2π]` meets BOTH `closedTriangle t₁` and `closedTriangle t₂`!
  have hmeet : ∀ {t : T.F} {j : Fin 3}, T.triVerts t j = w →
      ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), γ θ ∈ closedTriangle (T.triPos t) := by
    intro t j hwj
    have hnt : t ∈ F_star := by
      have hnear : t ∈ F_near := hmem_near t ⟨T.pos w, by rw [sub_self, norm_zero]; exact T.dMax_nonneg, by
        rw [← hwj]
        fin_cases j
        · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
        · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
        · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by norm_num, by simp [PeriodicTriangulation.triPos]⟩⟩
      exact Finset.mem_filter.mpr ⟨hnear, j, hwj⟩
    -- Take the point at distance `ε` from `T.pos w` along the ray to `T.pos (T.triVerts t (j + 1))`!
    let u := T.triVerts t (j + 1)
    have hu_other : u ∈ otherV := by
      rw [Finset.mem_erase]
      refine ⟨fun heq => by
        have := T.triVerts_injective t (heq.trans hwj.symm)
        exact (fin3_add1_ne_self j) this,
        Finset.mem_biUnion.mpr ⟨t, hnt, Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, rfl⟩⟩⟩
    have hnorm_u : r₂ < ‖T.pos u - T.pos w‖ := hr₂_lt u hu_other
    have hnorm_u_pos : 0 < ‖T.pos u - T.pos w‖ := lt_trans hr₂_pos hnorm_u
    have hε_lt_u : ε < ‖T.pos u - T.pos w‖ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    let θ₀ : ℝ := posAngle (T.pos u - T.pos w)
    have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      unfold θ₀ posAngle
      split_ifs with h
      · exact ⟨h, le_trans (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg (T.pos u - T.pos w)], by linarith⟩
    have hexp_eq : Complex.exp ((θ₀ : ℂ) * Complex.I) =
        (T.pos u - T.pos w) / ((‖T.pos u - T.pos w‖ : ℝ) : ℂ) := by
      have harg_exp : Complex.exp ((θ₀ : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg (T.pos u - T.pos w) : ℂ) * Complex.I) := by
        unfold θ₀ posAngle
        split_ifs
        · rfl
        · rw [show (((Complex.arg (T.pos u - T.pos w) + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              (Complex.arg (T.pos u - T.pos w) : ℂ) * Complex.I + (2 * Real.pi * Complex.I) by
              push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [harg_exp]
      have := Complex.norm_mul_exp_arg_mul_I (T.pos u - T.pos w)
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_u_pos))
        (by rw [mul_comm, this])
    refine ⟨θ₀, hθ₀_Icc, ?_⟩
    set s : ℝ := ε / ‖T.pos u - T.pos w‖
    have hs0 : 0 ≤ s := div_nonneg (le_of_lt hε_pos) (le_of_lt hnorm_u_pos)
    have hs1 : s ≤ 1 := (div_le_one hnorm_u_pos).mpr (le_of_lt hε_lt_u)
    have hγ_eq : γ θ₀ = ((1 - s : ℝ) : ℂ) * T.pos w + (s : ℂ) * T.pos u := by
      simp only [γ, hexp_eq, s]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_u_pos)]
      ring
    rw [hγ_eq, ← hwj]
    fin_cases j
    · exact ⟨1 - s, s, 0, by linarith, hs0, le_refl 0, by ring, by
        simp [PeriodicTriangulation.triPos, u]⟩
    · exact ⟨0, 1 - s, s, le_refl 0, by linarith, hs0, by ring, by
        simp [PeriodicTriangulation.triPos, u]⟩
    · exact ⟨s, 0, 1 - s, hs0, le_refl 0, by linarith, by ring, by
        simp [PeriodicTriangulation.triPos, u]; ring⟩
  -- Split `F_star` into `S_in = F_star ∩ F_in` and `S_out = F_star \ F_in`.
  let S_in : Finset T.F := F_star.filter (fun t => t ∈ F_in)
  let S_out : Finset T.F := F_star.filter (fun t => t ∉ F_in)
  let A : Set ℂ := ⋃ t ∈ (S_in : Set T.F), closedTriangle (T.triPos t)
  let B : Set ℂ := ⋃ t ∈ (S_out : Set T.F), closedTriangle (T.triPos t)
  have hA_closed : IsClosed A :=
    S_in.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTriangle (T.triPos t)
  have hB_closed : IsClosed B :=
    S_out.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTriangle (T.triPos t)
  have hsub : γ '' Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ A ∪ B := by
    rintro z ⟨θ, _, rfl⟩
    obtain ⟨t, hts, hzt⟩ := hγ_in_star θ
    by_cases htin : t ∈ F_in
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hts, htin⟩) hzt)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hts, htin⟩) hzt)
  obtain ⟨θ₁, hθ₁, h1mem⟩ := hmeet hw₁
  obtain ⟨θ₂, hθ₂, h2mem⟩ := hmeet hw₂
  have ht₁_star : t₁ ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_near t₁
    ⟨γ θ₁, by rw [hγ_dist θ₁]; exact le_trans (min_le_right _ _) (by linarith [T.dMax_pos]), h1mem⟩,
    j₁, hw₁⟩, ht₁⟩
  have ht₂_star : t₂ ∈ S_out := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_near t₂
    ⟨γ θ₂, by rw [hγ_dist θ₂]; exact le_trans (min_le_right _ _) (by linarith [T.dMax_pos]), h2mem⟩,
    j₂, hw₂⟩, ht₂⟩
  have hconn : IsPreconnected (γ '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isPreconnected_Icc).image _ (by unfold γ; fun_prop)
  -- Therefore `γ '' [0, 2π]` MUST intersect `A ∩ B`!
  have hinter : ((γ '' Set.Icc (0 : ℝ) (2 * Real.pi)) ∩ (A ∩ B)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B hA_closed hB_closed
        hsub hempty with hA | hB
    · have h2A : γ θ₂ ∈ A := hA ⟨θ₂, hθ₂, rfl⟩
      have h2B : γ θ₂ ∈ B := Set.mem_biUnion ht₂_star h2mem
      have : γ θ₂ ∈ (γ '' Set.Icc (0 : ℝ) (2 * Real.pi)) ∩ (A ∩ B) := ⟨⟨θ₂, hθ₂, rfl⟩, h2A, h2B⟩
      rw [hempty] at this; exact this
    · have h1B : γ θ₁ ∈ B := hB ⟨θ₁, hθ₁, rfl⟩
      have h1A : γ θ₁ ∈ A := Set.mem_biUnion ht₁_star h1mem
      have : γ θ₁ ∈ (γ '' Set.Icc (0 : ℝ) (2 * Real.pi)) ∩ (A ∩ B) := ⟨⟨θ₁, hθ₁, rfl⟩, h1A, h1B⟩
      rw [hempty] at this; exact this
  -- Extract `z = γ θ ∈ closedTriangle t_a ∩ closedTriangle t_b` with `t_a ∈ S_in, t_b ∈ S_out`!
  rcases hinter with ⟨z, ⟨θ, _, rfl⟩, hzA, hzB⟩
  simp only [A, B, Set.mem_iUnion, Finset.mem_coe] at hzA hzB
  rcases hzA with ⟨t_a, ht_a_S, hza⟩
  rcases hzB with ⟨t_b, ht_b_S, hzb⟩
  have ht_a_in : t_a ∈ F_in := (Finset.mem_filter.mp ht_a_S).2
  have ht_b_out : t_b ∉ F_in := (Finset.mem_filter.mp ht_b_S).2
  have hne_ab : t_a ≠ t_b := fun h => ht_b_out (h ▸ ht_a_in)
  -- `γ θ` has distance `ε` from `T.pos w`, so it is NOT any vertex of `t_a` or `t_b`, and NOT in `openTriangle`!
  have hnot_vert : ∀ t ∈ F_star, ∀ j : Fin 3, γ θ ≠ T.pos (T.triVerts t j) := by
    intro t ht j heq
    by_cases hvw : T.triVerts t j = w
    · have : ‖γ θ - T.pos w‖ = 0 := by rw [heq, hvw, sub_self, norm_zero]
      rw [hγ_dist θ] at this; linarith
    · have hu_other : T.triVerts t j ∈ otherV := Finset.mem_erase.mpr ⟨hvw,
        Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
      have hlt := hr₂_lt _ hu_other
      have hd := hγ_dist θ
      rw [heq] at hd
      have hε_le : ε ≤ r₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
  rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t_a) hza with ho | ⟨j_a, hea⟩ | ⟨j_a, hva⟩
  · exact False.elim (hne_ab (T.eq_of_mem_openTriangle_mem_closedTriangle ho hzb))
  · rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t_b) hzb with ho' | ⟨j_b, heb⟩ | ⟨j_b, hvb⟩
    · exact False.elim (hne_ab (T.eq_of_mem_openTriangle_mem_closedTriangle ho' hza).symm)
    · -- `γ θ` lies in BOTH open edges `(j_a+1, j_a+2)` of `t_a` and `(j_b+1, j_b+2)` of `t_b`!
      have hadj_a := T.tri_adj t_a (j_a + 1) (j_a + 2) (fin3_add1_ne_add2 j_a)
      have hadj_b := T.tri_adj t_b (j_b + 1) (j_b + 2) (fin3_add1_ne_add2 j_b)
      have hedge_eq : s(T.triVerts t_a (j_a + 1), T.triVerts t_a (j_a + 2)) =
          s(T.triVerts t_b (j_b + 1), T.triVerts t_b (j_b + 2)) := by
        by_contra hne
        exact Set.disjoint_left.mp (T.edges_planar hadj_a hadj_b hne) hea heb
      -- Both triangles contain `w`. If it lay off the shared edge, they would share all three vertices.
      have hwa : ∃ k_a : Fin 3, T.triVerts t_a k_a = w := (Finset.mem_filter.mp (Finset.mem_filter.mp ht_a_S).1).2
      have hwb : ∃ k_b : Fin 3, T.triVerts t_b k_b = w := (Finset.mem_filter.mp (Finset.mem_filter.mp ht_b_S).1).2
      -- First prove `t_b = opp(t_a, j_a)`!
      rw [Sym2.eq_iff] at hedge_eq
      have hopp_eq : (T.edge_two_faces (T.tri_adj t_a (j_a + 2) (j_a + 1) (fin3_add2_ne_add1 j_a))).choose.1 = t_b := by
        rcases hedge_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- Same orientation `(j_a+1, j_a+2) = (j_b+1, j_b+2)` -> `t_a = t_b` by `edge_two_faces`, impossible!
          exfalso
          have hu1 := (T.edge_two_faces hadj_a).choose_spec.2 (t_a, j_a) ⟨rfl, rfl⟩
          have hu2 := (T.edge_two_faces hadj_a).choose_spec.2 (t_b, j_b) ⟨h1.symm, h2.symm⟩
          exact hne_ab (congrArg Prod.fst (hu1.trans hu2.symm))
        · have hu := (T.edge_two_faces (T.tri_adj t_a (j_a + 2) (j_a + 1) (fin3_add2_ne_add1 j_a))).choose_spec.2
            (t_b, j_b) ⟨h2.symm, h1.symm⟩
          exact (congrArg Prod.fst hu).symm
      have hw_on_edge : T.triVerts t_a (j_a + 1) = w ∨ T.triVerts t_a (j_a + 2) = w := by
        by_contra hnot
        push Not at hnot
        rcases hwa with ⟨k_a, hk_a⟩
        rcases hwb with ⟨k_b, hk_b⟩
        have hka_eq : k_a = j_a := by
          fin_cases j_a <;> fin_cases k_a <;> simp_all
        have htb_verts : T.triVerts t_b (j_b + 1) = T.triVerts t_a (j_a + 2) ∧
            T.triVerts t_b (j_b + 2) = T.triVerts t_a (j_a + 1) := by
          rcases hedge_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso
            have hu1 := (T.edge_two_faces hadj_a).choose_spec.2 (t_a, j_a) ⟨rfl, rfl⟩
            have hu2 := (T.edge_two_faces hadj_a).choose_spec.2 (t_b, j_b) ⟨h1.symm, h2.symm⟩
            exact hne_ab (congrArg Prod.fst (hu1.trans hu2.symm))
          · exact ⟨h2.symm, h1.symm⟩
        have hkb_eq : k_b = j_b := by
          have h1 : T.triVerts t_b (j_b + 1) ≠ w := by rw [htb_verts.1]; exact hnot.2
          have h2 : T.triVerts t_b (j_b + 2) ≠ w := by rw [htb_verts.2]; exact hnot.1
          fin_cases j_b <;> fin_cases k_b <;> simp_all
        -- Then `t_a` and `t_b` have the SAME 3 vertices in OPPOSITE cyclic order -> opposite signed areas!
        have harea_a := T.tri_pos_area t_a
        have harea_b := T.tri_pos_area t_b
        have hcyclic : ∀ (v : Fin 3 → ℂ) (k : Fin 3),
            triSignedArea (fun i => v (k + i)) = triSignedArea v := by
          intro v k; fin_cases k <;> unfold triSignedArea <;> dsimp <;> ring
        have ha' : triSignedArea (fun i => T.triPos t_a (j_a + i)) = triSignedArea (T.triPos t_a) :=
          hcyclic (T.triPos t_a) j_a
        have hb' : triSignedArea (fun i => T.triPos t_b (j_b + i)) = triSignedArea (T.triPos t_b) :=
          hcyclic (T.triPos t_b) j_b
        have hneg : triSignedArea (fun i => T.triPos t_b (j_b + i)) =
            -triSignedArea (fun i => T.triPos t_a (j_a + i)) := by
          have h0 : T.triPos t_b (j_b + 0) = T.triPos t_a (j_a + 0) := by
            simp only [PeriodicTriangulation.triPos, add_zero, ← hkb_eq, ← hka_eq, hk_a, hk_b]
          have h1 : T.triPos t_b (j_b + 1) = T.triPos t_a (j_a + 2) := by
            simp only [PeriodicTriangulation.triPos, htb_verts.1]
          have h2 : T.triPos t_b (j_b + 2) = T.triPos t_a (j_a + 1) := by
            simp only [PeriodicTriangulation.triPos, htb_verts.2]
          unfold triSignedArea; dsimp only; rw [h0, h1, h2]; ring
        have hpos_a : (0 : ℝ) < triSignedArea (fun i => T.triPos t_a (j_a + i)) := by
          rw [ha']; exact harea_a
        have hpos_b : (0 : ℝ) < triSignedArea (fun i => T.triPos t_b (j_b + i)) := by
          rw [hb']; exact harea_b
        linarith
      exact ⟨t_a, j_a, ht_a_in, hw_on_edge, hopp_eq.symm ▸ ht_b_out⟩
    · exact False.elim (hnot_vert t_b (Finset.mem_filter.mp ht_b_S).1 j_b hvb)
  · exact False.elim (hnot_vert t_a (Finset.mem_filter.mp ht_a_S).1 j_a hva)

/-! ### 2. Simple Polygons, Winding Jump Identity, and Winding Dichotomy (`{0, 2π}`) -/

/-- A simple closed polygon `P : List ℂ` in the plane: at least 3 distinct vertices, pairwise
disjoint open edges, and no vertex lies on any open edge. -/
def IsSimplePolygon (P : List ℂ) : Prop :=
  3 ≤ P.length ∧ P.Nodup ∧
  (∀ i j : Fin P.length, i ≠ j →
    Disjoint (openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))
             (openSeg P[j.val] (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))))) ∧
  (∀ i j : Fin P.length,
    P[j.val] ∉ openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))

/-- The union of all closed edges of a polygon `P : List ℂ`. -/
def polyTrace (P : List ℂ) : Set ℂ :=
  {z | ∃ i : Fin P.length, z ∈ closedSeg P[i.val]
    (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))}

lemma isClosed_closedSeg (u v : ℂ) : IsClosed (closedSeg u v) := by
  have himg : (fun t : ℝ => ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v) '' Set.Icc (0 : ℝ) 1 =
      closedSeg u v := by
    ext z; simp [closedSeg, Set.mem_Icc, and_assoc, eq_comm]
  rw [← himg]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

lemma isClosed_polyTrace (P : List ℂ) : IsClosed (polyTrace P) := by
  have heq : polyTrace P = ⋃ i : Fin P.length,
      closedSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) := by
    ext z; simp [polyTrace]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i => isClosed_closedSeg _ _

/-- Lexicographic order on `ℂ`: `(z.re, z.im) < (w.re, w.im)`. -/
def lexLt (z w : ℂ) : Prop :=
  z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)

lemma lexLt_irrefl (z : ℂ) : ¬ lexLt z z := by
  unfold lexLt; intro h; rcases h with h | ⟨_, h⟩ <;> linarith

lemma lexLt_trans {a b c : ℂ} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  unfold lexLt at *
  rcases h1 with h1 | ⟨h1e, h1i⟩ <;> rcases h2 with h2 | ⟨h2e, h2i⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨h1e.trans h2e, lt_trans h1i h2i⟩

lemma lexLt_trichotomy (a b : ℂ) : lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases lt_trichotomy a.re b.re with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.im b.im with hi | hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inl (Complex.ext h hi))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hi⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every nonempty list of distinct complex numbers has a unique lexicographic maximum. -/
lemma exists_lexMax_index (P : List ℂ) (hP : 1 ≤ P.length) (hnodup : P.Nodup) :
    ∃ i₀ : Fin P.length, ∀ j : Fin P.length, j ≠ i₀ → lexLt P[j.val] P[i₀.val] := by
  have hne : (Finset.univ : Finset (Fin P.length)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Induct on a nonempty `Finset (Fin P.length)`!
  suffices h : ∀ (S : Finset (Fin P.length)), S.Nonempty →
      ∃ i₀ ∈ S, ∀ j ∈ S, j ≠ i₀ → lexLt P[j.val] P[i₀.val] by
    obtain ⟨i₀, _, hi₀⟩ := h Finset.univ hne
    exact ⟨i₀, fun j hj => hi₀ j (Finset.mem_univ j) hj⟩
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
  | @insert a S ha ih =>
    intro _
    by_cases hS : S.Nonempty
    · obtain ⟨b, hbS, hb⟩ := ih hS
      have hne_ab : P[a.val] ≠ P[b.val] := fun h => by
        have hab : a = b := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
        exact ha (hab ▸ hbS)
      rcases lexLt_trichotomy P[a.val] P[b.val] with hlt | heq | hgt
      · refine ⟨b, Finset.mem_insert_of_mem hbS, fun j hj hjb => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact hlt
        · exact hb j hjS hjb
      · exact False.elim (hne_ab heq)
      · refine ⟨a, Finset.mem_insert_self a S, fun j hj hja => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact False.elim (hja rfl)
        · by_cases hjb : j = b
          · subst hjb; exact hgt
          · exact lexLt_trans (hb j hjS hjb) hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨a, Finset.mem_singleton_self a, fun j hj hja =>
        False.elim (hja (Finset.mem_singleton.mp hj))⟩

/-- A polygon rotated to put `P[0]` at its lex-max vertex is CCW iff `triSignedArea ![P[0], P[1], P[last]] > 0`. -/
def IsLexMaxCCW (P : List ℂ) : Prop :=
  IsSimplePolygon P ∧
  ∃ hP : 3 ≤ P.length,
    (∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega))) ∧
    (0 : ℝ) < triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]

/-- Helper: cyclic index shift `k ↦ (k + d) % n` preserves `windingSum`. -/
lemma windingSum_rotate (P : List ℂ) (d : ℕ) (z : ℂ) :
    windingSum (P.rotate d) z = windingSum P z := by
  by_cases h0 : P.length = 0
  · simp [windingSum, h0]
  have hpos : 0 < P.length := Nat.pos_of_ne_zero h0
  unfold windingSum
  let e : Fin (P.rotate d).length ≃ Fin P.length :=
    { toFun := fun i => ⟨(i.val + d) % P.length, Nat.mod_lt _ hpos⟩
      invFun := fun j => ⟨(j.val + P.length - d % P.length) % P.length, by
        rw [List.length_rotate]; exact Nat.mod_lt _ hpos⟩
      left_inv := fun i => by
        ext; dsimp
        have hi : i.val < P.length := by simpa [List.length_rotate] using i.isLt
        have hd : d % P.length < P.length := Nat.mod_lt d hpos
        have hstep : (i.val + d) % P.length = (i.val + d % P.length) % P.length := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.add_mod (i.val) (d % P.length), Nat.mod_eq_of_lt hi, Nat.mod_mod]
        rw [hstep]
        by_cases hle : i.val + d % P.length < P.length
        · rw [Nat.mod_eq_of_lt hle,
              show i.val + d % P.length + P.length - d % P.length = i.val + P.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hge : P.length ≤ i.val + d % P.length := by omega
          have hlt2 : i.val + d % P.length - P.length < P.length := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
              show i.val + d % P.length - P.length + P.length - d % P.length = i.val by omega,
              Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        ext; dsimp
        have hj : j.val < P.length := j.isLt
        have hd : d % P.length < P.length := Nat.mod_lt d hpos
        have hstep : ((j.val + P.length - d % P.length) % P.length + d) % P.length =
            ((j.val + P.length - d % P.length) % P.length + d % P.length) % P.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hstep]
        by_cases hle : j.val < d % P.length
        · have hlt : j.val + P.length - d % P.length < P.length := by omega
          rw [Nat.mod_eq_of_lt hlt,
              show j.val + P.length - d % P.length + d % P.length = j.val + P.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hge : P.length ≤ j.val + P.length - d % P.length := by omega
          have hsub : j.val + P.length - d % P.length - P.length = j.val - d % P.length := by omega
          have hlt : j.val - d % P.length < P.length := by omega
          rw [Nat.mod_eq_sub_mod hge, hsub, Nat.mod_eq_of_lt hlt,
              show j.val - d % P.length + d % P.length = j.val by omega,
              Nat.mod_eq_of_lt hj] }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < P.length := by simpa [List.length_rotate] using i.isLt
  have hlen : (P.rotate d).length = P.length := List.length_rotate P d
  have hget1 : (P.rotate d)[i.val] = P[(i.val + d) % P.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
  have hget2 : (P.rotate d)[(i.val + 1) % (P.rotate d).length]'(Nat.mod_lt _ (by omega)) =
      P[((i.val + d) % P.length + 1) % P.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
    congr 1
    have hlen' : (P.rotate d).length = P.length := List.length_rotate P d
    have hmod1 : (i.val + 1) % (P.rotate d).length = (i.val + 1) % P.length :=
      congrArg ((i.val + 1) % ·) hlen'
    rw [hmod1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i.val + d) % P.length), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  simp only [e, Equiv.coe_fn_mk, hget1, hget2]

/-- Helper: `arg (w⁻¹) = -arg w` for `w ∈ Complex.slitPlane`. -/
private lemma arg_inv_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.arg w⁻¹ = -Complex.arg w := by
  have him : Complex.arg w ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    rcases Complex.mem_slitPlane_iff.mp hw with hre | him'
    · linarith [h.1]
    · exact him' h.2
  rw [Complex.arg_inv, if_neg him]

/-- Reversing a polygon negates its `windingSum` at every point outside `polyTrace P`. -/
lemma windingSum_reverse (P : List ℂ) (hP : 1 ≤ P.length) {z : ℂ} (hz : z ∉ polyTrace P) :
    windingSum P.reverse z = -windingSum P z := by
  unfold windingSum
  rw [← Finset.sum_neg_distrib]
  -- Pair edge `j` of `P.reverse` (`P[n-1-j] → P[n-1-((j+1)%n)]`) with edge `(n-1-((j+1)%n))` of `P`!
  let n := P.length
  have hn : 0 < n := by omega
  let e : Fin P.reverse.length ≃ Fin P.length :=
    { toFun := fun j => ⟨(n - 1 - (j.val + 1) % n), by omega⟩
      invFun := fun i => ⟨(n - 1 - i.val + n - 1) % n, by rw [List.length_reverse]; exact Nat.mod_lt _ hn⟩
      left_inv := fun j => by
        ext; dsimp
        have hj : j.val < n := by simpa [n, List.length_reverse] using j.isLt
        by_cases hlast : j.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlast,
              show n - 1 - (n - 1 - (j.val + 1)) + n - 1 = j.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have heq : j.val + 1 = n := by omega
          rw [heq, Nat.mod_self, Nat.sub_zero, Nat.sub_self, zero_add,
              Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun i => by
        ext; dsimp
        have hi : i.val < n := i.isLt
        by_cases htop : i.val + 1 = n
        · have h1 : (n - 1 - i.val + n - 1) % n = n - 1 := by
            rw [show n - 1 - i.val + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self, Nat.sub_zero]; omega
        · have hlt : n - 1 - i.val - 1 < n := by omega
          have h1 : (n - 1 - i.val + n - 1) % n = n - 2 - i.val := by
            rw [show n - 1 - i.val + n - 1 = (n - 2 - i.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show n - 2 - i.val + 1 = n - 1 - i.val by omega,
              Nat.mod_eq_of_lt (by omega)]; omega }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < n := by simpa [n, List.length_reverse] using j.isLt
  have hrev_len : P.reverse.length = n := List.length_reverse
  have hk_eq : ((n - 1 - (j.val + 1) % n) + 1) % n = n - 1 - j.val := by
    by_cases hlast : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast, show n - 1 - (j.val + 1) + 1 = n - 1 - j.val by omega,
          Nat.mod_eq_of_lt (by omega)]
    · have heq : j.val + 1 = n := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero, show n - 1 + 1 = n by omega, Nat.mod_self]; omega
  have h1 : P.reverse[j.val] = P[n - 1 - j.val]'(by omega) := List.getElem_reverse (by simpa [hrev_len])
  have h2 : P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) =
      P[n - 1 - (j.val + 1) % n]'(by omega) := by
    have h1' : P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) =
        P[P.length - 1 - (j.val + 1) % P.reverse.length]'(by
          have := Nat.mod_lt (j.val + 1) (show 0 < P.reverse.length by omega); omega) :=
      List.getElem_reverse _
    rw [h1']
    congr 1
    simp [n, hrev_len]
  have havoid : z ∉ closedSeg (P[(e j).val])
      (P[((e j).val + 1) % P.length]'(Nat.mod_lt _ hn)) := fun h => hz ⟨e j, h⟩
  have hslit := div_sub_mem_slitPlane_of_not_mem_closedSeg havoid
  have hinv_eq : (P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) - z) /
      (P.reverse[j.val] - z) =
      ((P[((e j).val + 1) % P.length]'(Nat.mod_lt _ hn) - z) / (P[(e j).val] - z))⁻¹ := by
    rw [h1, h2, inv_div]
    simp only [e, Equiv.coe_fn_mk]
    have hpeq : P[n - 1 - j.val]'(by omega) =
        P[((n - 1 - (j.val + 1) % n) + 1) % P.length]'(Nat.mod_lt _ hn) := by
      congr 1; exact hk_eq.symm
    rw [hpeq]
  rw [hinv_eq, arg_inv_slit hslit]

private lemma windingSum_three (a b c z : ℂ) :
    windingSum [a, b, c] z =
      Complex.arg ((b - z) / (a - z)) + Complex.arg ((c - z) / (b - z)) +
      Complex.arg ((a - z) / (c - z)) := by
  unfold windingSum
  exact Fin.sum_univ_three (fun i : Fin 3 =>
    Complex.arg (([a, b, c][(i.val + 1) % 3]'(Nat.mod_lt _ (by omega)) - z) / ([a, b, c][i.val] - z)))

/-- `windingSum` of a positively oriented triangle at any point OUTSIDE its closed triangle is `0`! -/
lemma windingSum_tri_outside {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) {z : ℂ}
    (hz : z ∉ closedTriangle v) :
    windingSum [v 0, v 1, v 2] z = 0 := by
  let D : ℝ := 2 * triSignedArea v
  have hD : 0 < D := by simp only [D]; linarith
  let b : ℝ := cross2 (z - v 0) (v 2 - v 0) / D
  let c : ℝ := cross2 (v 1 - v 0) (z - v 0) / D
  let a : ℝ := 1 - b - c
  have hrec := (barycentric_unique hpos z).1
  -- Since `z ∉ closedTriangle v`, one of `a, b, c` is strictly negative!
  have hneg : a < 0 ∨ b < 0 ∨ c < 0 := by
    by_contra hnot
    push Not at hnot
    exact hz ⟨a, b, c, hnot.1, hnot.2.1, hnot.2.2, by simp only [a]; ring, hrec⟩
  -- Helper: if `∃ u : ℂ, u ≠ 0 ∧ ∀ j : Fin 3, 0 < ((v j - z) / u).re`, then `windingSum = 0`!
  have hhalf : ∀ u : ℂ, u ≠ 0 → (∀ j : Fin 3, 0 < ((v j - z) / u).re) →
      windingSum [v 0, v 1, v 2] z = 0 := by
    intro u hu hre
    have hstep : ∀ i j : Fin 3,
        Complex.arg ((v j - z) / (v i - z)) =
        Complex.arg ((v j - z) / u) - Complex.arg ((v i - z) / u) := by
      intro i j
      rw [show (v j - z) / (v i - z) = ((v j - z) / u) / ((v i - z) / u) by field_simp [hu]]
      exact arg_div_eq_sub_of_pos_re (hre i) (hre j)
    rw [windingSum_three, hstep 0 1, hstep 1 2, hstep 2 0]; ring
  -- For any edge `w = v (k+2) - v (k+1)`, `((p - z) / (Complex.I * w)).re = cross2 w (p - z) / ‖w‖²`!
  have hre_formula : ∀ (w p : ℂ), w ≠ 0 →
      ((p - z) / (Complex.I * w)).re = cross2 w (p - z) / Complex.normSq w := by
    intro w p hw
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add, Complex.normSq_mul, Complex.normSq_I,
      Complex.sub_re, Complex.sub_im, cross2]
    ring
  have hne_side : ∀ i j : Fin 3, i ≠ j → v j - v i ≠ 0 := by
    intro i j hij heq
    have hveq : v j = v i := sub_eq_zero.mp heq
    have h0 : triSignedArea v = 0 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change v 1 = v 0 at hveq; unfold triSignedArea; rw [hveq]; simp
      · change v 2 = v 0 at hveq; unfold triSignedArea; rw [hveq]; simp
      · change v 0 = v 1 at hveq; unfold triSignedArea; rw [← hveq]; simp
      · exact absurd rfl hij
      · change v 2 = v 1 at hveq; unfold triSignedArea; rw [hveq]; ring
      · change v 0 = v 2 at hveq; unfold triSignedArea; rw [← hveq]; simp
      · change v 1 = v 2 at hveq; unfold triSignedArea; rw [← hveq]; ring
      · exact absurd rfl hij
    linarith
  have ha_eq : cross2 (v 2 - v 1) (z - v 1) = a * D := by
    have hD_eq : D = cross2 (v 1 - v 0) (v 2 - v 0) := by simp only [D, triSignedArea, cross2]; ring
    simp only [a, b, c]
    have hD_ne : D ≠ 0 := ne_of_gt hD
    field_simp [hD_ne]
    rw [hD_eq]; simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
  have hb_eq : cross2 (v 0 - v 2) (z - v 2) = b * D := by
    simp only [b]
    rw [div_mul_cancel₀ _ (ne_of_gt hD)]
    simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
  have hc_eq : cross2 (v 1 - v 0) (z - v 0) = c * D := by
    simp only [c]
    rw [div_mul_cancel₀ _ (ne_of_gt hD)]
  rcases hneg with ha_neg | hb_neg | hc_neg
  · have hw : v 2 - v 1 ≠ 0 := hne_side 1 2 (by decide)
    apply hhalf (Complex.I * (v 2 - v 1)) (mul_ne_zero Complex.I_ne_zero hw)
    intro j; rw [hre_formula _ _ hw]
    apply div_pos _ (Complex.normSq_pos.mpr hw)
    have h1 : cross2 (v 2 - v 1) (v 1 - z) = -a * D := by
      have : cross2 (v 2 - v 1) (v 1 - z) = -cross2 (v 2 - v 1) (z - v 1) := by
        simp [cross2]; ring
      rw [this, ha_eq]; ring
    fin_cases j
    · change 0 < cross2 (v 2 - v 1) (v 0 - z)
      have : cross2 (v 2 - v 1) (v 0 - z) = D + cross2 (v 2 - v 1) (v 1 - z) := by
        simp [D, cross2, triSignedArea]; ring
      rw [this, h1]; nlinarith
    · change 0 < cross2 (v 2 - v 1) (v 1 - z)
      rw [h1]; nlinarith
    · change 0 < cross2 (v 2 - v 1) (v 2 - z)
      have : cross2 (v 2 - v 1) (v 2 - z) = cross2 (v 2 - v 1) (v 1 - z) := by
        simp [cross2]; ring
      rw [this, h1]; nlinarith
  · have hw : v 0 - v 2 ≠ 0 := hne_side 2 0 (by decide)
    apply hhalf (Complex.I * (v 0 - v 2)) (mul_ne_zero Complex.I_ne_zero hw)
    intro j; rw [hre_formula _ _ hw]
    apply div_pos _ (Complex.normSq_pos.mpr hw)
    have h1 : cross2 (v 0 - v 2) (v 2 - z) = -b * D := by
      have : cross2 (v 0 - v 2) (v 2 - z) = -cross2 (v 0 - v 2) (z - v 2) := by
        simp [cross2]; ring
      rw [this, hb_eq]; ring
    fin_cases j
    · change 0 < cross2 (v 0 - v 2) (v 0 - z)
      have : cross2 (v 0 - v 2) (v 0 - z) = cross2 (v 0 - v 2) (v 2 - z) := by
        simp [cross2]; ring
      rw [this, h1]; nlinarith
    · change 0 < cross2 (v 0 - v 2) (v 1 - z)
      have : cross2 (v 0 - v 2) (v 1 - z) = D + cross2 (v 0 - v 2) (v 2 - z) := by
        simp [D, cross2, triSignedArea]; ring
      rw [this, h1]; nlinarith
    · change 0 < cross2 (v 0 - v 2) (v 2 - z)
      rw [h1]; nlinarith
  · have hw : v 1 - v 0 ≠ 0 := hne_side 0 1 (by decide)
    apply hhalf (Complex.I * (v 1 - v 0)) (mul_ne_zero Complex.I_ne_zero hw)
    intro j; rw [hre_formula _ _ hw]
    apply div_pos _ (Complex.normSq_pos.mpr hw)
    have h1 : cross2 (v 1 - v 0) (v 0 - z) = -c * D := by
      have : cross2 (v 1 - v 0) (v 0 - z) = -cross2 (v 1 - v 0) (z - v 0) := by
        simp [cross2]; ring
      rw [this, hc_eq]; ring
    fin_cases j
    · change 0 < cross2 (v 1 - v 0) (v 0 - z)
      rw [h1]; nlinarith
    · change 0 < cross2 (v 1 - v 0) (v 1 - z)
      have : cross2 (v 1 - v 0) (v 1 - z) = cross2 (v 1 - v 0) (v 0 - z) := by
        simp [cross2]; ring
      rw [this, h1]; nlinarith
    · change 0 < cross2 (v 1 - v 0) (v 2 - z)
      have : cross2 (v 1 - v 0) (v 2 - z) = D + cross2 (v 1 - v 0) (v 0 - z) := by
        simp [D, cross2, triSignedArea]; ring
      rw [this, h1]; nlinarith

/-- `windingSum` of a positively oriented triangle at any point in its `openTriangle` is `2 * π`! -/
lemma windingSum_tri_open {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) {z : ℂ}
    (hz : z ∈ openTriangle v) :
    windingSum [v 0, v 1, v 2] z = 2 * Real.pi := by
  rcases hz with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  let z₀ : ℂ := (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2
  have hD : 0 < 2 * triSignedArea v := by linarith
  have him_div : ∀ (p q : ℂ), p ≠ 0 → 0 < cross2 p q → 0 < (q / p).im := by
    intro p q hp hcr
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by unfold cross2 at hcr; linarith) (Complex.normSq_pos.mpr hp)
  have hcr01 : 0 < cross2 (v 0 - z₀) (v 1 - z₀) := by
    have hEq : cross2 (v 0 - z₀) (v 1 - z₀) = c * (2 * triSignedArea v) := by
      have ha_eq : a = 1 - b - c := by linarith
      simp only [z₀, ha_eq, cross2, triSignedArea, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hEq]; positivity
  have hcr12 : 0 < cross2 (v 1 - z₀) (v 2 - z₀) := by
    have hEq : cross2 (v 1 - z₀) (v 2 - z₀) = a * (2 * triSignedArea v) := by
      have hc_eq : c = 1 - a - b := by linarith
      simp only [z₀, hc_eq, cross2, triSignedArea, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hEq]; positivity
  have hcr20 : 0 < cross2 (v 2 - z₀) (v 0 - z₀) := by
    have hEq : cross2 (v 2 - z₀) (v 0 - z₀) = b * (2 * triSignedArea v) := by
      have ha_eq : a = 1 - b - c := by linarith
      simp only [z₀, ha_eq, cross2, triSignedArea, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hEq]; positivity
  have hne0 : v 0 - z₀ ≠ 0 := fun h => by rw [h] at hcr01; simp [cross2] at hcr01
  have hne1 : v 1 - z₀ ≠ 0 := fun h => by rw [h] at hcr12; simp [cross2] at hcr12
  have hne2 : v 2 - z₀ ≠ 0 := fun h => by rw [h] at hcr20; simp [cross2] at hcr20
  have harg01 : 0 < Complex.arg ((v 1 - z₀) / (v 0 - z₀)) ∧
      Complex.arg ((v 1 - z₀) / (v 0 - z₀)) < Real.pi :=
    ⟨arg_pos_of_im_pos (him_div _ _ hne0 hcr01),
     lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
      have := (Complex.arg_eq_pi_iff.mp heq).2
      linarith [him_div _ _ hne0 hcr01]⟩
  have harg12 : 0 < Complex.arg ((v 2 - z₀) / (v 1 - z₀)) ∧
      Complex.arg ((v 2 - z₀) / (v 1 - z₀)) < Real.pi :=
    ⟨arg_pos_of_im_pos (him_div _ _ hne1 hcr12),
     lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
      have := (Complex.arg_eq_pi_iff.mp heq).2
      linarith [him_div _ _ hne1 hcr12]⟩
  have harg20 : 0 < Complex.arg ((v 0 - z₀) / (v 2 - z₀)) ∧
      Complex.arg ((v 0 - z₀) / (v 2 - z₀)) < Real.pi :=
    ⟨arg_pos_of_im_pos (him_div _ _ hne2 hcr20),
     lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
      have := (Complex.arg_eq_pi_iff.mp heq).2
      linarith [him_div _ _ hne2 hcr20]⟩
  -- `z₀` avoids all 3 sides because each side has `cross2 = 0` whereas `hcr01, hcr12, hcr20 > 0`!
  have havoid : ∀ i : Fin ([v 0, v 1, v 2] : List ℂ).length,
      z₀ ∉ closedSeg ([v 0, v 1, v 2][i.val])
        ([v 0, v 1, v 2][(i.val + 1) % 3]'(Nat.mod_lt _ (by omega))) := by
    intro i ⟨t, _, _, hzt⟩
    have hcr0 : ∀ p q : ℂ, cross2 (p - (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q))
        (q - (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q)) = 0 := by
      intro p q; simp [cross2]; ring
    rcases i with ⟨idx, hidx⟩
    have hidx3 : idx < 3 := hidx
    interval_cases idx
    · simp only [Nat.zero_add, Nat.one_mod, List.getElem_cons_zero, List.getElem_cons_succ] at hzt
      rw [hzt] at hcr01; linarith [hcr0 (v 0) (v 1)]
    · simp only [show (1 + 1) % 3 = 2 from rfl, List.getElem_cons_zero, List.getElem_cons_succ] at hzt
      rw [hzt] at hcr12; linarith [hcr0 (v 1) (v 2)]
    · simp only [show (2 + 1) % 3 = 0 from rfl, List.getElem_cons_zero, List.getElem_cons_succ] at hzt
      rw [hzt] at hcr20; linarith [hcr0 (v 2) (v 0)]
  obtain ⟨k, hk⟩ := windingSum_exists_int [v 0, v 1, v 2] (by norm_num) z₀ havoid
  have hsum := windingSum_three (v 0) (v 1) (v 2) z₀
  have hpos_sum : 0 < (k : ℝ) * (2 * Real.pi) := by linarith
  have hlt_sum : (k : ℝ) * (2 * Real.pi) < 3 * Real.pi := by linarith
  have hk_gt : (0 : ℤ) < k := by
    have : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk_lt : k < 2 := by
    have : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk1 : k = 1 := by omega
  rw [hk, hk1]; simp

/-- **Exact Winding Jump Across an Edge of a Simple Polygon**:
For any simple polygon `P` and edge `i`, letting `m = (P[i] + P[i+1]) / 2` and `n_L = I * (P[i+1] - P[i]) / ‖P[i+1] - P[i]‖`,
for all sufficiently small `ε > 0`, `m ± ε n_L ∉ polyTrace P` and
`windingSum P (m + ε n_L) - windingSum P (m - ε n_L) = 2 * π`! -/
lemma windingSum_jump_across_edge {P : List ℂ} (hP : IsSimplePolygon P) (i : Fin P.length) :
    let u := P[i.val]
    let v := P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    let m := (u + v) / 2
    let n_L := Complex.I * (v - u) / ((‖v - u‖ : ℝ) : ℂ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      m + (ε : ℂ) * n_L ∉ polyTrace P ∧
      m - (ε : ℂ) * n_L ∉ polyTrace P ∧
      windingSum P (m + (ε : ℂ) * n_L) - windingSum P (m - (ε : ℂ) * n_L) = 2 * Real.pi := by
  intro u v m n_L
  have hlen3 : 3 ≤ P.length := hP.1
  have hne_uv : v - u ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have hinj := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
    have h1 : (i.val + 1) % P.length ≠ i.val := by
      by_cases hlt : i.val + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have : i.val + 1 = P.length := by omega
        rw [this, Nat.mod_self]; omega
    exact h1 hinj
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hne_uv
  have hm_open : m ∈ openSeg u v := ⟨1 / 2, by norm_num, by norm_num, by simp only [m]; push_cast; ring⟩
  -- `m` does NOT lie on any other closed edge `j ≠ i` of `P`!
  have hm_not_other : ∀ j : Fin P.length, j ≠ i →
      m ∉ closedSeg P[j.val] (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega))) := by
    intro j hji ⟨t, ht0, ht1, hmt⟩
    by_cases ht0' : t = 0
    · rw [ht0'] at hmt; simp at hmt
      exact hP.2.2.2 i j (hmt ▸ hm_open)
    · by_cases ht1' : t = 1
      · rw [ht1'] at hmt; simp at hmt
        exact hP.2.2.2 i ⟨(j.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ (hmt ▸ hm_open)
      · exact Set.disjoint_left.mp (hP.2.2.1 i j hji.symm) hm_open
          ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hmt⟩
  -- Closed union of all other edges does not contain `m` -> positive distance `δ₁`!
  let K_other : Set ℂ := ⋃ j ∈ (Finset.univ.erase i : Set (Fin P.length)),
    closedSeg P[j.val] (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))
  have hK_closed : IsClosed K_other :=
    (Finset.univ.erase i).finite_toSet.isClosed_biUnion fun j _ => isClosed_closedSeg _ _
  have hm_not_K : m ∉ K_other := by
    intro hmem
    simp only [K_other, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
    rcases hmem with ⟨j, hji, hmj⟩
    exact hm_not_other j hji hmj
  obtain ⟨δ₁, hδ₁_pos, hδ₁_disj⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl m hm_not_K
  -- Continuity of `g_j(z) = arg((P[j+1] - z) / (P[j] - z))` at `m` for every `j ≠ i`!
  let g : Fin P.length → ℂ → ℝ := fun j z =>
    Complex.arg ((P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[j.val] - z))
  have hsum_cont : ContinuousAt (fun z => ∑ j ∈ Finset.univ.erase i, g j z) m := by
    have hrec : ∀ S : Finset (Fin P.length), (∀ j ∈ S, j ≠ i) →
        ContinuousAt (fun z => ∑ j ∈ S, g j z) m := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using continuousAt_const
      | @insert j S hjs ih =>
        intro hneS
        simp_rw [Finset.sum_insert hjs]
        refine ContinuousAt.add ?_ (ih fun k hk => hneS k (Finset.mem_insert_of_mem hk))
        have hji : j ≠ i := hneS j (Finset.mem_insert_self j S)
        have havoid := hm_not_other j hji
        have hne_j : P[j.val] - m ≠ 0 := fun h =>
          havoid ⟨0, le_refl 0, zero_le_one, by simp [sub_eq_zero.mp h]⟩
        have hdiv_cont : ContinuousAt
            (fun z => (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[j.val] - z)) m :=
          (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hne_j
        exact (Complex.continuousAt_arg (div_sub_mem_slitPlane_of_not_mem_closedSeg havoid)).comp
          (f := fun z => (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[j.val] - z)) hdiv_cont
    exact hrec (Finset.univ.erase i) fun j hj => (Finset.mem_erase.mp hj).1
  obtain ⟨δ₂, hδ₂_pos, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hsum_cont (Real.pi / 4) (by positivity)
  let δ : ℝ := min (min δ₁ δ₂) (‖v - u‖ / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
  have hnorm_nL : ‖n_L‖ = 1 := by
    simp only [n_L, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnorm_pos, div_self (ne_of_gt hnorm_pos)]
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt => ?_⟩
  let zPlus : ℂ := m + (ε : ℂ) * n_L
  let zMinus : ℂ := m - (ε : ℂ) * n_L
  have hdist_plus : dist zPlus m = ε := by
    rw [dist_eq_norm]; simp [zPlus, norm_mul, hnorm_nL, abs_of_pos hε_pos]
  have hdist_minus : dist zMinus m = ε := by
    rw [dist_eq_norm]
    have : zMinus - m = -((ε : ℂ) * n_L) := by simp [zMinus]
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, hnorm_nL, mul_one]
  -- `zPlus, zMinus` avoid edge `i` (since `cross2 (v - u) (z ± m - u) = ± ε ‖v - u‖ ≠ 0`)!
  have hnsq_vu : (v - u).re ^ 2 + (v - u).im ^ 2 = ‖v - u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcr_plus : cross2 (v - u) (zPlus - u) = ε * ‖v - u‖ := by
    have hsub : zPlus - u = ((1 / 2 : ℝ) : ℂ) * (v - u) + (ε : ℂ) * n_L := by
      simp only [zPlus, m]; push_cast; ring
    have hnL_re : n_L.re = -(v - u).im / ‖v - u‖ := by
      simp only [n_L, Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    have hnL_im : n_L.im = (v - u).re / ‖v - u‖ := by
      simp only [n_L, Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [hsub]; unfold cross2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hnL_re, hnL_im]
    have : (v - u).re * ((1 / 2 : ℝ) * (v - u).im + ε * ((v - u).re / ‖v - u‖)) -
        (v - u).im * ((1 / 2 : ℝ) * (v - u).re + ε * (-(v - u).im / ‖v - u‖)) =
        ε * ((v - u).re ^ 2 + (v - u).im ^ 2) / ‖v - u‖ := by ring
    rw [this, hnsq_vu]
    field_simp [ne_of_gt hnorm_pos]
  have hcr_minus : cross2 (v - u) (zMinus - u) = -(ε * ‖v - u‖) := by
    have hsub : zMinus - u = ((1 / 2 : ℝ) : ℂ) * (v - u) - (ε : ℂ) * n_L := by
      simp only [zMinus, m]; push_cast; ring
    have hnL_re : n_L.re = -(v - u).im / ‖v - u‖ := by
      simp only [n_L, Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    have hnL_im : n_L.im = (v - u).re / ‖v - u‖ := by
      simp only [n_L, Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [hsub]; unfold cross2
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hnL_re, hnL_im]
    have hEq : (v.re - u.re) * ((1 / 2 : ℝ) * (v.im - u.im) - ε * ((v.re - u.re) / ‖v - u‖)) -
        (v.im - u.im) * ((1 / 2 : ℝ) * (v.re - u.re) - ε * (-(v.im - u.im) / ‖v - u‖)) =
        -(ε * ((v - u).re ^ 2 + (v - u).im ^ 2) / ‖v - u‖) := by
      simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [hEq, hnsq_vu]
    field_simp [ne_of_gt hnorm_pos]
  have hcr_seg : ∀ p ∈ closedSeg u v, cross2 (v - u) (p - u) = 0 := by
    rintro p ⟨t, _, _, rfl⟩
    have : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v - u = (t : ℂ) * (v - u) := by push_cast; ring
    rw [this]; simp [cross2]; ring
  have hplus_not : zPlus ∉ polyTrace P := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; linarith [hcr_seg zPlus hj, mul_pos hε_pos hnorm_pos]
    · have hball : zPlus ∈ Metric.ball m δ₁ := by
        rw [Metric.mem_ball, hdist_plus]
        exact lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      exact hδ₁_disj hball (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) hj)
  have hminus_not : zMinus ∉ polyTrace P := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; linarith [hcr_seg zMinus hj, mul_pos hε_pos hnorm_pos]
    · have hball : zMinus ∈ Metric.ball m δ₁ := by
        rw [Metric.mem_ball, hdist_minus]
        exact lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      exact hδ₁_disj hball (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) hj)
  refine ⟨hplus_not, hminus_not, ?_⟩
  -- Compute edge-`i` term explicitly: `w = (v - u) / ‖v - u‖`, `h = ‖v - u‖ / 2 > 2 ε`!
  set h : ℝ := ‖v - u‖ / 2
  have hh_pos : 0 < h := by positivity
  have hε_lt_h : ε < h / 2 := by
    have h1 : δ ≤ ‖v - u‖ / 4 := min_le_right _ _
    simp only [h]; linarith
  let w : ℂ := (v - u) / ((‖v - u‖ : ℝ) : ℂ)
  have hw_ne : w ≠ 0 := div_ne_zero hne_uv (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos))
  have hvu_w : v - u = (2 * h : ℂ) * w := by
    simp only [h, w]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)]
  have hnL_w : n_L = Complex.I * w := by simp only [n_L, w]; ring
  have hratio_plus : (v - zPlus) / (u - zPlus) =
      (((ε ^ 2 - h ^ 2) / (h ^ 2 + ε ^ 2) : ℝ) : ℂ) +
      (((2 * h * ε) / (h ^ 2 + ε ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hnum : v - zPlus = ((h : ℂ) - (ε : ℂ) * Complex.I) * w := by
      have : v - m = (h : ℂ) * w := by
        simp only [m]; rw [show v - (u + v) / 2 = (v - u) / 2 by ring, hvu_w]; ring
      simp only [zPlus, hnL_w]; linear_combination this
    have hden : u - zPlus = (-(h : ℂ) - (ε : ℂ) * Complex.I) * w := by
      have : u - m = -(h : ℂ) * w := by
        simp only [m]; rw [show u - (u + v) / 2 = -(v - u) / 2 by ring, hvu_w]; ring
      simp only [zPlus, hnL_w]; linear_combination this
    rw [hnum, hden, mul_div_mul_right _ _ hw_ne]
    have hden_ne : -(h : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := fun hc => by
      have := congrArg Complex.re hc; simp at this; linarith
    rw [div_eq_iff hden_ne]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, neg_zero]
      field_simp [show h ^ 2 + ε ^ 2 ≠ 0 by positivity]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, neg_zero]
      field_simp [show h ^ 2 + ε ^ 2 ≠ 0 by positivity]; ring
  have hratio_minus : (v - zMinus) / (u - zMinus) =
      (((ε ^ 2 - h ^ 2) / (h ^ 2 + ε ^ 2) : ℝ) : ℂ) +
      ((-(2 * h * ε) / (h ^ 2 + ε ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hnum : v - zMinus = ((h : ℂ) + (ε : ℂ) * Complex.I) * w := by
      have : v - m = (h : ℂ) * w := by
        simp only [m]; rw [show v - (u + v) / 2 = (v - u) / 2 by ring, hvu_w]; ring
      simp only [zMinus, hnL_w]; linear_combination this
    have hden : u - zMinus = (-(h : ℂ) + (ε : ℂ) * Complex.I) * w := by
      have : u - m = -(h : ℂ) * w := by
        simp only [m]; rw [show u - (u + v) / 2 = -(v - u) / 2 by ring, hvu_w]; ring
      simp only [zMinus, hnL_w]; linear_combination this
    rw [hnum, hden, mul_div_mul_right _ _ hw_ne]
    have hden_ne : -(h : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := fun hc => by
      have := congrArg Complex.re hc; simp at this; linarith
    rw [div_eq_iff hden_ne]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, neg_zero]
      field_simp [show h ^ 2 + ε ^ 2 ≠ 0 by positivity]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, neg_zero]
      field_simp [show h ^ 2 + ε ^ 2 ≠ 0 by positivity]; ring
  -- `g i zPlus ∈ (π/2, π)` and `g i zMinus ∈ (-π, -π/2)`!
  have hgi_plus : Real.pi / 2 < g i zPlus ∧ g i zPlus < Real.pi := by
    have hre_neg : ((v - zPlus) / (u - zPlus)).re < 0 := by
      rw [hratio_plus]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have him_pos : 0 < ((v - zPlus) / (u - zPlus)).im := by
      rw [hratio_plus]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, zero_mul, zero_add, add_zero]
      exact div_pos (by positivity) (by positivity)
    have harg_pos : 0 < g i zPlus := arg_pos_of_im_pos him_pos
    have harg_lt_pi : g i zPlus < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
      have := (Complex.arg_eq_pi_iff.mp heq).2; linarith
    have harg_gt_half : Real.pi / 2 < g i zPlus := by
      by_contra hle
      push Not at hle
      have hre_nn : 0 ≤ ((v - zPlus) / (u - zPlus)).re := by
        have := Complex.cos_arg (show (v - zPlus) / (u - zPlus) ≠ 0 from fun hc => by simp [hc] at him_pos)
        have hcos : 0 ≤ Real.cos (g i zPlus) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
        have hnorm : 0 ≤ ‖(v - zPlus) / (u - zPlus)‖ := norm_nonneg _
        have hmul := mul_nonneg hcos hnorm
        rw [this, div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr (fun hc => by simp [hc] at him_pos)))] at hmul
        exact hmul
      linarith
    exact ⟨harg_gt_half, harg_lt_pi⟩
  have hgi_minus : -Real.pi < g i zMinus ∧ g i zMinus < -(Real.pi / 2) := by
    have hre_neg : ((v - zMinus) / (u - zMinus)).re < 0 := by
      rw [hratio_minus]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have him_neg : ((v - zMinus) / (u - zMinus)).im < 0 := by
      rw [hratio_minus]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, zero_mul, zero_add, add_zero]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have harg_neg : g i zMinus < 0 := arg_neg_of_im_neg him_neg
    have harg_gt_npi : -Real.pi < g i zMinus := Complex.neg_pi_lt_arg _
    have harg_lt_nhalf : g i zMinus < -(Real.pi / 2) := by
      by_contra hge
      push Not at hge
      have hre_nn : 0 ≤ ((v - zMinus) / (u - zMinus)).re := by
        have hne_z : (v - zMinus) / (u - zMinus) ≠ 0 := fun hc => by simp [hc] at him_neg
        have hcos : 0 ≤ Real.cos (g i zMinus) := Real.cos_nonneg_of_mem_Icc ⟨hge, by linarith⟩
        have hmul := mul_nonneg hcos (norm_nonneg ((v - zMinus) / (u - zMinus)))
        rw [Complex.cos_arg hne_z, div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hne_z))] at hmul
        exact hmul
      linarith
    exact ⟨harg_gt_npi, harg_lt_nhalf⟩
  -- Other edges sum difference is `< π / 2`!
  have hother_bd : |(∑ j ∈ Finset.univ.erase i, g j zPlus) -
      (∑ j ∈ Finset.univ.erase i, g j zMinus)| < Real.pi / 2 := by
    have h1 := hδ₂_bd (by rw [hdist_plus]; exact lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
    have h2 := hδ₂_bd (by rw [hdist_minus]; exact lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
    rw [Real.dist_eq] at h1 h2
    have htri := abs_sub_le (∑ j ∈ Finset.univ.erase i, g j zPlus)
      (∑ j ∈ Finset.univ.erase i, g j m) (∑ j ∈ Finset.univ.erase i, g j zMinus)
    rw [abs_sub_comm (∑ j ∈ Finset.univ.erase i, g j m)] at htri
    linarith
  -- Combine with integer quantization of `windingSum P zPlus - windingSum P zMinus`!
  obtain ⟨k₁, hk₁⟩ := windingSum_exists_int P (by omega) zPlus (fun j hj => hplus_not ⟨j, hj⟩)
  obtain ⟨k₂, hk₂⟩ := windingSum_exists_int P (by omega) zMinus (fun j hj => hminus_not ⟨j, hj⟩)
  have hsplit_p : windingSum P zPlus = g i zPlus + ∑ j ∈ Finset.univ.erase i, g j zPlus := by
    unfold windingSum; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsplit_m : windingSum P zMinus = g i zMinus + ∑ j ∈ Finset.univ.erase i, g j zMinus := by
    unfold windingSum; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiff_lo : Real.pi / 2 < windingSum P zPlus - windingSum P zMinus := by
    linarith [(abs_lt.mp hother_bd).1, hgi_plus.1, hgi_minus.2]
  have hdiff_hi : windingSum P zPlus - windingSum P zMinus < 5 * Real.pi / 2 := by
    linarith [(abs_lt.mp hother_bd).2, hgi_plus.2, hgi_minus.1]
  have hk_eq : ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi) = windingSum P zPlus - windingSum P zMinus := by
    push_cast; linarith
  have hk_gt : (0 : ℤ) < k₁ - k₂ := by
    have : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk_lt : k₁ - k₂ < 2 := by
    have : ((k₁ - k₂ : ℤ) : ℝ) < 2 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk1 : k₁ - k₂ = 1 := by omega
  rw [← hk_eq, hk1]; simp

/-! ### 2b. Winding Dichotomy `{0, 2π}` for Simple CCW Polygons -/

lemma isSimplePolygon_rotate {P : List ℂ} (hP : IsSimplePolygon P) (d : ℕ) :
    IsSimplePolygon (P.rotate d) := by
  have hlen3 : 3 ≤ P.length := hP.1
  have hpos : 0 < P.length := by omega
  have hrot_len : (P.rotate d).length = P.length := List.length_rotate P d
  refine ⟨by omega, List.nodup_rotate.mpr hP.2.1, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < P.length := by omega
    have hj : j.val < P.length := by omega
    have hidx : ∀ (k : Fin (P.rotate d).length),
        (P.rotate d)[k.val] = P[(k.val + d) % P.length]'(Nat.mod_lt _ hpos) ∧
        (P.rotate d)[(k.val + 1) % (P.rotate d).length]'(Nat.mod_lt _ (by omega)) =
          P[((k.val + d) % P.length + 1) % P.length]'(Nat.mod_lt _ hpos) := by
      intro k
      refine ⟨by rw [List.getElem_rotate], ?_⟩
      rw [List.getElem_rotate]
      congr 1
      have hmod1 : (k.val + 1) % (P.rotate d).length = (k.val + 1) % P.length :=
        congrArg ((k.val + 1) % ·) hrot_len
      rw [hmod1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((k.val + d) % P.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [(hidx i).1, (hidx i).2, (hidx j).1, (hidx j).2]
    refine hP.2.2.1 ⟨(i.val + d) % P.length, Nat.mod_lt _ hpos⟩
      ⟨(j.val + d) % P.length, Nat.mod_lt _ hpos⟩ ?_
    intro heq
    have hval : (i.val + d) % P.length = (j.val + d) % P.length := congrArg Fin.val heq
    have hi_lt : i.val < P.length := by have := i.isLt; omega
    have hj_lt : j.val < P.length := by have := j.isLt; omega
    apply hij; ext
    have hd : d % P.length < P.length := Nat.mod_lt d hpos
    have h1 : (i.val + d % P.length) % P.length = (j.val + d % P.length) % P.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod j.val, Nat.mod_mod, ← Nat.add_mod]
      exact hval
    by_cases h1i : i.val + d % P.length < P.length <;> by_cases h1j : j.val + d % P.length < P.length
    · rw [Nat.mod_eq_of_lt h1i, Nat.mod_eq_of_lt h1j] at h1; omega
    · have hge : P.length ≤ j.val + d % P.length := by omega
      have hltj : j.val + d % P.length - P.length < P.length := by omega
      rw [Nat.mod_eq_of_lt h1i, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hltj] at h1; omega
    · have hge : P.length ≤ i.val + d % P.length := by omega
      have hlti : i.val + d % P.length - P.length < P.length := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt h1j] at h1; omega
    · have hgei : P.length ≤ i.val + d % P.length := by omega
      have hgej : P.length ≤ j.val + d % P.length := by omega
      have hlti : i.val + d % P.length - P.length < P.length := by omega
      have hltj : j.val + d % P.length - P.length < P.length := by omega
      rw [Nat.mod_eq_sub_mod hgei, Nat.mod_eq_of_lt hlti,
          Nat.mod_eq_sub_mod hgej, Nat.mod_eq_of_lt hltj] at h1; omega
  · intro i j
    have hi' : i.val < P.length := by have := i.isLt; omega
    have hj' : j.val < P.length := by have := j.isLt; omega
    have h1 : (P.rotate d)[i.val] = P[(i.val + d) % P.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]
    have h2 : (P.rotate d)[(i.val + 1) % (P.rotate d).length]'(Nat.mod_lt _ (by omega)) =
        P[((i.val + d) % P.length + 1) % P.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]; congr 1
      have hmod1 : (i.val + 1) % (P.rotate d).length = (i.val + 1) % P.length :=
        congrArg ((i.val + 1) % ·) hrot_len
      rw [hmod1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + d) % P.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have h3 : (P.rotate d)[j.val] = P[(j.val + d) % P.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]
    rw [h1, h2, h3]
    exact hP.2.2.2 ⟨(i.val + d) % P.length, Nat.mod_lt _ hpos⟩
      ⟨(j.val + d) % P.length, Nat.mod_lt _ hpos⟩

lemma polyTrace_rotate (P : List ℂ) (d : ℕ) : polyTrace (P.rotate d) = polyTrace P := by
  by_cases h0 : P.length = 0
  · ext z; simp [polyTrace, h0]
  have hpos : 0 < P.length := Nat.pos_of_ne_zero h0
  have hrot_len : (P.rotate d).length = P.length := List.length_rotate P d
  ext z; simp only [polyTrace, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨(i.val + d) % P.length, Nat.mod_lt _ hpos⟩, ?_⟩
    have h1 : (P.rotate d)[i.val] = P[(i.val + d) % P.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]
    have h2 : (P.rotate d)[(i.val + 1) % (P.rotate d).length]'(Nat.mod_lt _ (by omega)) =
        P[((i.val + d) % P.length + 1) % P.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]; congr 1
      have hmod1 : (i.val + 1) % (P.rotate d).length = (i.val + 1) % P.length :=
        congrArg ((i.val + 1) % ·) hrot_len
      rw [hmod1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + d) % P.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rwa [h1, h2] at hi
  · rintro ⟨j, hj⟩
    let i : Fin (P.rotate d).length :=
      ⟨(j.val + P.length - d % P.length) % P.length, by rw [hrot_len]; exact Nat.mod_lt _ hpos⟩
    refine ⟨i, ?_⟩
    have hback : (i.val + d) % P.length = j.val := by
      simp only [i]
      have hj' : j.val < P.length := j.isLt
      have hd : d % P.length < P.length := Nat.mod_lt d hpos
      have hstep : ((j.val + P.length - d % P.length) % P.length + d) % P.length =
          ((j.val + P.length - d % P.length) % P.length + d % P.length) % P.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hstep]
      by_cases hle : j.val < d % P.length
      · have hlt : j.val + P.length - d % P.length < P.length := by omega
        rw [Nat.mod_eq_of_lt hlt,
            show j.val + P.length - d % P.length + d % P.length = j.val + P.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj']
      · have hge : P.length ≤ j.val + P.length - d % P.length := by omega
        have hsub : j.val + P.length - d % P.length - P.length = j.val - d % P.length := by omega
        have hlt : j.val - d % P.length < P.length := by omega
        rw [Nat.mod_eq_sub_mod hge, hsub, Nat.mod_eq_of_lt hlt,
            show j.val - d % P.length + d % P.length = j.val by omega,
            Nat.mod_eq_of_lt hj']
    have h1 : (P.rotate d)[i.val] = P[j.val] := by
      rw [List.getElem_rotate]; congr 1
    have h2 : (P.rotate d)[(i.val + 1) % (P.rotate d).length]'(Nat.mod_lt _ (by omega)) =
        P[(j.val + 1) % P.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate]; congr 1
      have hmod1 : (i.val + 1) % (P.rotate d).length = (i.val + 1) % P.length :=
        congrArg ((i.val + 1) % ·) hrot_len
      rw [hmod1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + 1 + d = (i.val + d) + 1 by omega,
          ← Nat.mod_add_mod, hback]
    rwa [h1, h2]

lemma isSimplePolygon_reverse {P : List ℂ} (hP : IsSimplePolygon P) :
    IsSimplePolygon P.reverse := by
  have hlen3 : 3 ≤ P.length := hP.1
  have hn : 0 < P.length := by omega
  have hrev_len : P.reverse.length = P.length := List.length_reverse
  have hopen_symm : ∀ a b : ℂ, openSeg a b = openSeg b a := by
    intro a b; ext z; simp only [openSeg, Set.mem_ofPred_eq]; constructor
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩
  have hseg_eq : ∀ j : Fin P.reverse.length,
      openSeg (P.reverse[j.val])
        (P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega))) =
      openSeg (P[P.length - 1 - (j.val + 1) % P.length]'(by omega))
        (P[((P.length - 1 - (j.val + 1) % P.length) + 1) % P.length]'(Nat.mod_lt _ hn)) := by
    intro j
    have hj : j.val < P.length := by omega
    have h1 : P.reverse[j.val] = P[P.length - 1 - j.val]'(by omega) := List.getElem_reverse _
    have h2 : P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) =
        P[P.length - 1 - (j.val + 1) % P.length]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; simp [hrev_len]
    have hk : ((P.length - 1 - (j.val + 1) % P.length) + 1) % P.length = P.length - 1 - j.val := by
      by_cases hlast : j.val + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlast, show P.length - 1 - (j.val + 1) + 1 = P.length - 1 - j.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      · have heq : j.val + 1 = P.length := by omega
        rw [heq, Nat.mod_self, Nat.sub_zero, show P.length - 1 + 1 = P.length by omega, Nat.mod_self]; omega
    rw [h1, h2, hopen_symm]
    congr 2; exact hk.symm
  refine ⟨by omega, List.nodup_reverse.mpr hP.2.1, ?_, ?_⟩
  · intro i j hij
    have hi' : i.val < P.length := by have := i.isLt; omega
    have hj' : j.val < P.length := by have := j.isLt; omega
    rw [hseg_eq i, hseg_eq j]
    refine hP.2.2.1 ⟨P.length - 1 - (i.val + 1) % P.length, by omega⟩
      ⟨P.length - 1 - (j.val + 1) % P.length, by omega⟩ ?_
    intro heq
    have hv : P.length - 1 - (i.val + 1) % P.length = P.length - 1 - (j.val + 1) % P.length := congrArg Fin.val heq
    have hm1 : (i.val + 1) % P.length < P.length := Nat.mod_lt _ hn
    have hm2 : (j.val + 1) % P.length < P.length := Nat.mod_lt _ hn
    have hmod_eq : (i.val + 1) % P.length = (j.val + 1) % P.length := by omega
    apply hij; ext
    by_cases h1i : i.val + 1 < P.length <;> by_cases h1j : j.val + 1 < P.length
    · rw [Nat.mod_eq_of_lt h1i, Nat.mod_eq_of_lt h1j] at hmod_eq; omega
    · have : j.val + 1 = P.length := by omega
      rw [Nat.mod_eq_of_lt h1i, this, Nat.mod_self] at hmod_eq; omega
    · have : i.val + 1 = P.length := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h1j] at hmod_eq; omega
    · omega
  · intro i j
    have hi' : i.val < P.length := by have := i.isLt; omega
    have hj' : j.val < P.length := by have := j.isLt; omega
    rw [hseg_eq i, List.getElem_reverse]
    exact hP.2.2.2 ⟨P.length - 1 - (i.val + 1) % P.length, by omega⟩
      ⟨P.length - 1 - j.val, by omega⟩

lemma polyTrace_reverse (P : List ℂ) (hP : 1 ≤ P.length) : polyTrace P.reverse = polyTrace P := by
  have hn : 0 < P.length := by omega
  have hrev_len : P.reverse.length = P.length := List.length_reverse
  have hcl_symm : ∀ a b : ℂ, closedSeg a b = closedSeg b a := by
    intro a b; ext z; simp only [closedSeg, Set.mem_ofPred_eq]; constructor
    · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩
    · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩
  ext z; simp only [polyTrace, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    have hjb : j.val < P.length := by omega
    have h1 : P.reverse[j.val] = P[P.length - 1 - j.val]'(by omega) := List.getElem_reverse _
    have h2 : P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) =
        P[P.length - 1 - (j.val + 1) % P.length]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; simp [hrev_len]
    have hk : ((P.length - 1 - (j.val + 1) % P.length) + 1) % P.length = P.length - 1 - j.val := by
      by_cases hlast : j.val + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlast, show P.length - 1 - (j.val + 1) + 1 = P.length - 1 - j.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      · have heq : j.val + 1 = P.length := by omega
        rw [heq, Nat.mod_self, Nat.sub_zero, show P.length - 1 + 1 = P.length by omega, Nat.mod_self]; omega
    rw [h1, h2, hcl_symm] at hj
    refine ⟨⟨P.length - 1 - (j.val + 1) % P.length, by omega⟩, ?_⟩
    convert hj using 2
    congr 1
  · rintro ⟨i, hi⟩
    let j : Fin P.reverse.length :=
      ⟨(P.length - 1 - i.val + P.length - 1) % P.length, by rw [hrev_len]; exact Nat.mod_lt _ hn⟩
    refine ⟨j, ?_⟩
    have hj_lt : j.val < P.length := by omega
    have hback : (j.val + 1) % P.length = P.length - 1 - i.val := by
      simp only [j]
      have hi' : i.val < P.length := i.isLt
      by_cases htop : i.val + 1 = P.length
      · have h1 : (P.length - 1 - i.val + P.length - 1) % P.length = P.length - 1 := by
          rw [show P.length - 1 - i.val + P.length - 1 = P.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show P.length - 1 + 1 = P.length by omega, Nat.mod_self]; omega
      · have h1 : (P.length - 1 - i.val + P.length - 1) % P.length = P.length - 2 - i.val := by
          rw [show P.length - 1 - i.val + P.length - 1 = (P.length - 2 - i.val) + P.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show P.length - 2 - i.val + 1 = P.length - 1 - i.val by omega,
            Nat.mod_eq_of_lt (by omega)]
    have h1 : P.reverse[j.val] = P[(i.val + 1) % P.length]'(Nat.mod_lt _ hn) := by
      rw [List.getElem_reverse]; congr 1
      have hi' : i.val < P.length := i.isLt
      by_cases htop : i.val + 1 = P.length
      · have hjv : j.val = P.length - 1 := by
          simp only [j]
          rw [show P.length - 1 - i.val + P.length - 1 = P.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hjv, htop, Nat.mod_self]; omega
      · have hjv : j.val = P.length - 2 - i.val := by
          simp only [j]
          rw [show P.length - 1 - i.val + P.length - 1 = (P.length - 2 - i.val) + P.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hjv, Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : P.reverse[(j.val + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) = P[i.val] := by
      rw [List.getElem_reverse]; congr 1
      have hmod_eq : (j.val + 1) % P.reverse.length = P.length - 1 - i.val :=
        (congrArg ((j.val + 1) % ·) hrev_len).trans hback
      rw [hmod_eq]; have := i.isLt; omega
    rw [h1, h2, hcl_symm]
    exact hi

/-- If `P[0]` is strictly lex-larger than all other vertices of `P`, then every point `z`
strictly lex-larger than `P[0]` avoids `polyTrace P` and has `windingSum P z = 0`! -/
lemma windingSum_eq_zero_of_lexLt_lexMax {P : List ℂ} (hP : 1 ≤ P.length)
    (hmax : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega)))
    {z : ℂ} (hz : lexLt (P[0]'(by omega)) z) :
    z ∉ polyTrace P ∧ windingSum P z = 0 := by
  have hle_lex : ∀ p ∈ polyTrace P, p.re < z.re ∨ (p.re = z.re ∧ p.im < z.im) := by
    rintro p ⟨i, t, ht0, ht1, rfl⟩
    have hv_le : ∀ k : Fin P.length, P[k.val].re < P[0].re ∨
        (P[k.val].re = P[0].re ∧ P[k.val].im ≤ P[0].im) := by
      intro k
      by_cases hk0 : k.val = 0
      · right; simp [hk0]
      · rcases hmax k hk0 with h | ⟨hr, hi⟩
        · exact Or.inl h
        · exact Or.inr ⟨hr, le_of_lt hi⟩
    have h1 := hv_le i
    have h2 := hv_le ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩
    have hre_eq : (((1 - t : ℝ) : ℂ) * P[i.val] + (t : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re =
        ((1 : ℝ) - t) * P[i.val].re + t * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re := by simp
    have him_eq : (((1 - t : ℝ) : ℂ) * P[i.val] + (t : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im =
        ((1 : ℝ) - t) * P[i.val].im + t * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im := by simp
    have hre_le : (((1 - t : ℝ) : ℂ) * P[i.val] + (t : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re ≤
        P[0].re := by
      rw [hre_eq]
      have ha : P[i.val].re ≤ P[0].re := h1.elim le_of_lt (fun h => le_of_eq h.1)
      have hb : (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re ≤ P[0].re :=
        h2.elim le_of_lt (fun h => le_of_eq h.1)
      nlinarith
    rcases hz with hzr | ⟨hzr, hzi⟩
    · exact Or.inl (lt_of_le_of_lt hre_le hzr)
    · by_cases hstrict : (((1 - t : ℝ) : ℂ) * P[i.val] + (t : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re < P[0].re
      · exact Or.inl (by linarith)
      · have hge_re : P[0].re ≤ ((1 : ℝ) - t) * P[i.val].re + t * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re := by
          have := not_lt.mp hstrict; rwa [hre_eq] at this
        have hle_re' : ((1 : ℝ) - t) * P[i.val].re + t * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re ≤ P[0].re := by
          rwa [hre_eq] at hre_le
        have heq_re : ((1 : ℝ) - t) * P[i.val].re + t * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re = P[0].re :=
          le_antisymm hle_re' hge_re
        have him_le : ((1 : ℝ) - t) * P[i.val].im + t * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im ≤ P[0].im := by
          set x0 := (P[0]'(by omega)).re
          set xa := P[i.val].re
          set xb := (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re
          have heq' : ((1 : ℝ) - t) * xa + t * xb = x0 := heq_re
          rcases h1 with h1r | ⟨h1r, h1i⟩
          · rcases h2 with h2r | ⟨h2r, h2i⟩
            · exfalso
              have h1r' : xa < x0 := h1r
              have h2r' : xb < x0 := h2r
              have hsum0 : (1 - t) * (x0 - xa) + t * (x0 - xb) = 0 := by linarith [heq']
              have hpos1 : 0 ≤ (1 - t) * (x0 - xa) := mul_nonneg (by linarith) (by linarith)
              have hpos2 : 0 ≤ t * (x0 - xb) := mul_nonneg ht0 (by linarith)
              by_cases ht0' : t = 0
              · subst ht0'; linarith
              · have hstrict2 : 0 < t * (x0 - xb) := mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht0')) (by linarith)
                linarith
            · have h1r' : xa < x0 := h1r
              have h2r' : xb = x0 := h2r
              have ht1' : t = 1 := by nlinarith [ht0, ht1, heq', h1r', h2r']
              rw [ht1']; simp [h2i]
          · rcases h2 with h2r | ⟨h2r, h2i⟩
            · have h1r' : xa = x0 := h1r
              have h2r' : xb < x0 := h2r
              have ht0' : t = 0 := by nlinarith [ht0, ht1, heq', h1r', h2r']
              rw [ht0']; simp [h1i]
            · set y0 := (P[0]'(by omega)).im
              set ya := P[i.val].im
              set yb := (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im
              have h1i' : ya ≤ y0 := h1i
              have h2i' : yb ≤ y0 := h2i
              nlinarith [ht0, ht1]
        have hre_z : (((1 - t : ℝ) : ℂ) * P[i.val] + (t : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re = z.re := by
          rw [hre_eq, heq_re]; exact hzr
        exact Or.inr ⟨hre_z, by rw [him_eq]; exact lt_of_le_of_lt him_le hzi⟩
  have hz_not : z ∉ polyTrace P := fun h => by
    rcases hle_lex z h with hr | ⟨_, hi⟩ <;> linarith
  refine ⟨hz_not, ?_⟩
  -- Move horizontally right from `z` to `z + M` outside the bounding disk of `P`!
  let R : ℝ := (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin P.length => ‖P[i.val]‖)) + 1
  have hR_pos : 0 < R := by
    have h0 : (0 : ℝ) ≤ ‖P[0]'(by omega)‖ := norm_nonneg (P[0]'(by omega))
    have hle : ‖P[0]'(by omega)‖ ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin P.length => ‖P[i.val]‖) :=
      Finset.le_sup' (f := fun i : Fin P.length => ‖P[i.val]‖) (Finset.mem_univ (⟨0, by omega⟩ : Fin P.length))
    simp only [R]; linarith
  have hPin : ∀ p ∈ P, ‖p - 0‖ < R := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [sub_zero]
    have hle : ‖P[k]‖ ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin P.length => ‖P[i.val]‖) := Finset.le_sup' (f := fun i : Fin P.length => ‖P[i.val]‖) (Finset.mem_univ (⟨k, hk⟩ : Fin P.length))
    simp only [R]; linarith
  let M : ℝ := R + ‖z‖ + 1
  have hM_pos : 0 < M := by positivity
  let γ : ℝ → ℂ := fun t => z + ((t * M : ℝ) : ℂ)
  have hconst := windingSum_const_on_path P hP (γ := γ) (by unfold γ; fun_prop) fun t ht i hi => by
    have hlex_t : lexLt (P[0]'(by omega)) (γ t) := by
      have hre : (γ t).re = z.re + t * M := by simp [γ]
      have him : (γ t).im = z.im := by simp [γ]
      have htm : 0 ≤ t * M := mul_nonneg ht.1 (le_of_lt hM_pos)
      rcases hz with hzr | ⟨hzr, hzi⟩
      · exact Or.inl (by linarith)
      · by_cases ht0 : t = 0
        · exact Or.inr ⟨by rw [hre, ht0]; simp [hzr], by rw [him]; exact hzi⟩
        · exact Or.inl (by rw [hre]; nlinarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)])
    have hnot : γ t ∉ polyTrace P := fun hmem => by
      -- Repeat `hle_lex` check using `hlex_t`:
      rcases hmem with ⟨j, s, hs0, hs1, hjs⟩
      have hv_re : ∀ k : Fin P.length, P[k.val].re ≤ P[0].re := fun k => by
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · exact (hmax k hk0).elim le_of_lt (fun h => le_of_eq h.1)
      have hpre : (γ t).re ≤ P[0].re := by
        rw [hjs]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        nlinarith [hv_re j, hv_re ⟨(j.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩]
      rcases hlex_t with htr | ⟨htr, hti⟩
      · linarith
      · have ht0 : t = 0 := by
          have hγre : (γ t).re = z.re + t * M := by simp [γ]
          have hzr : P[0].re ≤ z.re := hz.elim le_of_lt (fun h => le_of_eq h.1)
          nlinarith [ht.1, hM_pos]
        have : γ t = z := by simp [γ, ht0]
        exact hz_not (this ▸ ⟨j, s, hs0, hs1, hjs⟩)
    exact hnot ⟨i, hi⟩
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ1_out : R ≤ ‖γ 1 - 0‖ := by
    rw [sub_zero]
    have hre : R ≤ (γ 1).re := by
      have : (γ 1).re = z.re + M := by simp [γ]
      have hzr : -‖z‖ ≤ z.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
      simp only [M] at this; linarith
    exact le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  rw [← hγ0, hconst]
  exact windingSum_eq_zero_of_outside_disk P hP hPin hγ1_out

/-- For any vector `u ≠ 0` in the open-or-bottom left half-plane `lexLt u 0`,
`posAngle u ∈ (π/2, 3π/2]`, and `0 < cross2 u w ↔ posAngle u < posAngle w`! -/
lemma posAngle_mem_of_lexLt_zero {u : ℂ} (hu : lexLt u 0) :
    Real.pi / 2 < posAngle u ∧ posAngle u ≤ 3 * Real.pi / 2 := by
  have hu_ne : u ≠ 0 := fun h => by subst h; exact lexLt_irrefl 0 hu
  unfold posAngle
  rcases hu with hre | ⟨hre, him⟩
  · by_cases harg : 0 ≤ Complex.arg u
    · rw [if_pos harg]
      refine ⟨?_, le_trans (Complex.arg_le_pi u) (by linarith [Real.pi_pos])⟩
      by_contra hle; push Not at hle
      have hcos : 0 ≤ Real.cos (Complex.arg u) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
      have hmul := mul_nonneg hcos (norm_nonneg u)
      rw [Complex.cos_arg hu_ne, div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hu_ne))] at hmul
      simp only [Complex.zero_re] at hre; linarith
    · rw [if_neg harg]
      have harg_lt : Complex.arg u < 0 := not_le.mp harg
      refine ⟨by linarith [Complex.neg_pi_lt_arg u], ?_⟩
      by_contra hgt; push Not at hgt
      have hcos : 0 ≤ Real.cos (Complex.arg u) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hmul := mul_nonneg hcos (norm_nonneg u)
      rw [Complex.cos_arg hu_ne, div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hu_ne))] at hmul
      simp only [Complex.zero_re] at hre; linarith
  · have harg_eq : Complex.arg u = -(Real.pi / 2) := by
      have hu_eq : u = ((‖u‖ : ℝ) : ℂ) * (-Complex.I) := by
        apply Complex.ext
        · simp [hre]
        · have hnorm : ‖u‖ = -u.im := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, hre]; simp [Real.sqrt_sq_eq_abs, abs_of_neg him]
          simp [hnorm]
      rw [hu_eq, Complex.arg_real_mul _ (norm_pos_iff.mpr hu_ne), Complex.arg_neg_I]
    rw [if_neg (by rw [harg_eq]; linarith [Real.pi_pos]), harg_eq]
    constructor <;> linarith [Real.pi_pos]

lemma cross2_pos_iff_posAngle_lt {u w : ℂ} (hu : lexLt u 0) (hw : lexLt w 0) :
    0 < cross2 u w ↔ posAngle u < posAngle w := by
  have hu_ne : u ≠ 0 := fun h => by subst h; exact lexLt_irrefl 0 hu
  have hw_ne : w ≠ 0 := fun h => by subst h; exact lexLt_irrefl 0 hw
  have hαu := posAngle_mem_of_lexLt_zero hu
  have hαw := posAngle_mem_of_lexLt_zero hw
  have hcos_sin : ∀ z : ℂ, z.re = ‖z‖ * Real.cos (posAngle z) ∧ z.im = ‖z‖ * Real.sin (posAngle z) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    have hcos : Real.cos (posAngle z) = Real.cos (Complex.arg z) := by
      unfold posAngle; split_ifs
      · rfl
      · exact Real.cos_add_two_pi _
    have hsin : Real.sin (posAngle z) = Real.sin (Complex.arg z) := by
      unfold posAngle; split_ifs
      · rfl
      · exact Real.sin_add_two_pi _
    rw [hcos, hsin, Complex.cos_arg hz, Complex.sin_arg,
        mul_div_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hz)),
        mul_div_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hz))]
    exact ⟨rfl, rfl⟩
  have hcr_eq : cross2 u w = ‖u‖ * ‖w‖ * Real.sin (posAngle w - posAngle u) := by
    unfold cross2
    rw [(hcos_sin u).1, (hcos_sin u).2, (hcos_sin w).1, (hcos_sin w).2, Real.sin_sub]
    ring
  rw [hcr_eq]
  have hnn : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hw_ne)
  rw [mul_pos_iff_of_pos_left hnn]
  constructor
  · intro hsin
    by_contra hle; push Not at hle
    have hnonpos : Real.sin (posAngle w - posAngle u) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  · intro hlt
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Splitting `windingSum P` at vertex `0` into `P.tail` plus the ear triangle `[P[0], P[1], P[last]]`. -/
lemma windingSum_eq_tail_add_ear {P : List ℂ} (hP : 4 ≤ P.length) {z : ℂ}
    (hzP : z ∉ polyTrace P)
    (hz_diag : z ∉ closedSeg (P[P.length - 1]'(by omega)) (P[1]'(by omega))) :
    windingSum P z = windingSum P.tail z +
      windingSum [P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)] z := by
  let k := P.length
  have hk_eq : k = P.length := rfl
  have hk4 : 4 ≤ k := hP
  have htail_len : P.tail.length = k - 1 := by simp [k]
  let f : Fin k → ℝ := fun i =>
    Complex.arg ((P[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z))
  have hP_sum : windingSum P z = f ⟨0, by omega⟩ + f ⟨k - 1, by omega⟩ +
      ∑ j : Fin (k - 2), f ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    change ∑ i : Fin k, f i = _
    have hmem0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hmemL : (⟨k - 1, by omega⟩ : Fin k) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemL, ← add_assoc]
    congr 1
    symm
    refine Finset.sum_nbij (fun j : Fin (k - 2) => (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro j _
      have hj := j.isLt
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro a _ b _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro i hi
      have hiLt := i.isLt
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hi
      have hi0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      have hiL : i.val ≠ k - 1 := fun h => hi.1 (Fin.ext h)
      exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩
    · intro j _; rfl
  have htail_sum : windingSum P.tail z =
      Complex.arg ((P[1]'(by omega) - z) / (P[k - 1]'(by omega) - z)) +
      ∑ j : Fin (k - 2), f ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    unfold windingSum
    have hmemL : (⟨P.tail.length - 1, by omega⟩ : Fin P.tail.length) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmemL]
    congr 1
    · have hget1 : P.tail[P.tail.length - 1]'(by omega) = P[k - 1]'(by omega) := by
        rw [List.getElem_tail]; congr 1; omega
      have hget2 : P.tail[(P.tail.length - 1 + 1) % P.tail.length]'(Nat.mod_lt _ (by omega)) =
          P[1]'(by omega) := by
        have hmod : (P.tail.length - 1 + 1) % P.tail.length = 0 := by
          rw [show P.tail.length - 1 + 1 = P.tail.length by omega, Nat.mod_self]
        simp only [hmod, List.getElem_tail]
      rw [hget1, hget2]
    · symm
      refine Finset.sum_nbij (fun j : Fin (k - 2) => (⟨j.val, by have := j.isLt; omega⟩ : Fin P.tail.length)) ?_ ?_ ?_ ?_
      · intro j _
        have hj := j.isLt
        exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        have hiLt := i.isLt
        rw [Finset.mem_coe, Finset.mem_erase] at hi
        have hiL : i.val ≠ P.tail.length - 1 := fun h => hi.1 (Fin.ext h)
        exact ⟨⟨i.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro j _
        have hj := j.isLt
        simp only [f]
        have hget1 : P.tail[j.val]'(by omega) = P[j.val + 1]'(by omega) := List.getElem_tail _
        have hget2 : P.tail[(j.val + 1) % P.tail.length]'(Nat.mod_lt _ (by omega)) =
            P[(j.val + 1 + 1) % k]'(Nat.mod_lt _ (by omega)) := by
          have hm1 : (j.val + 1) % P.tail.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (j.val + 1 + 1) % k = j.val + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hm1, hm2, List.getElem_tail]
        rw [hget1, hget2]
  have htri : windingSum [P[0]'(by omega), P[1]'(by omega), P[k - 1]'(by omega)] z =
      f ⟨0, by omega⟩ + Complex.arg ((P[k - 1]'(by omega) - z) / (P[1]'(by omega) - z)) +
      f ⟨k - 1, by omega⟩ := by
    rw [windingSum_three]
    simp only [f, show (0 + 1) % k = 1 by rw [Nat.mod_eq_of_lt (by omega)],
      show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
  have hcancel : Complex.arg ((P[1]'(by omega) - z) / (P[k - 1]'(by omega) - z)) +
      Complex.arg ((P[k - 1]'(by omega) - z) / (P[1]'(by omega) - z)) = 0 := by
    have hslit := div_sub_mem_slitPlane_of_not_mem_closedSeg hz_diag
    have hinv : (P[k - 1]'(by omega) - z) / (P[1]'(by omega) - z) =
        ((P[1]'(by omega) - z) / (P[k - 1]'(by omega) - z))⁻¹ := by rw [inv_div]
    rw [hinv, arg_inv_slit hslit]; ring
  linarith

/-- Splitting `windingSum P` along a chord `(P[0], P[m])` (`2 ≤ m ≤ P.length - 2`) into
`P.take (m + 1)` and `P[0] :: P.drop m`. -/
lemma windingSum_eq_split_chord {P : List ℂ} {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 2 ≤ P.length)
    {z : ℂ} (hz_chord : z ∉ closedSeg (P[0]'(by omega)) (P[m]'(by omega))) :
    windingSum P z = windingSum (P.take (m + 1)) z + windingSum (P[0]'(by omega) :: P.drop m) z := by
  let k := P.length
  have hk_eq : k = P.length := rfl
  let P₁ := P.take (m + 1)
  let P₂ := P[0]'(by omega) :: P.drop m
  have hlen1 : (P.take (m + 1)).length = m + 1 := by simp; omega
  have hlen2 : (P[0]'(by omega) :: P.drop m).length = P.length - m + 1 := by simp
  let f : Fin k → ℝ := fun i =>
    Complex.arg ((P[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z))
  -- Split `∑_{i : Fin k} f i` into `i < m` and `m ≤ i`!
  have hP_split : windingSum P z =
      (∑ i : Fin m, f ⟨i.val, by have := i.isLt; omega⟩) +
      (∑ j : Fin (k - m), f ⟨m + j.val, by have := j.isLt; omega⟩) := by
    change ∑ i : Fin k, f i = _
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i : Fin k => i.val < m) f
    rw [← hpart]
    congr 1
    · symm
      refine Finset.sum_nbij (fun i : Fin m => (⟨i.val, by have := i.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        exact ⟨⟨i.val, hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _; rfl
    · symm
      refine Finset.sum_nbij (fun j : Fin (k - m) => (⟨m + j.val, by have := j.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro a _ b _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro i hi
        have hiLt := i.isLt
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        have hge : m ≤ i.val := not_lt.mp hi.2
        exact ⟨⟨i.val - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩
      · intro j _; rfl
  -- Split `windingSum P₁ z` into `i < m` plus closing edge `P[m] → P[0]`!
  have h1_split : windingSum P₁ z =
      (∑ i : Fin m, f ⟨i.val, by have := i.isLt; omega⟩) +
      Complex.arg ((P[0]'(by omega) - z) / (P[m]'(by omega) - z)) := by
    unfold windingSum
    have hlen1' : P₁.length = m + 1 := hlen1
    have hmemL : (⟨m, by omega⟩ : Fin P₁.length) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmemL, add_comm]
    congr 1
    · symm
      refine Finset.sum_nbij (fun i : Fin m => (⟨i.val, by have := i.isLt; omega⟩ : Fin P₁.length)) ?_ ?_ ?_ ?_
      · intro i _
        have hi := i.isLt
        exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        have hiLt := i.isLt
        rw [Finset.mem_coe, Finset.mem_erase] at hi
        have hne : i.val ≠ m := fun h => hi.1 (Fin.ext h)
        exact ⟨⟨i.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _
        have hi := i.isLt
        simp only [f, P₁]
        have hget1 : (P.take (m + 1))[i.val]'(by omega) = P[i.val]'(by omega) := List.getElem_take
        have hget2 : (P.take (m + 1))[(i.val + 1) % (P.take (m + 1)).length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)) := by
          have hm1 : (i.val + 1) % (P.take (m + 1)).length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hm1, hm2, List.getElem_take]
        rw [hget1, hget2]
    · simp only [P₁]
      have hget1 : (P.take (m + 1))[m]'(by omega) = P[m]'(by omega) := List.getElem_take
      have hget2 : (P.take (m + 1))[(m + 1) % (P.take (m + 1)).length]'(Nat.mod_lt _ (by omega)) =
          P[0]'(by omega) := by
        have hmod : (m + 1) % (P.take (m + 1)).length = 0 := by
          rw [show (P.take (m + 1)).length = m + 1 from hlen1, Nat.mod_self]
        simp only [hmod, List.getElem_take]
      rw [hget1, hget2]
  -- Split `windingSum P₂ z` into opening edge `P[0] → P[m]` plus `j : Fin (k - m)`!
  have h2_split : windingSum P₂ z =
      Complex.arg ((P[m]'(by omega) - z) / (P[0]'(by omega) - z)) +
      (∑ j : Fin (k - m), f ⟨m + j.val, by have := j.isLt; omega⟩) := by
    unfold windingSum
    have hlen2' : P₂.length = P.length - m + 1 := hlen2
    have hmem0 : (⟨0, by omega⟩ : Fin P₂.length) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem0]
    congr 1
    · simp only [P₂]
      have hget1 : (P[0]'(by omega) :: P.drop m)[0]'(by omega) = P[0]'(by omega) := rfl
      have hget2 : (P[0]'(by omega) :: P.drop m)[(0 + 1) % (P[0]'(by omega) :: P.drop m).length]'(Nat.mod_lt _ (by omega)) =
          P[m]'(by omega) := by
        have hm1 : (0 + 1) % (P[0]'(by omega) :: P.drop m).length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm1, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
      rw [hget1, hget2]
    · symm
      refine Finset.sum_nbij (fun j : Fin (k - m) => (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin P₂.length)) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro a _ b _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro i hi
        have hiLt := i.isLt
        rw [Finset.mem_coe, Finset.mem_erase] at hi
        have hne : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hj := j.isLt
        simp only [f, P₂]
        have hget1 : (P[0]'(by omega) :: P.drop m)[j.val + 1]'(by omega) = P[m + j.val]'(by omega) := by
          simp [List.getElem_drop]
        have hget2 : (P[0]'(by omega) :: P.drop m)[(j.val + 1 + 1) % (P[0]'(by omega) :: P.drop m).length]'(Nat.mod_lt _ (by omega)) =
            P[(m + j.val + 1) % k]'(Nat.mod_lt _ (by omega)) := by
          by_cases hlast : j.val + 1 < k - m
          · have hm1 : (j.val + 1 + 1) % (P[0]'(by omega) :: P.drop m).length = j.val + 2 :=
              Nat.mod_eq_of_lt (by omega)
            have hm2 : (m + j.val + 1) % k = m + j.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hm1, hm2, List.getElem_cons_succ, List.getElem_drop]
            congr 1
          · have hmod1 : (j.val + 1 + 1) % (P[0]'(by omega) :: P.drop m).length = 0 := by
              rw [show (P[0]'(by omega) :: P.drop m).length = k - m + 1 from hlen2,
                  show j.val + 1 + 1 = k - m + 1 by omega, Nat.mod_self]
            have hmod2 : (m + j.val + 1) % k = 0 := by
              rw [show m + j.val + 1 = k by omega, Nat.mod_self]
            simp only [hmod1, hmod2, List.getElem_cons_zero]
        rw [hget1, hget2]
  have hcancel : Complex.arg ((P[0]'(by omega) - z) / (P[m]'(by omega) - z)) +
      Complex.arg ((P[m]'(by omega) - z) / (P[0]'(by omega) - z)) = 0 := by
    have hslit := div_sub_mem_slitPlane_of_not_mem_closedSeg hz_chord
    have hinv : (P[0]'(by omega) - z) / (P[m]'(by omega) - z) =
        ((P[m]'(by omega) - z) / (P[0]'(by omega) - z))⁻¹ := by rw [inv_div]
    rw [hinv, arg_inv_slit hslit]; ring
  linarith

/-- **No-crossing lemma for a slice of the corner triangle `Δ = closedTriangle ![P[0], P[1], P[k-1]]`**:
If no vertex `P[j]` (`2 ≤ j ≤ k - 2`) lies in `{p ∈ Δ | s₀ < bary_0(p)}`, then no open edge of `P`
(other than `0 → 1` and `k-1 → 0`) intersects `{p ∈ Δ | s₀ < bary_0(p)}` (and if `s₀ = 0` and no
vertex `P[j]` (`2 ≤ j ≤ k - 2`) lies in `Δ`, then no open edge of `P` intersects `openSeg P[k-1] P[1]`). -/
private lemma no_edge_enters_slice {P : List ℂ} (hP : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (harea : (0 : ℝ) < triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hno : ∀ j : Fin P.length, 2 ≤ j.val → j.val + 1 < P.length →
      P[j.val] ∈ closedTriangle ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)] →
      cross2 (P[P.length - 1]'(by omega) - P[1]'(by omega)) (P[j.val] - P[1]'(by omega)) ≤
        s₀ * (2 * triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])) :
    let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
    ∀ i : Fin P.length, i.val ≠ 0 → i.val ≠ P.length - 1 →
      ∀ p ∈ openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))),
        p ∈ closedTriangle v →
        cross2 (v 2 - v 1) (p - v 1) ≤ s₀ * (2 * triSignedArea v) := by
  intro v i hi0 hiL p hp_seg hp_tri
  by_contra hgt; push Not at hgt
  let D : ℝ := 2 * triSignedArea v
  have hD : 0 < D := by simp only [D]; linarith
  -- Let `L(q) = cross2 (v 2 - v 1) (q - v 1)` (affine! `L(v 0) = D`, `L(v 1) = L(v 2) = 0`).
  let L : ℂ → ℝ := fun q => cross2 (v 2 - v 1) (q - v 1)
  have hL_v0 : L (v 0) = D := by
    simp only [L, D, cross2, triSignedArea, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.sub_re, Complex.sub_im]; ring
  have hL_aff : ∀ (t : ℝ) (x y : ℂ), L (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) = (1 - t) * L x + t * L y := by
    intro t x y; simp only [L, cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  -- Since `p ∈ openSeg u w`, at least one of the two endpoints `u = P[i]`, `w = P[i+1]` has `L ≥ L(p) > s₀ * D`!
  rcases hp_seg with ⟨t₀, ht₀0, ht₀1, rfl⟩
  let u := P[i.val]
  let w := P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))
  have hLp_eq : L (((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * w) = (1 - t₀) * L u + t₀ * L w := hL_aff t₀ u w
  have hend : ∃ (e_idx : Fin P.length), (e_idx = i ∨ e_idx = ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩) ∧
      L (((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * w) ≤ L P[e_idx.val] := by
    by_cases hlu : L (((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * w) ≤ L u
    · exact ⟨i, Or.inl rfl, hlu⟩
    · refine ⟨⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩, Or.inr rfl, ?_⟩
      nlinarith
  rcases hend with ⟨e_idx, he_or, hLe⟩
  -- That endpoint `q_end = P[e_idx]` CANNOT lie in `closedTriangle v`!
  have hq_not_tri : P[e_idx.val] ∉ closedTriangle v := by
    intro hmem
    have he_ne0 : e_idx.val ≠ 0 := by
      rcases he_or with rfl | rfl
      · exact hi0
      · dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    by_cases he1 : e_idx.val = 1
    · have : L P[e_idx.val] = 0 := by
        have hp1 : P[e_idx.val] = v 1 := by simp only [v, Matrix.cons_val_one]; congr 1
        rw [hp1]; simp only [L, sub_self, cross2, Complex.zero_re, Complex.zero_im]; ring
      nlinarith
    · by_cases heL : e_idx.val = P.length - 1
      · have : L P[e_idx.val] = 0 := by
          have hpL : P[e_idx.val] = v 2 := by simp only [v, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; congr 1
          rw [hpL]; simp only [L, cross2]; ring
        nlinarith
      · have hle := hno e_idx (by omega) (by have := e_idx.isLt; omega) hmem
        have hle' : L P[e_idx.val] ≤ s₀ * D := hle
        have hgt' : s₀ * D < L (((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * w) := hgt
        linarith
  -- Move along the segment from `p₀ ∈ closedTriangle v` to `q_end ∉ closedTriangle v`!
  let p₀ : ℂ := ((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * w
  let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * p₀ + (s : ℂ) * P[e_idx.val]
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | seg s ∈ closedTriangle v}
  have hS_closed : IsClosed S := isClosed_Icc.inter ((isClosed_closedTriangle v).preimage (by unfold seg; fun_prop))
  have hS_bdd : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  have hS_ne : S.Nonempty := ⟨0, ⟨le_refl 0, zero_le_one⟩, by show seg 0 ∈ closedTriangle v; simpa [seg, p₀] using hp_tri⟩
  let s_star : ℝ := sSup S
  have hs_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs_lt1 : s_star < 1 := lt_of_le_of_ne hs_mem.1.2 fun h1 => hq_not_tri (by
    have hseg1 : seg 1 = P[e_idx.val] := by simp [seg]
    rw [← hseg1, ← h1]; exact hs_mem.2)
  -- `seg s_star` lies on the BOUNDARY of `closedTriangle v` (not in `openTriangle v`, else we could push `s_star` further!)
  have hs_not_open : seg s_star ∉ openTriangle v := by
    intro hopen
    have hcont : ContinuousAt seg s_star := (by unfold seg; fun_prop : Continuous seg).continuousAt
    obtain ⟨δ, hδ_pos, hδ_open⟩ := Metric.isOpen_iff.mp (isOpen_openTriangle harea) (seg s_star) hopen
    obtain ⟨η, hη_pos, hη_map⟩ := Metric.continuousAt_iff.mp hcont δ hδ_pos
    let s' := min 1 (s_star + η / 2)
    have hs'_gt : s_star < s' := lt_min hs_lt1 (by linarith)
    have hs'_in_S : s' ∈ S := by
      refine ⟨⟨by linarith [hs_mem.1.1], min_le_left _ _⟩, ?_⟩
      have hdist : dist s' s_star < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : s' ≤ s_star + η / 2 := min_le_right _ _
        linarith
      rcases hδ_open (hη_map hdist) with ⟨a, b, c, ha, hb, hc, habc, hz⟩
      exact ⟨a, b, c, le_of_lt ha, le_of_lt hb, le_of_lt hc, habc, hz⟩
    linarith [le_csSup hS_bdd hs'_in_S]
  -- Also `seg s_star ∈ openSeg u w` (since `0 ≤ s_star < 1` and `p₀ ∈ openSeg u w` and `P[e_idx]` is an endpoint)!
  have hs_in_openSeg : seg s_star ∈ openSeg u w := by
    rcases he_or with rfl | rfl
    · refine ⟨(1 - s_star) * t₀, mul_pos (by linarith) ht₀0, by nlinarith [hs_mem.1.1], ?_⟩
      simp only [seg, p₀, u]; push_cast; ring
    · refine ⟨(1 - s_star) * t₀ + s_star, by nlinarith [hs_mem.1.1], by nlinarith [hs_mem.1.1], ?_⟩
      simp only [seg, p₀, w]; push_cast; ring
  -- And `L (seg s_star) ≥ L p₀ > s₀ * D ≥ 0`, so `seg s_star` CANNOT lie on `[v 1, v 2]`!
  have hL_sstar : 0 < L (seg s_star) := by
    rw [show seg s_star = ((1 - s_star : ℝ) : ℂ) * p₀ + (s_star : ℂ) * P[e_idx.val] from rfl, hL_aff]
    nlinarith [hs_mem.1.1, hs_mem.1.2]
  -- By `mem_closedTriangle_iff_open_or_edge_or_vert`, `seg s_star` lies on `[v 0, v 1]` or `[v 0, v 2]` or is `v 0`!
  rcases mem_closedTriangle_iff_open_or_edge_or_vert v hs_mem.2 with ho | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact hs_not_open ho
  · fin_cases j
    · -- `j = 0`: `openSeg (v 1) (v 2)` -> `L = 0`, contradicting `hL_sstar > 0`!
      rcases hj with ⟨r, _, _, hr⟩
      have hL0 : L (seg s_star) = 0 := by
        change seg s_star = ((1 - r : ℝ) : ℂ) * v 1 + (r : ℂ) * v 2 at hr
        rw [hr, hL_aff]; simp only [L, cross2, sub_self, Complex.zero_re, Complex.zero_im]; ring
      linarith
    · -- `j = 1`: `openSeg (v 2) (v 0)` = edge `k - 1` of `P`, disjoint from edge `i`!
      change seg s_star ∈ openSeg (v 2) (v 0) at hj
      have heq_e : openSeg (v 2) (v 0) =
          openSeg P[P.length - 1] (P[(P.length - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) := by
        have hmod : (P.length - 1 + 1) % P.length = 0 := by
          rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
        simp only [v, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, hmod]
      rw [heq_e] at hj
      exact Set.disjoint_left.mp (hP.2.2.1 i ⟨P.length - 1, by omega⟩ (fun h => hiL (congrArg Fin.val h)))
        hs_in_openSeg hj
    · -- `j = 2`: `openSeg (v 0) (v 1)` = edge `0` of `P`, disjoint from edge `i`!
      change seg s_star ∈ openSeg (v 0) (v 1) at hj
      have heq_e : openSeg (v 0) (v 1) =
          openSeg P[0] (P[(0 + 1) % P.length]'(Nat.mod_lt _ (by omega))) := by
        have hmod : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, hmod]
      rw [heq_e] at hj
      exact Set.disjoint_left.mp (hP.2.2.1 i ⟨0, by omega⟩ (fun h => hi0 (congrArg Fin.val h)))
        hs_in_openSeg hj
  · fin_cases j
    · change seg s_star = v 0 at hj
      rw [hj] at hs_in_openSeg; exact hP.2.2.2 i ⟨0, by omega⟩ hs_in_openSeg
    · change seg s_star = v 1 at hj
      rw [hj] at hs_in_openSeg; exact hP.2.2.2 i ⟨1, by omega⟩ hs_in_openSeg
    · change seg s_star = v 2 at hj
      rw [hj] at hs_in_openSeg; exact hP.2.2.2 i ⟨P.length - 1, by omega⟩ hs_in_openSeg

/-- Helper: when `s₀ = 0` and NO vertex `P[j]` (`2 ≤ j ≤ k-2`) lies in `closedTriangle ![v 0, v 1, v 2]`,
no edge of `P` intersects `openSeg (P[k-1]) (P[1])`! -/
private lemma openSeg_diag_disjoint_of_no_vert {P : List ℂ} (hP : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (harea : (0 : ℝ) < triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])
    (hno : ∀ j : Fin P.length, 2 ≤ j.val → j.val + 1 < P.length →
      P[j.val] ∉ closedTriangle ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]) :
    ∀ i : Fin P.length, i.val ≠ 0 → i.val ≠ P.length - 1 →
      Disjoint (openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))))
               (openSeg (P[P.length - 1]'(by omega)) (P[1]'(by omega))) := by
  let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
  let L : ℂ → ℝ := fun q => cross2 (v 2 - v 1) (q - v 1)
  have hL_aff : ∀ (t : ℝ) (x y : ℂ), L (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) = (1 - t) * L x + t * L y := by
    intro t x y; simp only [L, cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  intro i hi0 hiL
  rw [Set.disjoint_left]
  intro p hp_edge hp_diag
  rcases hp_edge with ⟨t₀, ht₀0, ht₀1, hp_eq⟩
  rcases hp_diag with ⟨s₀, hs₀0, hs₀1, hp_diag_eq⟩
  let u := P[i.val]
  let w := P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))
  have hLp0 : L p = 0 := by
    have hdiag' : p = ((1 - s₀ : ℝ) : ℂ) * v 2 + (s₀ : ℂ) * v 1 := hp_diag_eq
    rw [hdiag', hL_aff]
    simp only [L, cross2, sub_self, Complex.zero_re, Complex.zero_im]; ring
  have hno_slice := no_edge_enters_slice hP hP4 harea (s₀ := 0) (le_refl 0)
    (fun j hj2 hjL hmem => False.elim (hno j hj2 hjL hmem)) i hi0 hiL
  -- Either `L u > 0`, or `L w > 0`, or `L u = L w = 0`!
  by_cases hpos_end : 0 < L u ∨ 0 < L w
  · -- Pick `e_pt ∈ {u, w}` with `0 < L e_pt`, and push slightly from `p` toward `e_pt` into `openTriangle v`!
    have hex : ∃ (e_pt : ℂ), (e_pt = u ∨ e_pt = w) ∧ 0 < L e_pt := by
      rcases hpos_end with h | h
      · exact ⟨u, Or.inl rfl, h⟩
      · exact ⟨w, Or.inr rfl, h⟩
    rcases hex with ⟨e_pt, he_or, hLe⟩
    -- Express `e_pt` in barycentric coords `(a_e, b_e, c_e)` of `v`: `a_e = L(e_pt) / (2 * triSignedArea v) > 0`!
    obtain ⟨hrec, _⟩ := barycentric_unique harea e_pt
    let D := 2 * triSignedArea v
    let b_e := cross2 (e_pt - v 0) (v 2 - v 0) / D
    let c_e := cross2 (v 1 - v 0) (e_pt - v 0) / D
    let a_e := 1 - b_e - c_e
    have ha_e : a_e = L e_pt / D := by
      have hD_eq : D = cross2 (v 1 - v 0) (v 2 - v 0) := by simp only [D, triSignedArea, cross2]; ring
      have hD_ne : D ≠ 0 := by simp only [D]; linarith
      simp only [a_e, b_e, c_e, L]; field_simp [hD_ne]
      rw [hD_eq]; simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
    have ha_pos : 0 < a_e := by rw [ha_e]; exact div_pos hLe (by simp only [D]; linarith)
    -- For tiny `r ∈ (0, 1)`, `p' = (1 - r) p + r e_pt` has barycentric coords
    -- `(r * a_e, (1 - r) * s₀ + r * b_e, (1 - r) * (1 - s₀) + r * c_e)` — ALL POSITIVE!
    let r : ℝ := min (1 / 2) (min (s₀ / (2 * (|b_e| + 1))) ((1 - s₀) / (2 * (|c_e| + 1))))
    have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (div_pos hs₀0 (by positivity))
      (div_pos (by linarith) (by positivity)))
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p' := ((1 - r : ℝ) : ℂ) * p + (r : ℂ) * e_pt
    have hp'_tri : p' ∈ closedTriangle v := by
      have hb'_pos : 0 < (1 - r) * s₀ + r * b_e := by
        have hr1 : r ≤ s₀ / (2 * (|b_e| + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
        have hbd : r * |b_e| < s₀ / 2 := by
          have h1 : 0 < |b_e| + 1 := by positivity
          calc r * |b_e| ≤ (s₀ / (2 * (|b_e| + 1))) * |b_e| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
            _ < (s₀ / (2 * (|b_e| + 1))) * (|b_e| + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hs₀0 (by positivity))
            _ = s₀ / 2 := by field_simp [ne_of_gt h1]
        have hr_half : 1 / 2 ≤ 1 - r := by linarith [min_le_left (1 / 2) (min (s₀ / (2 * (|b_e| + 1))) ((1 - s₀) / (2 * (|c_e| + 1))))]
        nlinarith [neg_abs_le b_e]
      have hc'_pos : 0 < (1 - r) * (1 - s₀) + r * c_e := by
        have hr2 : r ≤ (1 - s₀) / (2 * (|c_e| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hbd : r * |c_e| < (1 - s₀) / 2 := by
          have h1 : 0 < |c_e| + 1 := by positivity
          calc r * |c_e| ≤ ((1 - s₀) / (2 * (|c_e| + 1))) * |c_e| := mul_le_mul_of_nonneg_right hr2 (abs_nonneg _)
            _ < ((1 - s₀) / (2 * (|c_e| + 1))) * (|c_e| + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) (by positivity))
            _ = (1 - s₀) / 2 := by field_simp [ne_of_gt h1]
        have hr_half : 1 / 2 ≤ 1 - r := by linarith [min_le_left (1 / 2) (min (s₀ / (2 * (|b_e| + 1))) ((1 - s₀) / (2 * (|c_e| + 1))))]
        nlinarith [neg_abs_le c_e]
      refine ⟨r * a_e, (1 - r) * s₀ + r * b_e, (1 - r) * (1 - s₀) + r * c_e,
        le_of_lt (mul_pos hr_pos ha_pos), le_of_lt hb'_pos, le_of_lt hc'_pos,
        by simp only [a_e]; ring, ?_⟩
      have hdiag' : p = ((1 - s₀ : ℝ) : ℂ) * v 2 + (s₀ : ℂ) * v 1 := by
        simpa [v, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hp_diag_eq
      have hrec' : e_pt = (a_e : ℂ) * v 0 + (b_e : ℂ) * v 1 + (c_e : ℂ) * v 2 := hrec
      change ((1 - r : ℝ) : ℂ) * p + (r : ℂ) * e_pt =
        ((r * a_e : ℝ) : ℂ) * v 0 + (((1 - r) * s₀ + r * b_e : ℝ) : ℂ) * v 1 +
        (((1 - r) * (1 - s₀) + r * c_e : ℝ) : ℂ) * v 2
      rw [hdiag', hrec']; push_cast; ring
    have hp'_seg : p' ∈ openSeg u w := by
      rcases he_or with rfl | rfl
      · refine ⟨(1 - r) * t₀, mul_pos (by linarith) ht₀0, by nlinarith, ?_⟩
        simp only [p', hp_eq]; push_cast; ring
      · refine ⟨(1 - r) * t₀ + r, by nlinarith, by nlinarith, ?_⟩
        simp only [p', hp_eq]; push_cast; ring
    have hLp' : 0 < L p' := by
      simp only [p']; rw [hL_aff, hLp0]; nlinarith
    have hle0 := hno_slice p' hp'_seg hp'_tri
    simp only [zero_mul] at hle0
    linarith
  · -- Both `L u ≤ 0` and `L w ≤ 0` with `(1 - t₀) L u + t₀ L w = L p = 0`, so `L u = L w = 0`!
    push Not at hpos_end
    have hLu0 : L u = 0 := by nlinarith [hL_aff t₀ u w, hp_eq ▸ hLp0]
    have hLw0 : L w = 0 := by nlinarith [hL_aff t₀ u w, hp_eq ▸ hLp0]
    -- Both `u, w` lie on the line through `v 2 = P[k-1]` and `v 1 = P[1]`, so write them as affine combos!
    have hne_12 : v 1 - v 2 ≠ 0 := by
      intro h; have h0 : triSignedArea v = 0 := by
        unfold triSignedArea; rw [sub_eq_zero.mp h]; ring
      linarith
    have hcol : ∀ q : ℂ, L q = 0 → ∃ lam : ℝ, q = ((1 - lam : ℝ) : ℂ) * v 2 + (lam : ℂ) * v 1 := by
      intro q hLq
      have hcr : cross2 (v 1 - v 2) (q - v 2) = 0 := by
        simp only [L, cross2, Complex.sub_re, Complex.sub_im] at hLq ⊢; linarith
      let d := v 1 - v 2
      let lam : ℝ := ((q - v 2).re * d.re + (q - v 2).im * d.im) / (d.re ^ 2 + d.im ^ 2)
      have hden : 0 < d.re ^ 2 + d.im ^ 2 := by
        have := Complex.normSq_pos.mpr hne_12
        rw [Complex.normSq_apply] at this; linarith
      refine ⟨lam, ?_⟩
      apply Complex.ext
      · have hcr' : ((v 1).re - (v 2).re) * (q.im - (v 2).im) = ((v 1).im - (v 2).im) * (q.re - (v 2).re) := by
          simp only [cross2, Complex.sub_re, Complex.sub_im] at hcr; linarith
        have hden' : ((v 1).re - (v 2).re) ^ 2 + ((v 1).im - (v 2).im) ^ 2 ≠ 0 := by
          simp only [d, Complex.sub_re, Complex.sub_im] at hden; exact ne_of_gt hden
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, lam, d, Complex.sub_re, Complex.sub_im]
        field_simp [hden']; linear_combination -((v 1).im - (v 2).im) * hcr'
      · have hcr' : ((v 1).re - (v 2).re) * (q.im - (v 2).im) = ((v 1).im - (v 2).im) * (q.re - (v 2).re) := by
          simp only [cross2, Complex.sub_re, Complex.sub_im] at hcr; linarith
        have hden' : ((v 1).re - (v 2).re) ^ 2 + ((v 1).im - (v 2).im) ^ 2 ≠ 0 := by
          simp only [d, Complex.sub_re, Complex.sub_im] at hden; exact ne_of_gt hden
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, lam, d, Complex.sub_re, Complex.sub_im]
        field_simp [hden']; linear_combination ((v 1).re - (v 2).re) * hcr'
    obtain ⟨lamu, hlamu⟩ := hcol u hLu0
    obtain ⟨lamw, hlamw⟩ := hcol w hLw0
    -- Notice: `(1 - t₀) lamu + t₀ lamw = s₀ ∈ (0, 1)` (uniqueness on line `v 2 → v 1`)!
    have hlin : (1 - t₀) * lamu + t₀ * lamw = s₀ := by
      have hEq : (((1 - t₀) * lamu + t₀ * lamw - s₀ : ℝ) : ℂ) * (v 1 - v 2) = 0 := by
        have h1 : p = ((1 - ((1 - t₀) * lamu + t₀ * lamw) : ℝ) : ℂ) * v 2 +
            (((1 - t₀) * lamu + t₀ * lamw : ℝ) : ℂ) * v 1 := by
          have hp_eq' : p = ((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * w := hp_eq
          rw [hp_eq', hlamu, hlamw]; push_cast; ring
        have h2 : p = ((1 - s₀ : ℝ) : ℂ) * v 2 + (s₀ : ℂ) * v 1 := hp_diag_eq
        have h12 : ((1 - ((1 - t₀) * lamu + t₀ * lamw) : ℝ) : ℂ) * v 2 +
            (((1 - t₀) * lamu + t₀ * lamw : ℝ) : ℂ) * v 1 =
            ((1 - s₀ : ℝ) : ℂ) * v 2 + (s₀ : ℂ) * v 1 := h1.symm.trans h2
        push_cast at h12 ⊢; linear_combination h12
      have h0 := (mul_eq_zero.mp hEq).resolve_right hne_12
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
    -- Neither `lamu` nor `lamw` can lie strictly in `(0, 1)` (else that vertex lies in `openSeg (v 2) (v 1) ⊆ Δ`!)
    have hnot_open : ∀ (k_idx : Fin P.length) (lam : ℝ),
        P[k_idx.val] = ((1 - lam : ℝ) : ℂ) * v 2 + (lam : ℂ) * v 1 → 0 < lam → lam < 1 → False := by
      intro k_idx lam hlam h0 h1
      have hne0 : k_idx.val ≠ 0 := fun h => by
        have : L (v 0) = 0 := by
          have h0e : P[0]'(by omega) = P[k_idx.val] := by congr 1; exact h.symm
          change L (P[0]'(by omega)) = 0; rw [h0e, hlam, hL_aff]
          simp only [L, cross2, sub_self, Complex.zero_re, Complex.zero_im]; ring
        have : L (v 0) = 2 * triSignedArea v := by
          simp only [L, cross2, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
        linarith
      have hne1 : k_idx.val ≠ 1 := fun h => by
        have hEq : ((1 - lam : ℝ) : ℂ) * (v 2 - v 1) = 0 := by
          have h1e : v 1 = ((1 - lam : ℝ) : ℂ) * v 2 + (lam : ℂ) * v 1 := by
            have : P[1]'(by omega) = P[k_idx.val] := by congr 1; exact h.symm
            change P[1]'(by omega) = _; rw [this]; exact hlam
          push_cast at h1e ⊢; linear_combination -h1e
        have := (mul_eq_zero.mp hEq).resolve_right (by intro hc; exact hne_12 (by linear_combination -hc))
        linarith [Complex.ofReal_eq_zero.mp this]
      have hneL : k_idx.val ≠ P.length - 1 := fun h => by
        have hEq : (lam : ℂ) * (v 1 - v 2) = 0 := by
          have h2e : v 2 = ((1 - lam : ℝ) : ℂ) * v 2 + (lam : ℂ) * v 1 := by
            have : P[P.length - 1]'(by omega) = P[k_idx.val] := by congr 1; exact h.symm
            change P[P.length - 1]'(by omega) = _; rw [this]; exact hlam
          push_cast at h2e ⊢; linear_combination -h2e
        have := (mul_eq_zero.mp hEq).resolve_right hne_12
        linarith [Complex.ofReal_eq_zero.mp this]
      exact hno k_idx (by omega) (by omega) ⟨0, lam, 1 - lam, le_refl 0, le_of_lt h0, by linarith, by ring, by
        rw [hlam]; simp only [Complex.ofReal_zero, zero_mul, zero_add]; ring⟩
    have hnot_u : ¬ (0 < lamu ∧ lamu < 1) := fun ⟨h0, h1⟩ => hnot_open i lamu hlamu h0 h1
    have hnot_w : ¬ (0 < lamw ∧ lamw < 1) := fun ⟨h0, h1⟩ =>
      hnot_open ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ lamw hlamw h0 h1
    -- Since `(1 - t₀) lamu + t₀ lamw = s₀ ∈ (0, 1)` and neither `lamu, lamw ∈ (0, 1)`:
    -- one of `lamu, lamw` is `≤ 0` and the other is `≥ 1`!
    -- If either is strictly `< 0` or strictly `> 1`, then `v 2` (at `lam = 0`) or `v 1` (at `lam = 1`) lies in `openSeg u w`!
    -- If `{lamu, lamw} = {0, 1}`, then `{u, w} = {P[k-1], P[1]}`, impossible since `4 ≤ P.length` and `P.Nodup`!
    have hne_uw : lamu ≠ lamw := fun h => by
      have : lamu = s₀ := by nlinarith
      exact hnot_u ⟨by linarith, by linarith⟩
    have hcases : (lamu ≤ 0 ∧ 1 ≤ lamw) ∨ (lamw ≤ 0 ∧ 1 ≤ lamu) := by
      by_cases hu0 : lamu ≤ 0
      · have hw1 : 1 ≤ lamw := by
          by_contra hlt; push Not at hlt
          by_cases hw0 : 0 < lamw
          · exact hnot_w ⟨hw0, hlt⟩
          · nlinarith
        exact Or.inl ⟨hu0, hw1⟩
      · have hu1 : 1 ≤ lamu := by
          by_contra hlt; push Not at hlt
          exact hnot_u ⟨not_le.mp hu0, hlt⟩
        have hw0 : lamw ≤ 0 := by
          by_contra hgt; push Not at hgt
          by_cases hw1 : lamw < 1
          · exact hnot_w ⟨hgt, by linarith⟩
          · nlinarith
        exact Or.inr ⟨hw0, hu1⟩
    have h01_imp : ∀ a b : ℝ, a ≤ 0 → 1 ≤ b →
        (a < 0 → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1 - r) * a + r * b = 0) ∧
        (1 < b → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1 - r) * a + r * b = 1) := by
      intro a b ha hb
      refine ⟨fun ha' => ⟨(-a) / (b - a), div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith), by field_simp [show b - a ≠ 0 by linarith]; ring⟩,
        fun hb' => ⟨(1 - a) / (b - a), div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), by field_simp [show b - a ≠ 0 by linarith]; ring⟩⟩
    rcases hcases with ⟨hu0, hw1⟩ | ⟨hw0, hu1⟩
    · by_cases hu_lt : lamu < 0
      · obtain ⟨r, hr0, hr1, hr⟩ := (h01_imp lamu lamw hu0 hw1).1 hu_lt
        refine hP.2.2.2 i ⟨P.length - 1, by omega⟩ ⟨r, hr0, hr1, ?_⟩
        change v 2 = ((1 - r : ℝ) : ℂ) * u + (r : ℂ) * w; rw [hlamu, hlamw]
        have : ((1 - r : ℝ) : ℂ) * (((1 - lamu : ℝ) : ℂ) * v 2 + (lamu : ℂ) * v 1) +
            (r : ℂ) * (((1 - lamw : ℝ) : ℂ) * v 2 + (lamw : ℂ) * v 1) =
            ((1 - ((1 - r) * lamu + r * lamw) : ℝ) : ℂ) * v 2 +
            (((1 - r) * lamu + r * lamw : ℝ) : ℂ) * v 1 := by push_cast; ring
        rw [this, hr]; simp
      · by_cases hw_gt : 1 < lamw
        · obtain ⟨r, hr0, hr1, hr⟩ := (h01_imp lamu lamw hu0 hw1).2 hw_gt
          refine hP.2.2.2 i ⟨1, by omega⟩ ⟨r, hr0, hr1, ?_⟩
          change v 1 = ((1 - r : ℝ) : ℂ) * u + (r : ℂ) * w; rw [hlamu, hlamw]
          have : ((1 - r : ℝ) : ℂ) * (((1 - lamu : ℝ) : ℂ) * v 2 + (lamu : ℂ) * v 1) +
              (r : ℂ) * (((1 - lamw : ℝ) : ℂ) * v 2 + (lamw : ℂ) * v 1) =
              ((1 - ((1 - r) * lamu + r * lamw) : ℝ) : ℂ) * v 2 +
              (((1 - r) * lamu + r * lamw : ℝ) : ℂ) * v 1 := by push_cast; ring
          rw [this, hr]; simp
        · have hu_eq : lamu = 0 := by linarith
          have hP_i : P[i.val] = P[P.length - 1]'(by omega) := by
            rw [show P[i.val] = u from rfl, hlamu, hu_eq]; simp [v]
          exact hiL ((List.Nodup.getElem_inj_iff hP.2.1).mp hP_i)
    · by_cases hw_lt : lamw < 0
      · obtain ⟨r, hr0, hr1, hr⟩ := (h01_imp lamw lamu hw0 hu1).1 hw_lt
        refine hP.2.2.2 i ⟨P.length - 1, by omega⟩ ⟨1 - r, by linarith, by linarith, ?_⟩
        change v 2 = ((1 - (1 - r) : ℝ) : ℂ) * u + ((1 - r : ℝ) : ℂ) * w; rw [hlamu, hlamw]
        have : ((1 - (1 - r) : ℝ) : ℂ) * (((1 - lamu : ℝ) : ℂ) * v 2 + (lamu : ℂ) * v 1) +
            ((1 - r : ℝ) : ℂ) * (((1 - lamw : ℝ) : ℂ) * v 2 + (lamw : ℂ) * v 1) =
            ((1 - ((1 - r) * lamw + r * lamu) : ℝ) : ℂ) * v 2 +
            (((1 - r) * lamw + r * lamu : ℝ) : ℂ) * v 1 := by push_cast; ring
        rw [this, hr]; simp
      · by_cases hu_gt : 1 < lamu
        · obtain ⟨r, hr0, hr1, hr⟩ := (h01_imp lamw lamu hw0 hu1).2 hu_gt
          refine hP.2.2.2 i ⟨1, by omega⟩ ⟨1 - r, by linarith, by linarith, ?_⟩
          change v 1 = ((1 - (1 - r) : ℝ) : ℂ) * u + ((1 - r : ℝ) : ℂ) * w; rw [hlamu, hlamw]
          have : ((1 - (1 - r) : ℝ) : ℂ) * (((1 - lamu : ℝ) : ℂ) * v 2 + (lamu : ℂ) * v 1) +
              ((1 - r : ℝ) : ℂ) * (((1 - lamw : ℝ) : ℂ) * v 2 + (lamw : ℂ) * v 1) =
              ((1 - ((1 - r) * lamw + r * lamu) : ℝ) : ℂ) * v 2 +
              (((1 - r) * lamw + r * lamu : ℝ) : ℂ) * v 1 := by push_cast; ring
          rw [this, hr]; simp
        · have hu_eq : lamu = 1 := by linarith
          have hw_eq : lamw = 0 := by linarith
          have hP_i : P[i.val] = P[1]'(by omega) := by
            rw [show P[i.val] = u from rfl, hlamu, hu_eq]; simp [v]
          have hP_ip1 : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[P.length - 1]'(by omega) := by
            rw [show P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = w from rfl, hlamw, hw_eq]; simp [v]
          have hi1 := (List.Nodup.getElem_inj_iff hP.2.1).mp hP_i
          have hip1 := (List.Nodup.getElem_inj_iff hP.2.1).mp hP_ip1
          rw [hi1, Nat.mod_eq_of_lt (by omega)] at hip1; omega

/-- Helper: `windingSum P` is locally constant on `(polyTrace P)ᶜ`. -/
lemma windingSum_eq_on_ball {P : List ℂ} (hP : 1 ≤ P.length) {z : ℂ} (hz : z ∉ polyTrace P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w - z‖ < δ → w ∉ polyTrace P ∧ windingSum P w = windingSum P z := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isClosed_polyTrace P).isOpen_compl z hz
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w ∉ polyTrace P := by
    intro t ht
    refine hδ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w - z = (t : ℂ) * (w - z) := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg (w - z), ht.2]
  refine ⟨by simpa using hseg 1 ⟨zero_le_one, le_refl 1⟩, ?_⟩
  have hconst := windingSum_const_on_path P hP
    (γ := fun t : ℝ => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w) (by fun_prop)
    fun t ht i hi => hseg t ht ⟨i, hi⟩
  simpa using hconst.symm

/-- For a lex-max-CCW simple polygon `P`, points on a sufficiently small circle around `P[0]`
in the exterior angle sectors `[0, α₁)` and `(α₂, 2π]` avoid `polyTrace P` and have `windingSum P = 0`. -/
private lemma windingSum_exterior_sector_lexMax {P : List ℂ} (hP : IsLexMaxCCW P) :
    let h3 := hP.2.choose
    let v := P[0]'(by omega)
    let α₁ := posAngle (P[1]'(by omega) - v)
    let α₂ := posAngle (P[P.length - 1]'(by omega) - v)
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ : ℝ, 0 ≤ θ → θ < α₁ →
        v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∉ polyTrace P ∧
        windingSum P (v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0) ∧
      (∀ θ : ℝ, α₂ < θ → θ ≤ 2 * Real.pi →
        v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∉ polyTrace P ∧
        windingSum P (v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0) := by
  rcases hP with ⟨hsimp, h3, hmax, harea⟩
  let v := P[0]'(by omega)
  let α₁ := posAngle (P[1]'(by omega) - v)
  let α₂ := posAngle (P[P.length - 1]'(by omega) - v)
  have hlex1 : lexLt (P[1]'(by omega) - v) 0 := by
    have h := hmax ⟨1, by omega⟩ (by dsimp; omega)
    rcases h with h | ⟨hr, hi⟩
    · exact Or.inl (by simp [v]; linarith)
    · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
  have hlexL : lexLt (P[P.length - 1]'(by omega) - v) 0 := by
    have h := hmax ⟨P.length - 1, by omega⟩ (by dsimp; omega)
    rcases h with h | ⟨hr, hi⟩
    · exact Or.inl (by simp [v]; linarith)
    · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
  have hα1_mem := posAngle_mem_of_lexLt_zero hlex1
  have hα2_mem := posAngle_mem_of_lexLt_zero hlexL
  have hα1_lt_α2 : α₁ < α₂ := by
    rw [← cross2_pos_iff_posAngle_lt hlex1 hlexL]
    have : triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)] =
        cross2 (P[1]'(by omega) - v) (P[P.length - 1]'(by omega) - v) / 2 := rfl
    linarith
  -- Closed union of all edges NOT incident to `P[0]` does not contain `v` -> positive distance `δ₀`!
  let otherEdges : Finset (Fin P.length) :=
    (Finset.univ.erase ⟨0, by omega⟩).erase ⟨P.length - 1, by omega⟩
  let K_other : Set ℂ := ⋃ i ∈ (otherEdges : Set (Fin P.length)),
    closedSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))
  have hK_closed : IsClosed K_other :=
    otherEdges.finite_toSet.isClosed_biUnion fun i _ => isClosed_closedSeg _ _
  have hv_not_K : v ∉ K_other := by
    intro hmem
    simp only [K_other, Set.mem_iUnion, Finset.mem_coe, otherEdges, Finset.mem_erase,
      Finset.mem_univ, and_true] at hmem
    rcases hmem with ⟨i, ⟨hiL, hi0⟩, hvi⟩
    rcases hvi with ⟨t, ht0, ht1, hvt⟩
    by_cases ht0' : t = 0
    · rw [ht0'] at hvt; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hvt
      exact hi0 (Fin.ext ((List.Nodup.getElem_inj_iff hsimp.2.1).mp hvt.symm))
    · by_cases ht1' : t = 1
      · rw [ht1'] at hvt; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hvt
        have hidx := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hvt.symm
        have hi_lt : i.val < P.length := i.isLt
        by_cases hlast : i.val + 1 < P.length
        · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
        · exact hiL (Fin.ext (by dsimp; omega))
      · exact hsimp.2.2.2 i ⟨0, by omega⟩ ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'),
          lt_of_le_of_ne ht1 ht1', hvt⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_disj⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl v hv_not_K
  -- Helper: `posAngle (δ * exp(i * θ)) = θ` for `δ > 0` and `θ ∈ [0, 2π)`!
  have hposAngle_exp : ∀ {δ θ : ℝ}, 0 < δ → 0 ≤ θ → θ < 2 * Real.pi →
      posAngle ((δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
    intro δ θ hδ hθ0 hθ2
    unfold posAngle
    rw [Complex.arg_real_mul _ hδ]
    by_cases hle : θ ≤ Real.pi
    · have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
        rw [Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hle⟩
      rw [harg, if_pos hθ0]
    · have hgt : Real.pi < θ := not_le.mp hle
      have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ - 2 * Real.pi := by
        have heq : Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [show (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [heq, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
      rw [harg, if_neg (by linarith)]; ring
  -- Helper: for `0 < δ < δ₀` and `θ ∈ [0, 2π]` with `θ ≠ α₁` and `θ ≠ α₂`, `v + δ e^{iθ} ∉ polyTrace P`!
  have havoid_pt : ∀ {δ θ : ℝ}, 0 < δ → δ < δ₀ → 0 ≤ θ → θ ≤ 2 * Real.pi →
      θ ≠ α₁ → θ ≠ α₂ → v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∉ polyTrace P := by
    intro δ θ hδ hδlt hθ0 hθ2 hne1 hne2 ⟨i, hi⟩
    have hnorm_pt : ‖(v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - v‖ = δ := by
      simp [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hδ]
    by_cases hi0 : i.val = 0
    · rcases hi with ⟨t, ht0, ht1, ht⟩
      have hsub : (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = (t : ℂ) * (P[1]'(by omega) - v) := by
        have h0eq : P[i.val] = v := by simp [hi0, v]
        have h1eq : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by
          congr 1; rw [hi0, Nat.mod_eq_of_lt (by omega)]
        rw [h0eq, h1eq] at ht; push_cast at ht ⊢; linear_combination ht
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h => by
        rw [← h] at hsub; simp at hsub
        have := congrArg norm hsub
        simp [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hδ] at this
        linarith
      have hpa : posAngle ((δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = α₁ := by
        rw [hsub]; unfold α₁ posAngle; rw [Complex.arg_real_mul _ ht_pos]
      by_cases hθeq : θ = 2 * Real.pi
      · have : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
          rw [hθeq]; push_cast; exact Complex.exp_two_pi_mul_I
        rw [this, mul_one] at hpa
        have hpa0 : posAngle (δ : ℂ) = 0 := by
          unfold posAngle; rw [Complex.arg_ofReal_of_nonneg (le_of_lt hδ), if_pos (le_refl 0)]
        linarith [hα1_mem.1, Real.pi_pos]
      · rw [hposAngle_exp hδ hθ0 (lt_of_le_of_ne hθ2 hθeq)] at hpa
        exact hne1 hpa
    · by_cases hiL : i.val = P.length - 1
      · rcases hi with ⟨t, ht0, ht1, ht⟩
        have hsub : (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
            ((1 - t : ℝ) : ℂ) * (P[P.length - 1]'(by omega) - v) := by
          have h0eq : P[i.val] = P[P.length - 1]'(by omega) := by simp [hiL]
          have h1eq : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = v := by
            simp only [v]; congr 1
            rw [hiL, show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
          rw [h0eq, h1eq] at ht; push_cast at ht ⊢; linear_combination ht
        have ht1_pos : 0 < 1 - t := lt_of_le_of_ne (by linarith) fun h => by
          rw [← h] at hsub; simp at hsub
          have := congrArg norm hsub
          simp [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hδ] at this
          linarith
        have hpa : posAngle ((δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = α₂ := by
          rw [hsub]; unfold α₂ posAngle; rw [Complex.arg_real_mul _ ht1_pos]
        by_cases hθeq : θ = 2 * Real.pi
        · have : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
            rw [hθeq]; push_cast; exact Complex.exp_two_pi_mul_I
          rw [this, mul_one] at hpa
          have hpa0 : posAngle (δ : ℂ) = 0 := by
            unfold posAngle; rw [Complex.arg_ofReal_of_nonneg (le_of_lt hδ), if_pos (le_refl 0)]
          linarith [hα2_mem.1, Real.pi_pos]
        · rw [hposAngle_exp hδ hθ0 (lt_of_le_of_ne hθ2 hθeq)] at hpa
          exact hne2 hpa
      · have hmem_other : i ∈ otherEdges := Finset.mem_erase.mpr ⟨fun h => hiL (congrArg Fin.val h),
          Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Fin.val h), Finset.mem_univ _⟩⟩
        have hball : v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball v δ₀ := by
          rw [Metric.mem_ball, dist_eq_norm, hnorm_pt]; exact hδlt
        exact hδ₀_disj hball (Set.mem_biUnion hmem_other hi)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ hδlt => ⟨?_, ?_⟩⟩
  · intro θ hθ0 hθlt
    have hθ2 : θ ≤ 2 * Real.pi := by linarith [hα1_mem.2, Real.pi_pos]
    refine ⟨havoid_pt hδ hδlt hθ0 hθ2 (ne_of_lt hθlt) (ne_of_lt (lt_trans hθlt hα1_lt_α2)), ?_⟩
    have h0 := (windingSum_eq_zero_of_lexLt_lexMax (by omega) hmax (z := v + (δ : ℂ))
      (Or.inl (by simp [v]; linarith))).2
    have hconst := windingSum_const_on_path P (by omega)
      (γ := fun s : ℝ => v + (δ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) (by fun_prop)
      fun s hs i hi => havoid_pt hδ hδlt (mul_nonneg hs.1 hθ0)
        (le_trans (mul_le_of_le_one_left hθ0 hs.2) hθ2)
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left hθ0 hs.2) hθlt))
        (ne_of_lt (lt_trans (lt_of_le_of_lt (mul_le_of_le_one_left hθ0 hs.2) hθlt) hα1_lt_α2)) ⟨i, hi⟩
    simpa [h0] using hconst.symm
  · intro θ hθgt hθ2
    have hθ0 : 0 ≤ θ := by linarith [hα2_mem.1, Real.pi_pos]
    refine ⟨havoid_pt hδ hδlt hθ0 hθ2 (ne_of_gt (lt_trans hα1_lt_α2 hθgt)) (ne_of_gt hθgt), ?_⟩
    have h0 := (windingSum_eq_zero_of_lexLt_lexMax (by omega) hmax (z := v + (δ : ℂ))
      (Or.inl (by simp [v]; linarith))).2
    have hconst := windingSum_const_on_path P (by omega)
      (γ := fun s : ℝ => v + (δ : ℂ) * Complex.exp ((((1 - s) * (2 * Real.pi) + s * θ : ℝ) : ℂ) * Complex.I))
      (by fun_prop) fun s hs i hi => by
        have hangle_gt : α₂ < (1 - s) * (2 * Real.pi) + s * θ := by nlinarith [hs.1, hs.2, hα2_mem.2, Real.pi_pos]
        have hangle_le : (1 - s) * (2 * Real.pi) + s * θ ≤ 2 * Real.pi := by nlinarith [hs.1, hs.2]
        exact havoid_pt hδ hδlt (by linarith [hα2_mem.1, Real.pi_pos]) hangle_le
          (ne_of_gt (lt_trans hα1_lt_α2 hangle_gt)) (ne_of_gt hangle_gt) ⟨i, hi⟩
    have hstart : v + (δ : ℂ) * Complex.exp ((((1 - 0) * (2 * Real.pi) + 0 * θ : ℝ) : ℂ) * Complex.I) =
        v + (δ : ℂ) := by
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]
    have hend : v + (δ : ℂ) * Complex.exp ((((1 - 1) * (2 * Real.pi) + 1 * θ : ℝ) : ℂ) * Complex.I) =
        v + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp
    rw [hstart, hend, h0] at hconst
    exact hconst.symm

/-- **Main Polygon Winding Dichotomy Theorem (`windingSum_eq_zero_or_two_pi`)**:
For EVERY lex-max-CCW simple polygon `P : List ℂ` and EVERY `z ∉ polyTrace P`,
`windingSum P z = 0 ∨ windingSum P z = 2 * Real.pi`! -/
private lemma chord_split_P1_ext_P2 {P : List ℂ} (hsimp : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (hmax : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega)))
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 2 ≤ P.length)
    (hchord_disj_vert : ∀ j : Fin P.length, P[j.val] ∉ openSeg (P[0]'(by omega)) (P[m]'(by omega)))
    (hchord_disj_edge : ∀ i : Fin P.length,
      Disjoint (openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))))
               (openSeg (P[0]'(by omega)) (P[m]'(by omega))))
    (hP2_CCW : IsLexMaxCCW (P[0]'(by omega) :: P.drop m))
    (harea1 : (0 : ℝ) < triSignedArea ![(P.take (m + 1))[0]'(by simp; omega), (P.take (m + 1))[1]'(by simp; omega),
      (P.take (m + 1))[(P.take (m + 1)).length - 1]'(by simp; omega)]) :
    ∀ i : Fin m, ∀ q ∈ openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))),
      q ∉ polyTrace (P[0]'(by omega) :: P.drop m) ∧ windingSum (P[0]'(by omega) :: P.drop m) q = 0 := by
  let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
  let P₁ : List ℂ := P.take (m + 1)
  let P₂ : List ℂ := P[0]'(by omega) :: P.drop m
  have hlen1 : P₁.length = m + 1 := by simp [P₁]; omega
  have hlen2 : P₂.length = P.length - m + 1 := by simp [P₂]
  have hP2_get : ∀ j : Fin P₂.length,
      P₂[j.val] = if j.val = 0 then P[0]'(by omega) else P[m + j.val - 1]'(by have := j.isLt; omega) := by
    intro j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, P₂, List.getElem_cons_zero]
    · simp only [hj0, ↓reduceIte]
      have hj1 : j.val = (j.val - 1) + 1 := by omega
      have hjLt := j.isLt
      have hget : P₂[j.val] = P₂[(j.val - 1) + 1]'(by omega) := by congr 1
      rw [hget]; simp only [P₂, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  -- Connect `P[0] → P[1] → ... → P[m]` (a connected piecewise-linear curve!) from `v + δ e^{i α₁}`!
  -- First show EVERY point `q` on `P[0] → ... → P[m]` (excluding endpoints `v 0, P[m]`) avoids `polyTrace P₂`!
  have hpath_avoids : ∀ (k : Fin m) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ¬ (k.val = 0 ∧ t = 0) → ¬ (k.val + 1 = m ∧ t = 1) →
      ((1 - t : ℝ) : ℂ) * P[k.val] + (t : ℂ) * P[(k.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) ∉ polyTrace P₂ := by
    intro k t ht0 ht1 hnot0 hnot1 ⟨j, hj⟩
    let q := ((1 - t : ℝ) : ℂ) * P[k.val] + (t : ℂ) * P[(k.val + 1) % P.length]'(Nat.mod_lt _ (by omega))
    by_cases hj0 : j.val = 0
    · have h1 : P₂[j.val] = v 0 := by simp [hj0, P₂, v]
      have h2 : P₂[(j.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) = P[m]'(by omega) := by
        simp only [hj0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < P₂.length by omega), P₂, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
      rw [h1, h2] at hj
      rcases hj with ⟨s, hs0, hs1, hq_s⟩
      by_cases hs0' : s = 0
      · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
        by_cases ht0' : t = 0
        · subst ht0'; simp only [q, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
          exact hnot0 ⟨(List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s, rfl⟩
        · by_cases ht1' : t = 1
          · subst ht1'; simp only [q, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
            rw [Nat.mod_eq_of_lt (by omega)] at this; omega
          · exact hsimp.2.2.2 ⟨k.val, by omega⟩ ⟨0, by omega⟩
              ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
      · by_cases hs1' : s = 1
        · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
          by_cases ht0' : t = 0
          · subst ht0'; simp only [q, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s; omega
          · by_cases ht1' : t = 1
            · subst ht1'; simp only [q, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
              have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
              rw [Nat.mod_eq_of_lt (by omega)] at this; exact hnot1 ⟨this, rfl⟩
            · exact hsimp.2.2.2 ⟨k.val, by omega⟩ ⟨m, by omega⟩
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
        · have hq_open_c : q ∈ openSeg (v 0) (P[m]'(by omega)) :=
            ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
          by_cases ht0' : t = 0
          · simp only [q, ht0', sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_open_c
            exact hchord_disj_vert ⟨k.val, by omega⟩ hq_open_c
          · by_cases ht1' : t = 1
            · simp only [q, ht1', sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_open_c
              exact hchord_disj_vert ⟨(k.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ hq_open_c
            · exact Set.disjoint_left.mp (hchord_disj_edge ⟨k.val, by omega⟩)
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩ hq_open_c
    · have h1 : P₂[j.val] = P[m + j.val - 1]'(by omega) := by rw [hP2_get j, if_neg hj0]
      have h2 : P₂[(j.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
          P[(m + j.val - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
        by_cases hlast : j.val + 1 < P₂.length
        · have hjLt := j.isLt
          have hmod_r : (m + j.val - 1 + 1) % P.length = m + j.val := by
            rw [show m + j.val - 1 + 1 = m + j.val by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [Nat.mod_eq_of_lt hlast, hP2_get ⟨j.val + 1, hlast⟩, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hmod_r]
          congr 1
        · simp only [show (j.val + 1) % P₂.length = 0 by rw [show j.val + 1 = P₂.length by omega, Nat.mod_self], show (m + j.val - 1 + 1) % P.length = 0 by rw [show m + j.val - 1 + 1 = P.length by omega, Nat.mod_self]]
          rfl
      rw [h1, h2] at hj
      rcases hj with ⟨s, hs0, hs1, hq_s⟩
      -- Edge `k` (`0 ≤ k < m`) vs edge `m + j - 1` (`m ≤ m + j - 1 < P.length`): distinct indices!
      have hne_idx : (⟨k.val, by omega⟩ : Fin P.length) ≠ ⟨m + j.val - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      by_cases ht0' : t = 0
      · subst ht0'; simp only [q, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
        by_cases hs0' : s = 0
        · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
          have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s; omega
        · by_cases hs1' : s = 1
          · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
            by_cases hlast : m + j.val - 1 + 1 < P.length
            · rw [Nat.mod_eq_of_lt hlast] at this; omega
            · rw [show m + j.val - 1 + 1 = P.length by omega, Nat.mod_self] at this
              exact hnot0 ⟨this, rfl⟩
          · exact hsimp.2.2.2 ⟨m + j.val - 1, by omega⟩ ⟨k.val, by omega⟩
              ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
      · by_cases ht1' : t = 1
        · subst ht1'; simp only [q, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
          by_cases hs0' : s = 0
          · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
            rw [Nat.mod_eq_of_lt (by omega)] at this
            have : j.val = 1 ∧ k.val + 1 = m := by omega
            exact hnot1 ⟨this.2, rfl⟩
          · by_cases hs1' : s = 1
            · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
              have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
              rw [Nat.mod_eq_of_lt (by omega)] at this
              by_cases hlast : m + j.val - 1 + 1 < P.length
              · rw [Nat.mod_eq_of_lt hlast] at this; omega
              · rw [show m + j.val - 1 + 1 = P.length by omega, Nat.mod_self] at this; omega
            · exact hsimp.2.2.2 ⟨m + j.val - 1, by omega⟩ ⟨(k.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩
                ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
        · by_cases hs0' : s = 0
          · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
            exact hsimp.2.2.2 ⟨k.val, by omega⟩ ⟨m + j.val - 1, by omega⟩
              ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
          · by_cases hs1' : s = 1
            · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
              exact hsimp.2.2.2 ⟨k.val, by omega⟩ ⟨(m + j.val - 1 + 1) % P.length, Nat.mod_lt _ (by omega)⟩
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
            · exact Set.disjoint_left.mp (hsimp.2.2.1 ⟨k.val, by omega⟩ ⟨m + j.val - 1, by omega⟩ hne_idx)
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩
                ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
  -- Base: `windingSum P₂` is `0` at a point `v + δ e^{i α₁} ∈ openSeg P[0] P[1]`!
  obtain ⟨δ₀, hδ₀_pos, hsec2⟩ := windingSum_exterior_sector_lexMax hP2_CCW
  have hlex1 : lexLt (P[1]'(by omega) - v 0) 0 := by
    rcases hmax ⟨1, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
    · exact Or.inl (by simp [v]; linarith)
    · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
  have hlexm : lexLt (P[m]'(by omega) - v 0) 0 := by
    rcases hmax ⟨m, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
    · exact Or.inl (by simp [v]; linarith)
    · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
  have hα1_lt_αm : posAngle (P[1]'(by omega) - v 0) < posAngle (P₂[1]'(by omega) - P₂[0]'(by omega)) := by
    have hP2_1 : P₂[1]'(by omega) - P₂[0]'(by omega) = P[m]'(by omega) - v 0 := by
      simp [P₂, List.getElem_drop, v]
    rw [hP2_1, ← cross2_pos_iff_posAngle_lt hlex1 hlexm]
    have : triSignedArea ![P₁[0]'(by omega), P₁[1]'(by omega), P₁[P₁.length - 1]'(by omega)] =
        cross2 (P[1]'(by omega) - v 0) (P[m]'(by omega) - v 0) / 2 := by
      have h0 : P₁[0]'(by omega) = v 0 := List.getElem_take
      have h1 : P₁[1]'(by omega) = P[1]'(by omega) := List.getElem_take
      have h2 : P₁[P₁.length - 1]'(by omega) = P[m]'(by omega) := by
        simp only [P₁, hlen1, Nat.add_sub_cancel]; exact List.getElem_take
      rw [h0, h1, h2]; rfl
    linarith
  have hnorm1_pos : (0 : ℝ) < ‖P[1]'(by omega) - v 0‖ := norm_pos_iff.mpr fun h => by
    have h1 : P[1]'(by omega) = P[0]'(by omega) := sub_eq_zero.mp (by simpa [v] using h)
    have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp h1; omega
  let δ₁ : ℝ := min (δ₀ / 2) (‖P[1]'(by omega) - v 0‖ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₁_lt : δ₁ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let s₁ : ℝ := δ₁ / ‖P[1]'(by omega) - v 0‖
  have hs₁_0 : 0 < s₁ := div_pos hδ₁_pos hnorm1_pos
  have hs₁_1 : s₁ < 1 := (div_lt_one hnorm1_pos).mpr
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hpt_eq : P₂[0]'(by omega) + (δ₁ : ℂ) * Complex.exp ((posAngle (P[1]'(by omega) - v 0) : ℂ) * Complex.I) =
      ((1 - s₁ : ℝ) : ℂ) * P[0]'(by omega) + (s₁ : ℂ) * P[1]'(by omega) := by
    have hP2_0 : P₂[0]'(by omega) = P[0]'(by omega) := rfl
    have hexp : Complex.exp ((posAngle (P[1]'(by omega) - v 0) : ℂ) * Complex.I) =
        (P[1]'(by omega) - v 0) / ((‖P[1]'(by omega) - v 0‖ : ℝ) : ℂ) := by
      have h1 : Complex.exp ((posAngle (P[1]'(by omega) - v 0) : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg (P[1]'(by omega) - v 0) : ℂ) * Complex.I) := by
        unfold posAngle; split_ifs
        · rfl
        · rw [show (((Complex.arg (P[1]'(by omega) - v 0) + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                (Complex.arg (P[1]'(by omega) - v 0) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
                push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [h1]
      have := Complex.norm_mul_exp_arg_mul_I (P[1]'(by omega) - v 0)
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm1_pos)) (by rw [mul_comm, this])
    rw [hP2_0, hexp]; simp only [s₁, v, Matrix.cons_val_zero]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm1_pos)]; ring
  have hw_s1 : windingSum P₂ (((1 - s₁ : ℝ) : ℂ) * P[0]'(by omega) + (s₁ : ℂ) * P[1]'(by omega)) = 0 := by
    rw [← hpt_eq]
    exact ((hsec2 δ₁ hδ₁_pos hδ₁_lt).1 (posAngle (P[1]'(by omega) - v 0))
      (le_of_lt (lt_trans (by positivity) (posAngle_mem_of_lexLt_zero hlex1).1)) hα1_lt_αm).2
  -- By induction on `k` from `0` to `m - 1`, `windingSum P₂` is `0` on `P[k]` (for `1 ≤ k < m`) and on `openSeg P[k] P[k+1]`!
  have hvert_zero : ∀ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m), windingSum P₂ (P[k]'(by omega)) = 0 := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ r ihr =>
      by_cases hr0 : r = 0
      · subst hr0
        -- Connect `s₁`-point on `(P[0], P[1])` to `P[1]` along `(P[0], P[1])`!
        have hconst := windingSum_const_on_path P₂ (by omega)
          (γ := fun u : ℝ => ((1 - ((1 - u) * s₁ + u) : ℝ) : ℂ) * P[0]'(by omega) +
            (((1 - u) * s₁ + u : ℝ) : ℂ) * P[1]'(by omega)) (by fun_prop) fun u hu j hj => by
          have ht0 : 0 < (1 - u) * s₁ + u := by nlinarith [hu.1, hu.2]
          have ht1 : (1 - u) * s₁ + u ≤ 1 := by nlinarith [hu.1, hu.2]
          have h := hpath_avoids ⟨0, by omega⟩ ((1 - u) * s₁ + u) (le_of_lt ht0) ht1
            (fun hc => by linarith [hc.2]) (fun hc => by dsimp at hc; omega)
          have hmod : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hp2 : P[(0 + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by congr 1
          exact h ⟨j, by rwa [hp2]⟩
        have h0e : ((1 - ((1 - 0) * s₁ + 0) : ℝ) : ℂ) * P[0]'(by omega) +
            (((1 - 0) * s₁ + 0 : ℝ) : ℂ) * P[1]'(by omega) =
            ((1 - s₁ : ℝ) : ℂ) * P[0]'(by omega) + (s₁ : ℂ) * P[1]'(by omega) := by simp
        have h1e : ((1 - ((1 - 1) * s₁ + 1) : ℝ) : ℂ) * P[0]'(by omega) +
            (((1 - 1) * s₁ + 1 : ℝ) : ℂ) * P[1]'(by omega) = P[1]'(by omega) := by simp
        rw [h0e, h1e, hw_s1] at hconst; exact hconst.symm
      · have hr := ihr (by omega) (by omega)
        have hconst := windingSum_const_on_path P₂ (by omega)
          (γ := fun u : ℝ => ((1 - u : ℝ) : ℂ) * P[r]'(by omega) + (u : ℂ) * P[r + 1]'(by omega))
          (by fun_prop) fun u hu j hj => by
          have h := hpath_avoids ⟨r, by omega⟩ u hu.1 hu.2 (fun hc => hr0 hc.1) (fun hc => by dsimp at hc; omega)
          have hmod : (r + 1) % P.length = r + 1 := Nat.mod_eq_of_lt (by omega)
          have hp2 : P[(r + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[r + 1]'(by omega) := by congr 1
          exact h ⟨j, by rwa [hp2]⟩
        simpa [hr] using hconst.symm
  intro i q hq
  rcases hq with ⟨t, ht0, ht1, rfl⟩
  refine ⟨hpath_avoids i t (le_of_lt ht0) (le_of_lt ht1) (fun hc => by linarith [hc.2]) (fun hc => by linarith [hc.2]), ?_⟩
  by_cases hi0 : i.val = 0
  · -- Connect `s₁`-point on `(P[0], P[1])` to `t`-point on `(P[0], P[1])`!
    have hconst := windingSum_const_on_path P₂ (by omega)
      (γ := fun u : ℝ => ((1 - ((1 - u) * s₁ + u * t) : ℝ) : ℂ) * P[0]'(by omega) +
        (((1 - u) * s₁ + u * t : ℝ) : ℂ) * P[1]'(by omega)) (by fun_prop) fun u hu j hj => by
      have h0' : 0 < (1 - u) * s₁ + u * t := by
        by_cases hu0 : u = 0
        · subst hu0; linarith
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0); nlinarith [hu.2, hs₁_0, ht0]
      have h1' : (1 - u) * s₁ + u * t < 1 := by
        by_cases hu0 : u = 0
        · subst hu0; linarith
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0); nlinarith [hu.2, hs₁_1, ht1]
      have h := hpath_avoids ⟨0, by omega⟩ ((1 - u) * s₁ + u * t) (le_of_lt h0') (le_of_lt h1')
        (fun hc => by linarith [hc.2]) (fun hc => by linarith [hc.2])
      have hmod : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hp2 : P[(0 + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by congr 1
      exact h ⟨j, by rwa [hp2]⟩
    have hmod : (i.val + 1) % P.length = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)]
    have hEq1 : ((1 - t : ℝ) : ℂ) * P[i.val] + (t : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
        ((1 - t : ℝ) : ℂ) * P[0]'(by omega) + (t : ℂ) * P[1]'(by omega) := by
      have hp1 : P[i.val] = P[0]'(by omega) := by congr 1
      have hp2 : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by congr 1
      rw [hp1, hp2]
    have h0e : ((1 - ((1 - 0) * s₁ + 0 * t) : ℝ) : ℂ) * P[0]'(by omega) +
        (((1 - 0) * s₁ + 0 * t : ℝ) : ℂ) * P[1]'(by omega) =
        ((1 - s₁ : ℝ) : ℂ) * P[0]'(by omega) + (s₁ : ℂ) * P[1]'(by omega) := by simp
    have h1e : ((1 - ((1 - 1) * s₁ + 1 * t) : ℝ) : ℂ) * P[0]'(by omega) +
        (((1 - 1) * s₁ + 1 * t : ℝ) : ℂ) * P[1]'(by omega) =
        ((1 - t : ℝ) : ℂ) * P[0]'(by omega) + (t : ℂ) * P[1]'(by omega) := by simp
    rw [h0e, h1e, hw_s1] at hconst
    rw [hEq1]; exact hconst.symm
  · -- Connect `P[i]` (`1 ≤ i < m`) to `t`-point on `(P[i], P[i+1])`!
    have hvi := hvert_zero i.val (by omega) i.isLt
    have hconst := windingSum_const_on_path P₂ (by omega)
      (γ := fun u : ℝ => ((1 - (u * t) : ℝ) : ℂ) * P[i.val] +
        ((u * t : ℝ) : ℂ) * P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))
      (by fun_prop) fun u hu j hj => by
      have h0' : 0 ≤ u * t := mul_nonneg hu.1 (le_of_lt ht0)
      have h1' : u * t < 1 := by nlinarith [hu.1, hu.2]
      exact hpath_avoids i (u * t) h0' (le_of_lt h1') (fun hc => hi0 hc.1) (fun hc => by linarith [hc.2]) ⟨j, hj⟩
    simpa [hvi] using hconst.symm

private lemma chord_split_P2_ext_P1 {P : List ℂ} (hsimp : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (hmax : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega)))
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 2 ≤ P.length)
    (hchord_disj_vert : ∀ j : Fin P.length, P[j.val] ∉ openSeg (P[0]'(by omega)) (P[m]'(by omega)))
    (hchord_disj_edge : ∀ i : Fin P.length,
      Disjoint (openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))))
               (openSeg (P[0]'(by omega)) (P[m]'(by omega))))
    (hP1_CCW : IsLexMaxCCW (P.take (m + 1)))
    (harea2 : (0 : ℝ) < triSignedArea ![(P[0]'(by omega) :: P.drop m)[0]'(by simp),
      (P[0]'(by omega) :: P.drop m)[1]'(by simp; omega),
      (P[0]'(by omega) :: P.drop m)[(P[0]'(by omega) :: P.drop m).length - 1]'(by simp)]) :
    ∀ i : Fin (P.length - m),
      ∀ q ∈ openSeg (P[m + i.val]'(by have := i.isLt; omega))
        (P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))),
        q ∉ polyTrace (P.take (m + 1)) ∧ windingSum (P.take (m + 1)) q = 0 := by
  let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
  let P₁ : List ℂ := P.take (m + 1)
  let P₂ : List ℂ := P[0]'(by omega) :: P.drop m
  have hlen1 : P₁.length = m + 1 := by simp [P₁]; omega
  have hlen2 : P₂.length = P.length - m + 1 := by simp [P₂]
  have hpath_avoids : ∀ (k : Fin (P.length - m)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ¬ (k.val = 0 ∧ t = 0) → ¬ (m + k.val + 1 = P.length ∧ t = 1) →
      ((1 - t : ℝ) : ℂ) * P[m + k.val]'(by omega) +
        (t : ℂ) * P[(m + k.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) ∉ polyTrace P₁ := by
    intro k t ht0 ht1 hnot0 hnot1 ⟨j, hj⟩
    let q := ((1 - t : ℝ) : ℂ) * P[m + k.val]'(by omega) +
      (t : ℂ) * P[(m + k.val + 1) % P.length]'(Nat.mod_lt _ (by omega))
    by_cases hjm : j.val = m
    · have h1 : P₁[j.val] = P[m]'(by omega) := by simp only [hjm]; exact List.getElem_take
      have h2 : P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
        simp only [P₁, show (j.val + 1) % P₁.length = 0 by rw [hjm, hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
      rw [h1, h2] at hj
      rcases hj with ⟨s, hs0, hs1, hq_s⟩
      by_cases hs0' : s = 0
      · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
        by_cases ht0' : t = 0
        · subst ht0'; simp only [q, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
          have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
          exact hnot0 ⟨by omega, rfl⟩
        · by_cases ht1' : t = 1
          · subst ht1'; simp only [q, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
            by_cases hlast : m + k.val + 1 < P.length
            · rw [Nat.mod_eq_of_lt hlast] at this; omega
            · rw [show m + k.val + 1 = P.length by omega, Nat.mod_self] at this; omega
          · exact hsimp.2.2.2 ⟨m + k.val, by omega⟩ ⟨m, by omega⟩
              ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
      · by_cases hs1' : s = 1
        · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
          by_cases ht0' : t = 0
          · subst ht0'; simp only [q, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s; omega
          · by_cases ht1' : t = 1
            · subst ht1'; simp only [q, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
              have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
              by_cases hlast : m + k.val + 1 < P.length
              · rw [Nat.mod_eq_of_lt hlast] at this; omega
              · exact hnot1 ⟨by omega, rfl⟩
            · exact hsimp.2.2.2 ⟨m + k.val, by omega⟩ ⟨0, by omega⟩
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
        · have hq_open_c : q ∈ openSeg (v 0) (P[m]'(by omega)) :=
            ⟨1 - s, by linarith [lt_of_le_of_ne hs1 hs1'], by linarith [lt_of_le_of_ne hs0 (Ne.symm hs0')],
              by rw [show q = ((1 - s : ℝ) : ℂ) * P[m]'(by omega) + (s : ℂ) * v 0 from hq_s]; push_cast; ring⟩
          by_cases ht0' : t = 0
          · simp only [q, ht0', sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_open_c
            exact hchord_disj_vert ⟨m + k.val, by omega⟩ hq_open_c
          · by_cases ht1' : t = 1
            · simp only [q, ht1', sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_open_c
              exact hchord_disj_vert ⟨(m + k.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ hq_open_c
            · exact Set.disjoint_left.mp (hchord_disj_edge ⟨m + k.val, by omega⟩)
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩ hq_open_c
    · have hjlt : j.val < m := by omega
      have h1 : P₁[j.val] = P[j.val]'(by omega) := List.getElem_take
      have h2 : P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
          P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
        simp only [P₁, show (j.val + 1) % P₁.length = j.val + 1 from Nat.mod_eq_of_lt (by omega), show (j.val + 1) % P.length = j.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
      rw [h1, h2] at hj
      rcases hj with ⟨s, hs0, hs1, hq_s⟩
      have hne_idx : (⟨m + k.val, by omega⟩ : Fin P.length) ≠ ⟨j.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      by_cases ht0' : t = 0
      · subst ht0'; simp only [q, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
        by_cases hs0' : s = 0
        · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
          have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s; omega
        · by_cases hs1' : s = 1
          · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
            rw [Nat.mod_eq_of_lt (by omega)] at this
            exact hnot0 ⟨by omega, rfl⟩
          · exact hsimp.2.2.2 ⟨j.val, by omega⟩ ⟨m + k.val, by omega⟩
              ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
      · by_cases ht1' : t = 1
        · subst ht1'; simp only [q, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
          by_cases hs0' : s = 0
          · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
            by_cases hlast : m + k.val + 1 < P.length
            · rw [Nat.mod_eq_of_lt hlast] at this; omega
            · exact hnot1 ⟨by omega, rfl⟩
          · by_cases hs1' : s = 1
            · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
              have hkLt := k.isLt
              have hidx := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hq_s
              have hm1 : (j.val + 1) % P.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm1] at hidx
              by_cases hlast : m + k.val + 1 < P.length
              · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
              · rw [show m + k.val + 1 = P.length by omega, Nat.mod_self] at hidx; omega
            · exact hsimp.2.2.2 ⟨j.val, by omega⟩ ⟨(m + k.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩
                ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
        · by_cases hs0' : s = 0
          · rw [hs0'] at hq_s; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hq_s
            exact hsimp.2.2.2 ⟨m + k.val, by omega⟩ ⟨j.val, by omega⟩
              ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
          · by_cases hs1' : s = 1
            · rw [hs1'] at hq_s; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hq_s
              exact hsimp.2.2.2 ⟨m + k.val, by omega⟩ ⟨(j.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', hq_s.symm⟩
            · exact Set.disjoint_left.mp (hsimp.2.2.1 ⟨m + k.val, by omega⟩ ⟨j.val, by omega⟩ hne_idx)
                ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩
                ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hq_s⟩
  -- Base: `windingSum P₁` is `0` at a point `v + δ e^{i α₂} ∈ openSeg P[k-1] P[0]`!
  obtain ⟨δ₀, hδ₀_pos, hsec1⟩ := windingSum_exterior_sector_lexMax hP1_CCW
  have hlexm : lexLt (P[m]'(by omega) - v 0) 0 := by
    rcases hmax ⟨m, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
    · exact Or.inl (by simp [v]; linarith)
    · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
  have hlexL : lexLt (P[P.length - 1]'(by omega) - v 0) 0 := by
    rcases hmax ⟨P.length - 1, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
    · exact Or.inl (by simp [v]; linarith)
    · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
  have hαm_lt_αL : posAngle (P₁[P₁.length - 1]'(by omega) - P₁[0]'(by omega)) <
      posAngle (P[P.length - 1]'(by omega) - v 0) := by
    have hP1_last : P₁[P₁.length - 1]'(by omega) - P₁[0]'(by omega) = P[m]'(by omega) - v 0 := by
      have h0 : P₁[0]'(by omega) = v 0 := List.getElem_take
      have h2 : P₁[P₁.length - 1]'(by omega) = P[m]'(by omega) := by
        simp only [P₁, hlen1, Nat.add_sub_cancel]; exact List.getElem_take
      rw [h0, h2]
    rw [hP1_last, ← cross2_pos_iff_posAngle_lt hlexm hlexL]
    have : triSignedArea ![P₂[0]'(by omega), P₂[1]'(by omega), P₂[P₂.length - 1]'(by omega)] =
        cross2 (P[m]'(by omega) - v 0) (P[P.length - 1]'(by omega) - v 0) / 2 := by
      have h0 : P₂[0]'(by omega) = v 0 := rfl
      have h1 : P₂[1]'(by omega) = P[m]'(by omega) := by simp [P₂, List.getElem_drop]
      have h2 : P₂[P₂.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        have : P₂.length - 1 = (P.length - 1 - m) + 1 := by omega
        simp only [P₂, this, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
      rw [h0, h1, h2]; rfl
    linarith
  have hnormL_pos : 0 < ‖P[P.length - 1]'(by omega) - v 0‖ := norm_pos_iff.mpr fun h => by
    have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp (sub_eq_zero.mp h); omega
  let δ₂ : ℝ := min (δ₀ / 2) (‖P[P.length - 1]'(by omega) - v 0‖ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by linarith)
  have hδ₂_lt : δ₂ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let s₂ : ℝ := 1 - δ₂ / ‖P[P.length - 1]'(by omega) - v 0‖
  have hs₂_0 : 0 < s₂ := by
    have : δ₂ / ‖P[P.length - 1]'(by omega) - v 0‖ < 1 :=
      (div_lt_one hnormL_pos).mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith
  have hs₂_1 : s₂ < 1 := by have : 0 < δ₂ / ‖P[P.length - 1]'(by omega) - v 0‖ := div_pos hδ₂_pos hnormL_pos; linarith
  have hpt_eq : P₁[0]'(by omega) + (δ₂ : ℂ) * Complex.exp ((posAngle (P[P.length - 1]'(by omega) - v 0) : ℂ) * Complex.I) =
      ((1 - s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (s₂ : ℂ) * P[0]'(by omega) := by
    have hP1_0 : P₁[0]'(by omega) = P[0]'(by omega) := List.getElem_take
    have hexp : Complex.exp ((posAngle (P[P.length - 1]'(by omega) - v 0) : ℂ) * Complex.I) =
        (P[P.length - 1]'(by omega) - v 0) / ((‖P[P.length - 1]'(by omega) - v 0‖ : ℝ) : ℂ) := by
      have h1 : Complex.exp ((posAngle (P[P.length - 1]'(by omega) - v 0) : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg (P[P.length - 1]'(by omega) - v 0) : ℂ) * Complex.I) := by
        unfold posAngle; split_ifs
        · rfl
        · rw [show (((Complex.arg (P[P.length - 1]'(by omega) - v 0) + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                (Complex.arg (P[P.length - 1]'(by omega) - v 0) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
                push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [h1]
      have := Complex.norm_mul_exp_arg_mul_I (P[P.length - 1]'(by omega) - v 0)
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (ne_of_gt hnormL_pos)) (by rw [mul_comm, this])
    rw [hP1_0, hexp]; simp only [s₂, v, Matrix.cons_val_zero]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hnormL_pos)]; ring
  have hw_s2 : windingSum P₁ (((1 - s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (s₂ : ℂ) * P[0]'(by omega)) = 0 := by
    rw [← hpt_eq]
    exact ((hsec1 δ₂ hδ₂_pos hδ₂_lt).2 (posAngle (P[P.length - 1]'(by omega) - v 0))
      hαm_lt_αL (le_trans (posAngle_mem_of_lexLt_zero hlexL).2 (by linarith [Real.pi_pos]))).2
  -- Walk backwards from `P[k-1]` down to `P[m+1]`!
  have hvert_zero : ∀ d : ℕ, d < P.length - 1 - m →
      windingSum P₁ (P[P.length - 1 - d]'(by omega)) = 0 := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      have hconst := windingSum_const_on_path P₁ (by omega)
        (γ := fun u : ℝ => ((1 - (1 - u) * s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
          (((1 - u) * s₂ : ℝ) : ℂ) * P[0]'(by omega)) (by fun_prop) fun u hu j hj => by
        have ht0 : 0 ≤ (1 - u) * s₂ := by nlinarith [hu.1, hu.2]
        have ht1 : (1 - u) * s₂ < 1 := by nlinarith [hu.1, hu.2]
        have h := hpath_avoids ⟨P.length - 1 - m, by omega⟩ ((1 - u) * s₂) ht0 (le_of_lt ht1)
          (fun hc => by dsimp at hc; omega) (fun hc => by linarith [hc.2])
        have hidx1 : m + (P.length - 1 - m) = P.length - 1 := by omega
        have hmod : (m + (P.length - 1 - m) + 1) % P.length = 0 := by
          rw [show m + (P.length - 1 - m) + 1 = P.length by omega, Nat.mod_self]
        have hEq : ((1 - (1 - u) * s₂ : ℝ) : ℂ) * P[m + (P.length - 1 - m)]'(by omega) +
            (((1 - u) * s₂ : ℝ) : ℂ) * P[(m + (P.length - 1 - m) + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
            ((1 - (1 - u) * s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (((1 - u) * s₂ : ℝ) : ℂ) * P[0]'(by omega) := by
          have hp1 : P[m + (P.length - 1 - m)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1
          have hp2 : P[(m + (P.length - 1 - m) + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[0]'(by omega) := by congr 1
          rw [hp1, hp2]
        exact h ⟨j, hEq.symm ▸ hj⟩
      have h0e : ((1 - (1 - 0) * s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
          (((1 - 0) * s₂ : ℝ) : ℂ) * P[0]'(by omega) =
          ((1 - s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (s₂ : ℂ) * P[0]'(by omega) := by simp
      have h1e : ((1 - (1 - 1) * s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
          (((1 - 1) * s₂ : ℝ) : ℂ) * P[0]'(by omega) = P[P.length - 1]'(by omega) := by simp
      rw [h0e, h1e, hw_s2] at hconst; exact hconst.symm
    | succ r ihr =>
      have hr := ihr (by omega)
      have hconst := windingSum_const_on_path P₁ (by omega)
        (γ := fun u : ℝ => ((1 - (1 - u) : ℝ) : ℂ) * P[P.length - 1 - (r + 1)]'(by omega) +
          ((1 - u : ℝ) : ℂ) * P[P.length - 1 - r]'(by omega)) (by fun_prop) fun u hu j hj => by
        have h := hpath_avoids ⟨P.length - 1 - (r + 1) - m, by omega⟩ (1 - u) (by linarith [hu.2])
          (by linarith [hu.1]) (fun hc => by dsimp at hc; omega) (fun hc => by dsimp at hc; omega)
        have hidx1 : m + (P.length - 1 - (r + 1) - m) = P.length - 1 - (r + 1) := by omega
        have hmod : (m + (P.length - 1 - (r + 1) - m) + 1) % P.length = P.length - 1 - r := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hEq : ((1 - (1 - u) : ℝ) : ℂ) * P[m + (P.length - 1 - (r + 1) - m)]'(by omega) +
            ((1 - u : ℝ) : ℂ) * P[(m + (P.length - 1 - (r + 1) - m) + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
            ((1 - (1 - u) : ℝ) : ℂ) * P[P.length - 1 - (r + 1)]'(by omega) +
            ((1 - u : ℝ) : ℂ) * P[P.length - 1 - r]'(by omega) := by
          have hp1 : P[m + (P.length - 1 - (r + 1) - m)]'(by omega) = P[P.length - 1 - (r + 1)]'(by omega) := by congr 1
          have hp2 : P[(m + (P.length - 1 - (r + 1) - m) + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[P.length - 1 - r]'(by omega) := by congr 1
          rw [hp1, hp2]
        exact h ⟨j, hEq.symm ▸ hj⟩
      simpa [hr] using hconst.symm
  intro i q hq
  rcases hq with ⟨t, ht0, ht1, rfl⟩
  refine ⟨hpath_avoids i t (le_of_lt ht0) (le_of_lt ht1) (fun hc => by linarith [hc.2]) (fun hc => by linarith [hc.2]), ?_⟩
  by_cases hlast : m + i.val + 1 = P.length
  · have hconst := windingSum_const_on_path P₁ (by omega)
      (γ := fun u : ℝ => ((1 - ((1 - u) * s₂ + u * t) : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
        (((1 - u) * s₂ + u * t : ℝ) : ℂ) * P[0]'(by omega)) (by fun_prop) fun u hu j hj => by
      have h0' : 0 < (1 - u) * s₂ + u * t := by
        by_cases hu0 : u = 0
        · subst hu0; linarith
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0); nlinarith [hu.2, hs₂_0, ht0]
      have h1' : (1 - u) * s₂ + u * t < 1 := by
        by_cases hu0 : u = 0
        · subst hu0; linarith
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0); nlinarith [hu.2, hs₂_1, ht1]
      have h := hpath_avoids i ((1 - u) * s₂ + u * t) (le_of_lt h0') (le_of_lt h1')
        (fun hc => by linarith [hc.2]) (fun hc => by linarith [hc.2])
      have hidx1 : m + i.val = P.length - 1 := by omega
      have hmod : (m + i.val + 1) % P.length = 0 := by rw [hlast, Nat.mod_self]
      have hEq : ((1 - ((1 - u) * s₂ + u * t) : ℝ) : ℂ) * P[m + i.val]'(by omega) +
          (((1 - u) * s₂ + u * t : ℝ) : ℂ) * P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
          ((1 - ((1 - u) * s₂ + u * t) : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
          (((1 - u) * s₂ + u * t : ℝ) : ℂ) * P[0]'(by omega) := by
        have hp1 : P[m + i.val]'(by omega) = P[P.length - 1]'(by omega) := by congr 1
        have hp2 : P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[0]'(by omega) := by congr 1
        rw [hp1, hp2]
      exact h ⟨j, hEq.symm ▸ hj⟩
    have hidx1 : m + i.val = P.length - 1 := by omega
    have hmod : (m + i.val + 1) % P.length = 0 := by rw [hlast, Nat.mod_self]
    have hEq1 : ((1 - t : ℝ) : ℂ) * P[m + i.val]'(by omega) +
        (t : ℂ) * P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
        ((1 - t : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (t : ℂ) * P[0]'(by omega) := by
      have hp1 : P[m + i.val]'(by omega) = P[P.length - 1]'(by omega) := by congr 1
      have hp2 : P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[0]'(by omega) := by congr 1
      rw [hp1, hp2]
    have h0e : ((1 - ((1 - 0) * s₂ + 0 * t) : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
        (((1 - 0) * s₂ + 0 * t : ℝ) : ℂ) * P[0]'(by omega) =
        ((1 - s₂ : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (s₂ : ℂ) * P[0]'(by omega) := by simp
    have h1e : ((1 - ((1 - 1) * s₂ + 1 * t) : ℝ) : ℂ) * P[P.length - 1]'(by omega) +
        (((1 - 1) * s₂ + 1 * t : ℝ) : ℂ) * P[0]'(by omega) =
        ((1 - t : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (t : ℂ) * P[0]'(by omega) := by simp
    rw [h0e, h1e, hw_s2] at hconst
    rw [hEq1]; exact hconst.symm
  · -- Connect `P[m + i + 1]` (`m + 1 ≤ m + i + 1 ≤ P.length - 1`) to `t`-point on `(P[m+i], P[m+i+1])`!
    have hvi' := hvert_zero (P.length - 1 - (m + i.val + 1)) (by omega)
    have hidx_eq : P.length - 1 - (P.length - 1 - (m + i.val + 1)) = m + i.val + 1 := by omega
    have hmod : (m + i.val + 1) % P.length = m + i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hvi : windingSum P₁ (P[m + i.val + 1]'(by omega)) = 0 := by
      have hp : P[P.length - 1 - (P.length - 1 - (m + i.val + 1))]'(by omega) = P[m + i.val + 1]'(by omega) := by
        congr 1
      rwa [hp] at hvi'
    have hconst := windingSum_const_on_path P₁ (by omega)
      (γ := fun u : ℝ => ((1 - ((1 - u) + u * t) : ℝ) : ℂ) * P[m + i.val]'(by omega) +
        (((1 - u) + u * t : ℝ) : ℂ) * P[m + i.val + 1]'(by omega)) (by fun_prop) fun u hu j hj => by
      have h0' : 0 < (1 - u) + u * t := by nlinarith [hu.1, hu.2]
      have h1' : (1 - u) + u * t ≤ 1 := by nlinarith [hu.1, hu.2]
      have h := hpath_avoids i ((1 - u) + u * t) (le_of_lt h0') h1'
        (fun hc => by linarith [hc.2]) (fun hc => hlast hc.1)
      have hp2 : P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[m + i.val + 1]'(by omega) := by congr 1
      exact h ⟨j, by rwa [hp2]⟩
    have hEq1 : ((1 - t : ℝ) : ℂ) * P[m + i.val]'(by omega) +
        (t : ℂ) * P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
        ((1 - t : ℝ) : ℂ) * P[m + i.val]'(by omega) + (t : ℂ) * P[m + i.val + 1]'(by omega) := by
      simp [hmod]
    rw [hEq1]; simpa [hvi] using hconst.symm

set_option maxHeartbeats 600000 in
private lemma chord_split_not_both {P : List ℂ} (hsimp : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (hmax : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega)))
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 2 ≤ P.length)
    (hchord_disj_vert : ∀ j : Fin P.length, P[j.val] ∉ openSeg (P[0]'(by omega)) (P[m]'(by omega)))
    (hchord_disj_edge : ∀ i : Fin P.length,
      Disjoint (openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))))
               (openSeg (P[0]'(by omega)) (P[m]'(by omega))))
    (hP1_CCW : IsLexMaxCCW (P.take (m + 1)))
    (hP2_CCW : IsLexMaxCCW (P[0]'(by omega) :: P.drop m))
    (htrace12 : ∀ w : ℂ, w ∉ polyTrace P → w ∉ closedSeg (P[0]'(by omega)) (P[m]'(by omega)) →
      w ∉ polyTrace (P.take (m + 1)) ∧ w ∉ polyTrace (P[0]'(by omega) :: P.drop m))
    (hP1_ext_P2 : ∀ i : Fin m, ∀ q ∈ openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))),
      q ∉ polyTrace (P[0]'(by omega) :: P.drop m) ∧ windingSum (P[0]'(by omega) :: P.drop m) q = 0)
    (hP2_ext_P1 : ∀ i : Fin (P.length - m),
      ∀ q ∈ openSeg (P[m + i.val]'(by have := i.isLt; omega))
        (P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))),
        q ∉ polyTrace (P.take (m + 1)) ∧ windingSum (P.take (m + 1)) q = 0) :
    ∀ w : ℂ, w ∉ polyTrace P → w ∉ closedSeg (P[0]'(by omega)) (P[m]'(by omega)) →
      ¬ (windingSum (P.take (m + 1)) w = 2 * Real.pi ∧ windingSum (P[0]'(by omega) :: P.drop m) w = 2 * Real.pi) := by
  let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
  let P₁ : List ℂ := P.take (m + 1)
  let P₂ : List ℂ := P[0]'(by omega) :: P.drop m
  have hlen1 : P₁.length = m + 1 := by simp [P₁]; omega
  have hlen2 : P₂.length = P.length - m + 1 := by simp [P₂]
  have hopen_symm : ∀ a b : ℂ, openSeg a b = openSeg b a := fun a b => by
    ext q; simp only [openSeg, Set.mem_ofPred_eq]; constructor <;>
      (rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩)
  have hP2_get : ∀ j : Fin P₂.length,
      P₂[j.val] = if j.val = 0 then P[0]'(by omega) else P[m + j.val - 1]'(by have := j.isLt; omega) := by
    intro j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, P₂, List.getElem_cons_zero]
    · simp only [hj0, ↓reduceIte]
      have hj1 : j.val = (j.val - 1) + 1 := by omega
      have hjLt := j.isLt
      have hget : P₂[j.val] = P₂[(j.val - 1) + 1]'(by omega) := by congr 1
      rw [hget]; simp only [P₂, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  intro w hwP hwc ⟨hw1, hw2⟩
  obtain ⟨hw1_not, hw2_not⟩ := htrace12 w hwP hwc
  -- Choose a direction `u = exp(i φ)` whose ray `w + s * u` (`s ≥ 0`) misses ALL vertices of `P`!
  let badAngles : Finset ℝ := Finset.univ.image (fun i : Fin P.length => posAngle (P[i.val] - w))
  have hex_φ : ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ φ ∉ badAngles := by
    have hinf : (Set.Ico (0 : ℝ) (2 * Real.pi)).Infinite :=
      Set.Ico_infinite (by positivity)
    obtain ⟨φ, hφIco, hφnot⟩ := (hinf.diff badAngles.finite_toSet).nonempty
    exact ⟨φ, hφIco.1, hφIco.2, hφnot⟩
  rcases hex_φ with ⟨φ, hφ0, hφ2, hφnot⟩
  let dir : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hdir_norm : ‖dir‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  let ray : ℝ → ℂ := fun s => w + (s : ℂ) * dir
  have hray_miss_vert : ∀ s : ℝ, 0 ≤ s → ∀ i : Fin P.length, ray s ≠ P[i.val] := by
    intro s hs i heq
    by_cases hs0 : s = 0
    · rw [hs0] at heq; simp only [ray, Complex.ofReal_zero, zero_mul, add_zero] at heq
      exact hwP ⟨i, ⟨0, le_refl 0, zero_le_one, by simp [heq]⟩⟩
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hsub : P[i.val] - w = (s : ℂ) * dir := by linear_combination -heq
      have hpa : posAngle (P[i.val] - w) = φ := by
        rw [hsub]; unfold posAngle; rw [Complex.arg_real_mul _ hs_pos]
        by_cases hle : φ ≤ Real.pi
        · have : Complex.arg dir = φ := by
            simp only [dir, Complex.exp_mul_I]
            exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hle⟩
          rw [this, if_pos hφ0]
        · have : Complex.arg dir = φ - 2 * Real.pi := by
            have h1 : dir = Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
              simp only [dir]
              rw [show (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                    (φ : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
                  Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
            rw [h1, Complex.exp_mul_I]
            exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
          rw [this, if_neg (by linarith)]; ring
      exact hφnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hpa⟩)
  -- Take first hit `s* = sInf {s ≥ 0 | ray s ∈ polyTrace P₁ ∪ polyTrace P₂}`!
  let Hit : Set ℝ := {s | 0 ≤ s ∧ (ray s ∈ polyTrace P₁ ∨ ray s ∈ polyTrace P₂)}
  have hHit_closed : IsClosed Hit :=
    (isClosed_le continuous_const continuous_id).inter
      (((isClosed_polyTrace P₁).union (isClosed_polyTrace P₂)).preimage (by unfold ray; fun_prop))
  have hHit_bdd : BddBelow Hit := ⟨0, fun s hs => hs.1⟩
  have hHit_ne : Hit.Nonempty := by
    let R : ℝ := (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin P.length => ‖P[i.val]‖)) + 1
    have hP1in : ∀ p ∈ P₁, ‖p - 0‖ < R := by
      intro p hp
      have hpP : p ∈ P := List.mem_of_mem_take hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpP
      rw [sub_zero]
      have hle : ‖P[k]‖ ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin P.length => ‖P[i.val]‖) := Finset.le_sup' (f := fun i : Fin P.length => ‖P[i.val]‖) (Finset.mem_univ (⟨k, hk⟩ : Fin P.length))
      simp only [R]; linarith
    have hR_pos : 0 < R := by
      have h0 : (0 : ℝ) ≤ ‖P[0]'(by omega)‖ := norm_nonneg (P[0]'(by omega))
      have hle : ‖P[0]'(by omega)‖ ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin P.length => ‖P[i.val]‖) := Finset.le_sup' (f := fun i : Fin P.length => ‖P[i.val]‖) (Finset.mem_univ (⟨0, by omega⟩ : Fin P.length))
      simp only [R]; linarith
    let M : ℝ := R + ‖w‖ + 1
    have hM_pos : 0 < M := by positivity
    have hout : R ≤ ‖ray M - 0‖ := by
      rw [sub_zero]
      have h1 : ‖(M : ℂ) * dir‖ - ‖w‖ ≤ ‖w + (M : ℂ) * dir‖ := by
        have := norm_sub_le (w + (M : ℂ) * dir) w
        have hsub : w + (M : ℂ) * dir - w = (M : ℂ) * dir := by ring
        rw [hsub] at this; linarith
      have h2 : ‖(M : ℂ) * dir‖ = M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, hdir_norm, mul_one]
      simp only [ray, M] at h1 h2 ⊢; linarith
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hconst := windingSum_const_on_path P₁ (by omega)
      (γ := fun u : ℝ => ray (u * M)) (by unfold ray; fun_prop) fun u hu j hj => by
        have hmem : u * M ∈ Hit := ⟨mul_nonneg hu.1 (le_of_lt hM_pos), Or.inl ⟨j, hj⟩⟩
        rw [hempty] at hmem; exact hmem
    have h0 : ray (0 * M) = w := by simp [ray]
    have h1 : ray (1 * M) = ray M := by simp
    rw [h0, h1, hw1, windingSum_eq_zero_of_outside_disk P₁ (by omega) hP1in hout] at hconst
    linarith [Real.pi_pos]
  let s_star : ℝ := sInf Hit
  have hs_mem : s_star ∈ Hit := hHit_closed.csInf_mem hHit_ne hHit_bdd
  have hs_pos : 0 < s_star := lt_of_le_of_ne hs_mem.1 fun h0 => by
    have hw_hit : w ∈ polyTrace P₁ ∨ w ∈ polyTrace P₂ := by simpa [ray, ← h0] using hs_mem.2
    exact hw_hit.elim hw1_not hw2_not
  -- For ALL `s ∈ [0, s_star)`, `ray s ∉ polyTrace P₁ ∪ polyTrace P₂`, so `W(P₁, ray s) = 2π` AND `W(P₂, ray s) = 2π`!
  have hray_before : ∀ s : ℝ, 0 ≤ s → s < s_star →
      ray s ∉ polyTrace P₁ ∧ ray s ∉ polyTrace P₂ ∧
      windingSum P₁ (ray s) = 2 * Real.pi ∧ windingSum P₂ (ray s) = 2 * Real.pi := by
    intro s hs0 hslt
    have hnot_sub : ∀ u ∈ Set.Icc (0 : ℝ) 1, ray (u * s) ∉ polyTrace P₁ ∧ ray (u * s) ∉ polyTrace P₂ := by
      intro u hu
      have hus_lt : u * s < s_star := lt_of_le_of_lt (mul_le_of_le_one_left hs0 hu.2) hslt
      have hnot_hit : u * s ∉ Hit := fun h => not_lt.mpr (csInf_le hHit_bdd h) hus_lt
      constructor
      · intro h1; exact hnot_hit ⟨mul_nonneg hu.1 hs0, Or.inl h1⟩
      · intro h2; exact hnot_hit ⟨mul_nonneg hu.1 hs0, Or.inr h2⟩
    have h1 := windingSum_const_on_path P₁ (by omega) (γ := fun u : ℝ => ray (u * s))
      (by unfold ray; fun_prop) fun u hu j hj => (hnot_sub u hu).1 ⟨j, hj⟩
    have h2 := windingSum_const_on_path P₂ (by omega) (γ := fun u : ℝ => ray (u * s))
      (by unfold ray; fun_prop) fun u hu j hj => (hnot_sub u hu).2 ⟨j, hj⟩
    have h0' : ray (0 * s) = w := by simp [ray]
    have h1' : ray (1 * s) = ray s := by simp
    rw [h0', h1', hw1] at h1
    rw [h0', h1', hw2] at h2
    exact ⟨by simpa using (hnot_sub 1 ⟨zero_le_one, le_refl 1⟩).1, by simpa using (hnot_sub 1 ⟨zero_le_one, le_refl 1⟩).2, h1.symm, h2.symm⟩
  -- Since `ray s_star` misses all vertices of `P`, it lies on an OPEN edge of `P` or `openSeg (v 0) (P[m])`!
  have hhit_open : (∃ i : Fin m, ray s_star ∈ openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))) ∨
      (∃ i : Fin (P.length - m), ray s_star ∈ openSeg (P[m + i.val]'(by omega))
        (P[(m + i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))) ∨
      ray s_star ∈ openSeg (v 0) (P[m]'(by omega)) := by
    have hcl_to_open : ∀ (a b : ℂ), (∃ ia : Fin P.length, a = P[ia.val]) →
        (∃ ib : Fin P.length, b = P[ib.val]) → ray s_star ∈ closedSeg a b → ray s_star ∈ openSeg a b := by
      rintro a b ⟨ia, rfl⟩ ⟨ib, rfl⟩ ⟨t, ht0, ht1, ht⟩
      have ht0' : t ≠ 0 := fun h => by
        rw [h] at ht; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at ht
        exact hray_miss_vert s_star hs_mem.1 ia ht
      have ht1' : t ≠ 1 := fun h => by
        rw [h] at ht; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at ht
        exact hray_miss_vert s_star hs_mem.1 ib ht
      exact ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', ht⟩
    rcases hs_mem.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · by_cases him : i.val < m
      · have h1 : P₁[i.val] = P[i.val]'(by omega) := List.getElem_take
        have h2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (i.val + 1) % P₁.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), show (i.val + 1) % P.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        rw [h1, h2] at hi
        exact Or.inl ⟨⟨i.val, him⟩, hcl_to_open _ _ ⟨⟨i.val, by omega⟩, rfl⟩
          ⟨⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩, rfl⟩ hi⟩
      · have hieq : i.val = m := by omega
        have h1 : P₁[i.val] = P[m]'(by omega) := by simp only [hieq]; exact List.getElem_take
        have h2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
          simp only [P₁, show (i.val + 1) % P₁.length = 0 by rw [hieq, hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
        rw [h1, h2] at hi
        right; right
        rw [hopen_symm]
        exact hcl_to_open _ _ ⟨⟨m, by omega⟩, rfl⟩ ⟨⟨0, by omega⟩, rfl⟩ hi
    · by_cases hi0 : i.val = 0
      · have h1 : P₂[i.val] = v 0 := by simp [hi0, P₂, v]
        have h2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) = P[m]'(by omega) := by
          simp only [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < P₂.length by omega), P₂, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
        rw [h1, h2] at hi
        exact Or.inr (Or.inr (hcl_to_open _ _ ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨m, by omega⟩, rfl⟩ hi))
      · have h1 : P₂[i.val] = P[m + i.val - 1]'(by omega) := by rw [hP2_get i, if_neg hi0]
        have h2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
            P[(m + i.val - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          by_cases hlast : i.val + 1 < P₂.length
          · have hiLt := i.isLt
            have hmod_r : (m + i.val - 1 + 1) % P.length = m + i.val := by
              rw [show m + i.val - 1 + 1 = m + i.val by omega, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.mod_eq_of_lt hlast, hP2_get ⟨i.val + 1, hlast⟩, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hmod_r]
            congr 1
          · simp only [show (i.val + 1) % P₂.length = 0 by rw [show i.val + 1 = P₂.length by omega, Nat.mod_self], show (m + i.val - 1 + 1) % P.length = 0 by rw [show m + i.val - 1 + 1 = P.length by omega, Nat.mod_self]]
            rfl
        rw [h1, h2] at hi
        exact Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, by
          have hidx1 : m + (i.val - 1) = m + i.val - 1 := by omega
          simpa only [hidx1] using hcl_to_open _ _ ⟨⟨m + i.val - 1, by omega⟩, rfl⟩
            ⟨⟨(m + i.val - 1 + 1) % P.length, Nat.mod_lt _ (by omega)⟩, rfl⟩ hi⟩)
  rcases hhit_open with ⟨i, hi⟩ | ⟨i, hi⟩ | hchord_hit
  · -- Hits open edge of `P₁ \ {chord}` -> `windingSum P₂ (ray s_star) = 0`, contradicting `2π`!
    obtain ⟨hnot2, hzero2⟩ := hP1_ext_P2 i (ray s_star) hi
    obtain ⟨δ, hδ_pos, hball⟩ := windingSum_eq_on_ball (P := P₂) (by omega) hnot2
    let s' : ℝ := max 0 (s_star - δ / 2)
    have hs'_lt : s' < s_star := max_lt hs_pos (by linarith)
    have hdist : ‖ray s' - ray s_star‖ < δ := by
      have hsub : ray s' - ray s_star = ((s' - s_star : ℝ) : ℂ) * dir := by simp only [ray]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hdir_norm, mul_one,
          abs_of_neg (by linarith)]
      have : s_star - δ / 2 ≤ s' := le_max_right _ _
      linarith
    have heq := (hball (ray s') hdist).2
    have h2pi := (hray_before s' (le_max_left _ _) hs'_lt).2.2.2
    linarith [Real.pi_pos]
  · -- Hits open edge of `P₂ \ {chord}` -> `windingSum P₁ (ray s_star) = 0`, contradicting `2π`!
    obtain ⟨hnot1, hzero1⟩ := hP2_ext_P1 i (ray s_star) hi
    obtain ⟨δ, hδ_pos, hball⟩ := windingSum_eq_on_ball (P := P₁) (by omega) hnot1
    let s' : ℝ := max 0 (s_star - δ / 2)
    have hs'_lt : s' < s_star := max_lt hs_pos (by linarith)
    have hdist : ‖ray s' - ray s_star‖ < δ := by
      have hsub : ray s' - ray s_star = ((s' - s_star : ℝ) : ℂ) * dir := by simp only [ray]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hdir_norm, mul_one,
          abs_of_neg (by linarith)]
      have : s_star - δ / 2 ≤ s' := le_max_right _ _
      linarith
    have heq := (hball (ray s') hdist).2
    have h2pi := (hray_before s' (le_max_left _ _) hs'_lt).2.2.1
    linarith [Real.pi_pos]
  · -- Hits `openSeg (v 0) (P[m])`!
    -- Connect `ray s'` (just before `s_star`) parallel to `(v 0, P[m])` back to `v 0`'s exterior sector of `P₁` or `P₂`!
    rcases hchord_hit with ⟨t_hit, ht_hit0, ht_hit1, hhit_eq⟩
    obtain ⟨δ₀_1, hδ₀_1_pos, hsec1⟩ := windingSum_exterior_sector_lexMax hP1_CCW
    obtain ⟨δ₀_2, hδ₀_2_pos, hsec2⟩ := windingSum_exterior_sector_lexMax hP2_CCW
    have hnorm_m_pos : 0 < ‖P[m]'(by omega) - v 0‖ := norm_pos_iff.mpr fun h => by
      have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp (sub_eq_zero.mp h); omega
    let t_base : ℝ := min (t_hit / 2) (min (δ₀_1 / (4 * ‖P[m]'(by omega) - v 0‖))
      (δ₀_2 / (4 * ‖P[m]'(by omega) - v 0‖)))
    have ht_base_pos : 0 < t_base := lt_min (by linarith) (lt_min (div_pos hδ₀_1_pos (by positivity))
      (div_pos hδ₀_2_pos (by positivity)))
    have ht_base_lt : t_base < t_hit := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    -- The compact sub-segment `K_seg = {v 0 + t (P[m] - v 0) | t ∈ [t_base, t_hit]}` is disjoint from `polyTrace P`!
    let K_seg : Set ℂ := (fun t : ℝ => ((1 - t : ℝ) : ℂ) * v 0 + (t : ℂ) * P[m]'(by omega)) '' Set.Icc t_base t_hit
    have hK_seg_comp : IsCompact K_seg := isCompact_Icc.image (by fun_prop)
    have hK_seg_disj : Disjoint K_seg (polyTrace P) := by
      rw [Set.disjoint_left]
      rintro q ⟨t, ⟨ht1, ht2⟩, rfl⟩ ⟨j, hj⟩
      have hq_c : ((1 - t : ℝ) : ℂ) * v 0 + (t : ℂ) * P[m]'(by omega) ∈ openSeg (v 0) (P[m]'(by omega)) :=
        ⟨t, lt_of_lt_of_le ht_base_pos ht1, lt_of_le_of_lt ht2 ht_hit1, rfl⟩
      rcases hj with ⟨r, hr0, hr1, hr⟩
      by_cases hr0' : r = 0
      · rw [hr0'] at hr; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hr
        exact hchord_disj_vert j (hr ▸ hq_c)
      · by_cases hr1' : r = 1
        · rw [hr1'] at hr; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hr
          exact hchord_disj_vert ⟨(j.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ (hr ▸ hq_c)
        · exact Set.disjoint_left.mp (hchord_disj_edge j)
            ⟨r, lt_of_le_of_ne hr0 (Ne.symm hr0'), lt_of_le_of_ne hr1 hr1', hr⟩ hq_c
    -- Compact disjoint from closed -> uniform radius `ρ > 0` separating `K_seg` from `polyTrace P`!
    have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ K_seg, ∀ p : ℂ, ‖p - q‖ < ρ → p ∉ polyTrace P := by
      have hopen : IsOpen (polyTrace P)ᶜ := (isClosed_polyTrace P).isOpen_compl
      have hsub : K_seg ⊆ (polyTrace P)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hK_seg_disj
      -- Cover `K_seg` by half-radius balls!
      have hball_ex : ∀ q ∈ K_seg, ∃ r : ℝ, 0 < r ∧ Metric.ball q (2 * r) ⊆ (polyTrace P)ᶜ := by
        intro q hq
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen q (hsub hq)
        exact ⟨r / 2, by linarith, by simpa [show 2 * (r / 2) = r by ring] using hr_sub⟩
      choose r_fn hr_pos hr_sub using hball_ex
      obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hK_seg_comp.elim_finite_subcover_image
        (c := fun q => if hq : q ∈ K_seg then Metric.ball q (r_fn q hq) else ∅)
        (fun q hq => by simp only [hq, ↓reduceDIte]; exact Metric.isOpen_ball)
        (fun q hq => Set.mem_biUnion hq (by simp only [hq, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos q hq)))
      let Sf : Finset ℂ := hS_fin.toFinset
      have hSf_sub : ∀ c ∈ Sf, c ∈ K_seg := fun c hc => hS_sub (hS_fin.mem_toFinset.mp hc)
      have hSf_ne : Sf.Nonempty := by
        have hq0 : ((1 - t_base : ℝ) : ℂ) * v 0 + (t_base : ℂ) * P[m]'(by omega) ∈ K_seg :=
          ⟨t_base, ⟨le_refl _, le_of_lt ht_base_lt⟩, rfl⟩
        have hcov := hS_cov hq0
        simp only [Set.mem_iUnion] at hcov
        rcases hcov with ⟨c, hcS, _⟩
        exact ⟨c, hS_fin.mem_toFinset.mpr hcS⟩
      let ρ := Sf.attach.inf' (Finset.attach_nonempty_iff.mpr hSf_ne)
        (fun x => r_fn x.1 (hSf_sub x.1 x.2))
      have hρ_pos : 0 < ρ := by
        rw [Finset.lt_inf'_iff]; intro x _; exact hr_pos x.1 (hSf_sub x.1 x.2)
      refine ⟨ρ, hρ_pos, fun q hq p hp => ?_⟩
      have hq_cov := hS_cov hq
      simp only [Set.mem_iUnion] at hq_cov
      rcases hq_cov with ⟨c, hcS, hqc⟩
      have hcSf : c ∈ Sf := hS_fin.mem_toFinset.mpr hcS
      simp only [hSf_sub c hcSf, ↓reduceDIte] at hqc
      have hρ_le : ρ ≤ r_fn c (hSf_sub c hcSf) :=
        Finset.inf'_le (f := fun x : {x // x ∈ Sf} => r_fn x.1 (hSf_sub x.1 x.2)) (Finset.mem_attach Sf ⟨c, hcSf⟩)
      have hpc : p ∈ Metric.ball c (2 * r_fn c (hSf_sub c hcSf)) := by
        rw [Metric.mem_ball, dist_eq_norm] at hqc ⊢
        have htri : ‖p - c‖ ≤ ‖p - q‖ + ‖q - c‖ := by
          have : p - c = (p - q) + (q - c) := by ring
          rw [this]; exact norm_add_le _ _
        linarith
      exact hr_sub c (hSf_sub c hcSf) hpc
    rcases hρ_ex with ⟨ρ, hρ_pos, hρ_avoid⟩
    -- Pick `s' ∈ [0, s_star)` close enough to `s_star` that `‖ray s' - ray s_star‖ < ρ'`!
    let ρ' : ℝ := min ρ (min (min (t_base * ‖P[m]'(by omega) - v 0‖ / 2)
        ((1 - t_hit) * ‖P[m]'(by omega) - v 0‖ / 2))
      (min (δ₀_1 / 4) (δ₀_2 / 4)))
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos (lt_min (lt_min (by positivity)
      (div_pos (mul_pos (by linarith) hnorm_m_pos) two_pos)) (lt_min (by linarith) (by linarith)))
    let s' : ℝ := max 0 (s_star - ρ' / 2)
    have hs'_lt : s' < s_star := max_lt hs_pos (by linarith)
    have hδ_vec : ‖ray s' - ray s_star‖ < ρ' := by
      have hsub : ray s' - ray s_star = ((s' - s_star : ℝ) : ℂ) * dir := by simp only [ray]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hdir_norm, mul_one,
          abs_of_neg (by linarith)]
      have : s_star - ρ' / 2 ≤ s' := le_max_right _ _
      linarith
    let Δ : ℂ := ray s' - ray s_star
    have hΔ_lt_ρ : ‖Δ‖ < ρ := lt_of_lt_of_le hδ_vec (min_le_left _ _)
    -- Since `ray s' ∉ closedSeg (v 0) (P[m])` and `ray s' = ray s_star + Δ` with `‖Δ‖ < min(t_base, 1 - t_hit) * ‖P[m] - v 0‖ / 2`,
    -- `cross2 (P[m] - v 0) Δ ≠ 0`!
    have hcr_ne : cross2 (P[m]'(by omega) - v 0) Δ ≠ 0 := by
      intro hcr0
      -- Then `Δ` is parallel to `P[m] - v 0`, so `ray s' = ray s_star + Δ` lies on `closedSeg (v 0) (P[m])`!
      have hnot1 := (hray_before s' (le_max_left _ _) hs'_lt).1
      -- Show `ray s' ∈ closedSeg (v 0) (P[m]) ⊆ polyTrace P₁`!
      let d := P[m]'(by omega) - v 0
      have hd_nsq : 0 < d.re ^ 2 + d.im ^ 2 := by
        have := Complex.normSq_pos.mpr (norm_pos_iff.mp hnorm_m_pos)
        rw [Complex.normSq_apply] at this; linarith
      let lam : ℝ := (Δ.re * d.re + Δ.im * d.im) / (d.re ^ 2 + d.im ^ 2)
      have hΔ_eq : Δ = (lam : ℂ) * d := by
        apply Complex.ext
        · have hcr' : d.re * Δ.im = d.im * Δ.re := by simp only [cross2, d] at hcr0 ⊢; linarith
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, lam]
          field_simp [ne_of_gt hd_nsq]; linear_combination -d.im * hcr'
        · have hcr' : d.re * Δ.im = d.im * Δ.re := by simp only [cross2, d] at hcr0 ⊢; linarith
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, lam]
          field_simp [ne_of_gt hd_nsq]; linear_combination d.re * hcr'
      have hlam_bd1 : |lam| < t_base / 2 := by
        have h1 : |lam| * ‖d‖ = ‖Δ‖ := by
          rw [hΔ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : ‖Δ‖ < t_base * ‖d‖ / 2 := lt_of_lt_of_le hδ_vec
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
        nlinarith
      have hlam_bd2 : |lam| < (1 - t_hit) / 2 := by
        have h1 : |lam| * ‖d‖ = ‖Δ‖ := by
          rw [hΔ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : ‖Δ‖ < (1 - t_hit) * ‖d‖ / 2 := lt_of_lt_of_le hδ_vec
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
        nlinarith
      have hmem_c : ray s' ∈ closedSeg (P[m]'(by omega)) (v 0) := by
        refine ⟨1 - (t_hit + lam), by linarith [(abs_lt.mp hlam_bd2).2],
          by linarith [(abs_lt.mp hlam_bd1).1, ht_base_lt], ?_⟩
        have : ray s' = ray s_star + Δ := by simp [Δ]
        rw [this, hhit_eq, hΔ_eq]; simp only [d]; push_cast; ring
      exact hnot1 ⟨⟨m, by omega⟩, by
        have h1 : P₁[m]'(by omega) = P[m]'(by omega) := List.getElem_take
        have h2 : P₁[(m + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
          simp only [P₁, show (m + 1) % P₁.length = 0 by rw [hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
        rwa [h1, h2]⟩
    -- Slide `ray s' = ray s_star + Δ` parallel to `(v 0, P[m])` down to `q_base = v 0 + t_base * (P[m] - v 0) + Δ`!
    let slide : ℝ → ℂ := fun u =>
      (((1 - ((1 - u) * t_hit + u * t_base) : ℝ) : ℂ) * v 0 +
        (((1 - u) * t_hit + u * t_base : ℝ) : ℂ) * P[m]'(by omega)) + Δ
    have hslide_avoids : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        slide u ∉ polyTrace P₁ ∧ slide u ∉ polyTrace P₂ := by
      intro u hu
      apply htrace12
      · refine hρ_avoid _ ⟨(1 - u) * t_hit + u * t_base,
          ⟨by nlinarith [hu.1, hu.2, ht_base_lt], by nlinarith [hu.1, hu.2, ht_base_lt]⟩, rfl⟩ _ ?_
        simpa [slide] using hΔ_lt_ρ
      · rintro ⟨r, _, _, hr⟩
        have hcr_s : cross2 (P[m]'(by omega) - v 0) (slide u - v 0) = cross2 (P[m]'(by omega) - v 0) Δ := by
          have : slide u - v 0 = (((1 - u) * t_hit + u * t_base : ℝ) : ℂ) * (P[m]'(by omega) - v 0) + Δ := by
            simp only [slide]; push_cast; ring
          rw [this]; simp [cross2]; ring
        have hcr_r : cross2 (P[m]'(by omega) - v 0) (slide u - v 0) = 0 := by
          have : slide u - v 0 = (r : ℂ) * (P[m]'(by omega) - v 0) := by rw [hr]; simp only [v, Matrix.cons_val_zero]; push_cast; ring
          rw [this]; simp [cross2]; ring
        exact hcr_ne (by linarith)
    have hslide0 : slide 0 = ray s' := by
      simp only [slide, sub_zero, one_mul, zero_mul, add_zero, ← hhit_eq, Δ]; ring
    let q_base := slide 1
    have hq_dist : ‖q_base - v 0‖ < min δ₀_1 δ₀_2 := by
      have hsub : q_base - v 0 = (t_base : ℂ) * (P[m]'(by omega) - v 0) + Δ := by
        simp only [q_base, slide]; push_cast; ring
      rw [hsub]
      have h1 := norm_add_le ((t_base : ℂ) * (P[m]'(by omega) - v 0)) Δ
      have h2 : ‖(t_base : ℂ) * (P[m]'(by omega) - v 0)‖ = t_base * ‖P[m]'(by omega) - v 0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_base_pos]
      have htb1 : t_base * ‖P[m]'(by omega) - v 0‖ ≤ δ₀_1 / 4 := by
        have : t_base ≤ δ₀_1 / (4 * ‖P[m]'(by omega) - v 0‖) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        calc t_base * ‖P[m]'(by omega) - v 0‖
            ≤ (δ₀_1 / (4 * ‖P[m]'(by omega) - v 0‖)) * ‖P[m]'(by omega) - v 0‖ :=
              mul_le_mul_of_nonneg_right this (le_of_lt hnorm_m_pos)
          _ = δ₀_1 / 4 := by field_simp [ne_of_gt hnorm_m_pos]
      have htb2 : t_base * ‖P[m]'(by omega) - v 0‖ ≤ δ₀_2 / 4 := by
        have : t_base ≤ δ₀_2 / (4 * ‖P[m]'(by omega) - v 0‖) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        calc t_base * ‖P[m]'(by omega) - v 0‖
            ≤ (δ₀_2 / (4 * ‖P[m]'(by omega) - v 0‖)) * ‖P[m]'(by omega) - v 0‖ :=
              mul_le_mul_of_nonneg_right this (le_of_lt hnorm_m_pos)
          _ = δ₀_2 / 4 := by field_simp [ne_of_gt hnorm_m_pos]
      have hΔ1 : ‖Δ‖ < δ₀_1 / 4 := lt_of_lt_of_le hδ_vec
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hΔ2 : ‖Δ‖ < δ₀_2 / 4 := lt_of_lt_of_le hδ_vec
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      exact lt_min (by linarith) (by linarith)
    have hq_norm_pos : 0 < ‖q_base - v 0‖ := by
      have hcr_q : cross2 (P[m]'(by omega) - v 0) (q_base - v 0) = cross2 (P[m]'(by omega) - v 0) Δ := by
        have : q_base - v 0 = (t_base : ℂ) * (P[m]'(by omega) - v 0) + Δ := by
          simp only [q_base, slide]; push_cast; ring
        rw [this]; simp [cross2]; ring
      exact norm_pos_iff.mpr fun h => hcr_ne (by rw [← hcr_q, h]; simp [cross2])
    -- `q_base = v 0 + r * exp(i * θ)` with `0 < r < min δ₀_1 δ₀_2`!
    -- Check which side of `(v 0, P[m])` `q_base` lies on:
    -- If `cross2 (P[m] - v 0) Δ < 0`, then `θ ∈ [0, α_m)` -> `windingSum P₂ q_base = 0`!
    -- If `cross2 (P[m] - v 0) Δ > 0`, then `θ ∈ (α_m, 2π]` -> `windingSum P₁ q_base = 0`!
    have hq_exp : q_base = v 0 + ((‖q_base - v 0‖ : ℝ) : ℂ) *
        Complex.exp ((posAngle (q_base - v 0) : ℂ) * Complex.I) := by
      have h1 : Complex.exp ((posAngle (q_base - v 0) : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg (q_base - v 0) : ℂ) * Complex.I) := by
        unfold posAngle; split_ifs
        · rfl
        · rw [show (((Complex.arg (q_base - v 0) + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                (Complex.arg (q_base - v 0) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
                push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [h1, Complex.norm_mul_exp_arg_mul_I]; ring
    -- Note `‖Δ‖ < t_base * ‖P[m] - v 0‖ / 2`, so `q_base - v 0 = t_base*(P[m] - v 0) + Δ` lies in the
    -- `< π/2` cone around `P[m] - v 0` -> `Re((q_base - v 0) / (P[m] - v 0)) > 0`!
    -- Hence `posAngle (q_base - v 0)` is within `π/2` of `α_m ∈ (π/2, 3π/2]`, so `posAngle (q_base - v 0) ∈ (0, 2π)`
    -- AND `sign(posAngle (q_base - v 0) - α_m) = sign(cross2 (P[m] - v 0) Δ)`!
    have hdot_pos : 0 < ((q_base - v 0) / (P[m]'(by omega) - v 0)).re := by
      have hdiv : (q_base - v 0) / (P[m]'(by omega) - v 0) =
          (t_base : ℂ) + Δ / (P[m]'(by omega) - v 0) := by
        have hsub : q_base - v 0 = (t_base : ℂ) * (P[m]'(by omega) - v 0) + Δ := by
          simp only [q_base, slide]; push_cast; ring
        rw [hsub, add_div, mul_div_cancel_right₀ _ (norm_pos_iff.mp hnorm_m_pos)]
      rw [hdiv, Complex.add_re, Complex.ofReal_re]
      have hbd : |((Δ / (P[m]'(by omega) - v 0)).re)| < t_base / 2 := by
        refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
        rw [norm_div, div_lt_iff₀ hnorm_m_pos]
        have hlt := lt_of_lt_of_le hδ_vec (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))); change ‖Δ‖ < t_base * ‖P[m]'(by omega) - v 0‖ / 2 at hlt; linarith
      linarith [(abs_lt.mp hbd).1]
    have hlexm : lexLt (P[m]'(by omega) - v 0) 0 := by
      rcases hmax ⟨m, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
      · exact Or.inl (by simp [v]; linarith)
      · exact Or.inr ⟨by simp [v, hr], by simp [v]; linarith⟩
    have hαm_mem := posAngle_mem_of_lexLt_zero hlexm
    have hcos_sin : ∀ z : ℂ, z.re = ‖z‖ * Real.cos (posAngle z) ∧ z.im = ‖z‖ * Real.sin (posAngle z) := by
      intro z; by_cases hz : z = 0; · subst hz; simp
      have hc : Real.cos (posAngle z) = Real.cos (Complex.arg z) := by
        unfold posAngle; split_ifs
        · rfl
        · exact Real.cos_add_two_pi _
      have hs : Real.sin (posAngle z) = Real.sin (Complex.arg z) := by
        unfold posAngle; split_ifs
        · rfl
        · exact Real.sin_add_two_pi _
      rw [hc, hs, Complex.cos_arg hz, Complex.sin_arg,
          mul_div_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hz)),
          mul_div_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hz))]
      exact ⟨rfl, rfl⟩
    set θ_q := posAngle (q_base - v 0)
    set α_m := posAngle (P[m]'(by omega) - v 0)
    have hθq_mem : 0 ≤ θ_q ∧ θ_q < 2 * Real.pi := by
      unfold θ_q posAngle
      split_ifs with h
      · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg (q_base - v 0)], by linarith⟩
    -- Compute `cos(θ_q - α_m) > 0` and `sin(θ_q - α_m)` has same sign as `cross2 (P[m] - v 0) Δ`!
    have hcos_pos : 0 < Real.cos (θ_q - α_m) := by
      have hre_div : ((q_base - v 0) / (P[m]'(by omega) - v 0)).re =
          (‖q_base - v 0‖ / ‖P[m]'(by omega) - v 0‖) * Real.cos (θ_q - α_m) := by
        rw [Complex.div_re, (hcos_sin (q_base - v 0)).1, (hcos_sin (q_base - v 0)).2,
            (hcos_sin (P[m]'(by omega) - v 0)).1, (hcos_sin (P[m]'(by omega) - v 0)).2,
            Complex.normSq_eq_norm_sq, Real.cos_sub]
        field_simp [ne_of_gt hnorm_m_pos]; ring
      rw [hre_div] at hdot_pos
      exact (mul_pos_iff_of_pos_left (div_pos hq_norm_pos hnorm_m_pos)).mp hdot_pos
    have hsin_eq : cross2 (P[m]'(by omega) - v 0) Δ =
        ‖P[m]'(by omega) - v 0‖ * ‖q_base - v 0‖ * Real.sin (θ_q - α_m) := by
      have hcr_q : cross2 (P[m]'(by omega) - v 0) (q_base - v 0) = cross2 (P[m]'(by omega) - v 0) Δ := by
        have : q_base - v 0 = (t_base : ℂ) * (P[m]'(by omega) - v 0) + Δ := by
          simp only [q_base, slide]; push_cast; ring
        rw [this]; simp [cross2]; ring
      rw [← hcr_q]; unfold cross2
      rw [(hcos_sin (q_base - v 0)).1, (hcos_sin (q_base - v 0)).2,
          (hcos_sin (P[m]'(by omega) - v 0)).1, (hcos_sin (P[m]'(by omega) - v 0)).2, Real.sin_sub]
      ring
    -- Since `α_m ∈ (π/2, 3π/2]` and `θ_q ∈ [0, 2π)` and `cos(θ_q - α_m) > 0`: `|θ_q - α_m| < π/2`!
    have hdiff_bd : |θ_q - α_m| < Real.pi / 2 := by
      rw [abs_lt]; constructor <;> by_contra hnot <;> push Not at hnot
      · -- `θ_q - α_m ≤ -π/2` and `θ_q - α_m ≥ -3π/2`: so `cos ≤ 0`!
        have hge : -(3 * Real.pi / 2) ≤ θ_q - α_m := by linarith [hθq_mem.1, hαm_mem.2]
        have hcos_le : Real.cos (θ_q - α_m) ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := θ_q - α_m + Real.pi) ⟨by linarith, by linarith⟩
          rw [Real.cos_add_pi] at this; linarith
        linarith
      · -- `π/2 ≤ θ_q - α_m` and `θ_q - α_m < 3π/2`: so `cos ≤ 0`!
        have hle : θ_q - α_m ≤ 3 * Real.pi / 2 := by linarith [hθq_mem.2, hαm_mem.1]
        have hcos_le : Real.cos (θ_q - α_m) ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := θ_q - α_m - Real.pi) ⟨by linarith, by linarith⟩
          rw [Real.cos_sub_pi] at this; linarith
        linarith
    rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
    · -- `cross2 < 0` -> `sin(θ_q - α_m) < 0` -> `θ_q < α_m` -> `windingSum P₂ q_base = 0`!
      have hsin_neg : Real.sin (θ_q - α_m) < 0 := by
        nlinarith [mul_pos hnorm_m_pos hq_norm_pos]
      have hθ_lt : θ_q < α_m := by
        by_contra hge; push Not at hge
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ_q - α_m) (by linarith) (by linarith [(abs_lt.mp hdiff_bd).2, Real.pi_pos])
        linarith
      have hw2_q : windingSum P₂ q_base = 0 := by
        have hP2_0 : P₂[0]'(by omega) = v 0 := rfl
        have hP2_1 : P₂[1]'(by omega) = P[m]'(by omega) := by simp [P₂, List.getElem_drop]
        rw [hq_exp, ← hP2_0]
        exact ((hsec2 ‖q_base - v 0‖ hq_norm_pos (lt_of_lt_of_le hq_dist (min_le_right _ _))).1
          θ_q hθq_mem.1 (by simpa [hP2_0, hP2_1, α_m, v] using hθ_lt)).2
      have hconst2 := windingSum_const_on_path P₂ (by omega) (γ := slide) (by unfold slide; fun_prop)
        fun u hu j hj => (hslide_avoids u hu).2 ⟨j, hj⟩
      have h2pi := (hray_before s' (le_max_left _ _) hs'_lt).2.2.2
      rw [hslide0] at hconst2
      linarith [Real.pi_pos]
    · -- `cross2 > 0` -> `sin(θ_q - α_m) > 0` -> `α_m < θ_q` -> `windingSum P₁ q_base = 0`!
      have hsin_pos : 0 < Real.sin (θ_q - α_m) := by
        nlinarith [mul_pos hnorm_m_pos hq_norm_pos]
      have hθ_gt : α_m < θ_q := by
        by_contra hle; push Not at hle
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := θ_q - α_m) (by linarith) (by linarith [(abs_lt.mp hdiff_bd).1, Real.pi_pos])
        linarith
      have hw1_q : windingSum P₁ q_base = 0 := by
        have hP1_0 : P₁[0]'(by omega) = v 0 := List.getElem_take
        have hP1_last : P₁[P₁.length - 1]'(by omega) = P[m]'(by omega) := by
          simp only [P₁, hlen1, Nat.add_sub_cancel]; exact List.getElem_take
        have hα_eq : posAngle ((P.take (m + 1))[(P.take (m + 1)).length - 1]'(by simp; omega) -
            (P.take (m + 1))[0]'(by simp; omega)) = α_m := by
          change posAngle (P₁[P₁.length - 1]'(by omega) - P₁[0]'(by omega)) = α_m
          rw [hP1_0, hP1_last]
        have hsec_q := ((hsec1 ‖q_base - v 0‖ hq_norm_pos (lt_of_lt_of_le hq_dist (min_le_left _ _))).2
          θ_q (hα_eq.symm ▸ hθ_gt) (le_of_lt hθq_mem.2)).2
        have hq_eq' : (P.take (m + 1))[0]'(by simp; omega) + ((‖q_base - v 0‖ : ℝ) : ℂ) * Complex.exp ((θ_q : ℂ) * Complex.I) = q_base := by
          change P₁[0]'(by omega) + _ = q_base; rw [hP1_0]; exact hq_exp.symm
        rwa [hq_eq'] at hsec_q
      have hconst1 := windingSum_const_on_path P₁ (by omega) (γ := slide) (by unfold slide; fun_prop)
        fun u hu j hj => (hslide_avoids u hu).1 ⟨j, hj⟩
      have h2pi := (hray_before s' (le_max_left _ _) hs'_lt).2.2.1
      rw [hslide0] at hconst1
      linarith [Real.pi_pos]

set_option maxHeartbeats 800000 in
private lemma windingSum_dichotomy_caseB {P : List ℂ} (hsimp : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (hmax : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega)))
    (harea_v : (0 : ℝ) < triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])
    (ih : ∀ m < P.length, ∀ Q : List ℂ, Q.length = m → IsLexMaxCCW Q →
      ∀ w : ℂ, w ∉ polyTrace Q → windingSum Q w = 0 ∨ windingSum Q w = 2 * Real.pi)
    (hinner : (Finset.univ.filter (fun j : Fin P.length =>
      2 ≤ j.val ∧ j.val + 1 < P.length ∧
      P[j.val] ∈ closedTriangle ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])).Nonempty)
    {z : ℂ} (hz : z ∉ polyTrace P) :
    windingSum P z = 0 ∨ windingSum P z = 2 * Real.pi := by
  let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
  let innerIdxs : Finset (Fin P.length) :=
    Finset.univ.filter (fun j : Fin P.length =>
      2 ≤ j.val ∧ j.val + 1 < P.length ∧ P[j.val] ∈ closedTriangle v)
  obtain ⟨m_idx, hm_mem, hm_max⟩ :=
    innerIdxs.exists_max_image (fun j : Fin P.length => cross2 (v 2 - v 1) (P[j.val] - v 1)) hinner
  have hm_props := (Finset.mem_filter.mp hm_mem).2
  let m := m_idx.val
  have hm2 : 2 ≤ m := hm_props.1
  have hmk : m + 2 ≤ P.length := by omega
  have hPm_tri : P[m]'(by omega) ∈ closedTriangle v := hm_props.2.2
  -- `P[m]` does NOT lie on `[v 0, v 1]` or `[v 0, v 2]` (by `IsSimplePolygon P`)!
  have hPm_not_01 : P[m]'(by omega) ∉ closedSeg (v 0) (v 1) := by
    rintro ⟨t, ht0, ht1, ht⟩
    by_cases ht0' : t = 0
    · rw [ht0'] at ht; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at ht
      have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp ht; omega
    · by_cases ht1' : t = 1
      · rw [ht1'] at ht; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at ht
        have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp ht; omega
      · refine hsimp.2.2.2 ⟨0, by omega⟩ m_idx ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'),
          lt_of_le_of_ne ht1 ht1', ?_⟩
        simpa [v, Nat.mod_eq_of_lt (show 1 < P.length by omega)] using ht
  have hPm_not_02 : P[m]'(by omega) ∉ closedSeg (v 0) (v 2) := by
    rintro ⟨t, ht0, ht1, ht⟩
    by_cases ht0' : t = 0
    · rw [ht0'] at ht; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at ht
      have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp ht; omega
    · by_cases ht1' : t = 1
      · rw [ht1'] at ht; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at ht
        have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp ht; omega
      · refine hsimp.2.2.2 ⟨P.length - 1, by omega⟩ m_idx ⟨1 - t, by linarith [lt_of_le_of_ne ht1 ht1'],
          by linarith [lt_of_le_of_ne ht0 (Ne.symm ht0')], ?_⟩
        have hmod : (P.length - 1 + 1) % P.length = 0 := by
          rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hmod] at ht ⊢; rw [ht]; push_cast; ring
  -- Therefore in barycentric coords of `v`, `P[m]` has `b_m > 0`, `c_m > 0`, `0 ≤ a_m < 1`!
  rcases hPm_tri with ⟨a_m, b_m, c_m, ha_m, hb_m, hc_m, habc_m, hPm_bary⟩
  have hb_m_pos : 0 < b_m := lt_of_le_of_ne hb_m fun hb0 => hPm_not_02
    ⟨c_m, hc_m, by linarith, by rw [hPm_bary, ← hb0]; simp [show a_m = 1 - c_m by linarith]⟩
  have hc_m_pos : 0 < c_m := lt_of_le_of_ne hc_m fun hc0 => hPm_not_01
    ⟨b_m, hb_m, by linarith, by rw [hPm_bary, ← hc0]; simp [show a_m = 1 - b_m by linarith]⟩
  have ha_m_lt1 : a_m < 1 := by linarith
  -- Hence `openSeg (v 0) (P[m])` lies STRICTLY inside `{p ∈ closedTriangle v | a_m < bary_0(p)}`!
  have hchord_slice : ∀ p ∈ openSeg (v 0) (P[m]'(by omega)),
      p ∈ closedTriangle v ∧ a_m * (2 * triSignedArea v) < cross2 (v 2 - v 1) (p - v 1) := by
    rintro p ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨(1 - t) + t * a_m, t * b_m, t * c_m, by nlinarith, by positivity, by positivity,
      by nlinarith, by rw [hPm_bary]; push_cast; ring⟩, ?_⟩
    have hL_p : cross2 (v 2 - v 1) (((1 - t : ℝ) : ℂ) * v 0 + (t : ℂ) * P[m] - v 1) =
        ((1 - t) + t * a_m) * (2 * triSignedArea v) := by
      rw [hPm_bary]
      have h1 : a_m = 1 - b_m - c_m := by linarith
      simp only [h1, cross2, triSignedArea, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hD_pos : 0 < 2 * triSignedArea v := by linarith
    have hcoeff : a_m < (1 - t) + t * a_m := by nlinarith [ha_m_lt1, ht0, ht1]
    rw [hL_p]; nlinarith
  -- No vertex of `P` lies in `openSeg (v 0) (P[m])` and no edge of `P` meets `openSeg (v 0) (P[m])`!
  have hno_slice := no_edge_enters_slice hsimp hP4 harea_v ha_m fun j hj2 hjL hjtri => by
    have hj_in : j ∈ innerIdxs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hjL, hjtri⟩
    have hle : cross2 (v 2 - v 1) (P[j.val] - v 1) ≤ cross2 (v 2 - v 1) (P[m]'(by omega) - v 1) := hm_max j hj_in
    have hPm_L : cross2 (v 2 - v 1) (P[m]'(by omega) - v 1) = a_m * (2 * triSignedArea v) := by
      rw [hPm_bary]
      have h1 : a_m = 1 - b_m - c_m := by linarith
      simp only [h1, cross2, triSignedArea, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    change cross2 (v 2 - v 1) (P[j.val] - v 1) ≤ a_m * (2 * triSignedArea v)
    linarith
  have hchord_disj_vert : ∀ j : Fin P.length, P[j.val] ∉ openSeg (v 0) (P[m]'(by omega)) := by
    intro j hj
    obtain ⟨htri, hgt⟩ := hchord_slice P[j.val] hj
    by_cases hj0 : j.val = 0
    · rcases hj with ⟨t, ht0, ht1, ht⟩
      have hne_0m : P[m]'(by omega) - v 0 ≠ 0 := by
        intro hc; have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp (sub_eq_zero.mp hc); omega
      have hEq : (t : ℂ) * (P[m]'(by omega) - v 0) = 0 := by
        have : v 0 = ((1 - t : ℝ) : ℂ) * v 0 + (t : ℂ) * P[m]'(by omega) := by
          have h0e : P[0]'(by omega) = P[j.val] := by congr 1; exact hj0.symm
          change P[0]'(by omega) = _; rw [h0e]; exact ht
        push_cast at this ⊢; linear_combination -this
      have := (mul_eq_zero.mp hEq).resolve_right hne_0m
      linarith [Complex.ofReal_eq_zero.mp this]
    · by_cases hj1 : j.val = 1
      · have hL0 : cross2 (v 2 - v 1) (P[j.val] - v 1) = 0 := by
          simp [hj1, v, cross2]
        nlinarith
      · by_cases hjL : j.val = P.length - 1
        · have hL0 : cross2 (v 2 - v 1) (P[j.val] - v 1) = 0 := by
            simp [hjL, v, cross2]; ring
          nlinarith
        · have hj_in : j ∈ innerIdxs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, htri⟩
          have hle := hm_max j hj_in
          have hPm_L : cross2 (v 2 - v 1) (P[m] - v 1) = a_m * (2 * triSignedArea v) := by
            rw [hPm_bary]
            have h1 : a_m = 1 - b_m - c_m := by linarith
            simp only [h1, cross2, triSignedArea, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            ring
          linarith
  have hchord_disj_edge : ∀ i : Fin P.length,
      Disjoint (openSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))))
               (openSeg (v 0) (P[m]'(by omega))) := by
    intro i
    rw [Set.disjoint_left]
    intro p hp_e hp_c
    -- Check `i = 0` and `i = P.length - 1`: `p ∈ openTriangle v` (since `t > 0, 1-t > 0, b_m > 0, c_m > 0`)!
    have hp_open : p ∈ openTriangle v := by
      rcases hp_c with ⟨t, ht0, ht1, rfl⟩
      exact ⟨(1 - t) + t * a_m, t * b_m, t * c_m, by nlinarith, by positivity, by positivity,
        by nlinarith, by rw [hPm_bary]; push_cast; ring⟩
    by_cases hi0 : i.val = 0
    · rcases hp_e with ⟨s, hs0, hs1, hpe⟩
      rcases hp_open with ⟨a, b, c, ha, hb, hc, habc, hpo⟩
      obtain ⟨_, huniq⟩ := barycentric_unique harea_v p
      have h1 := huniq a b c habc hpo
      have h2 := huniq (1 - s) s 0 (by ring) (by
        simpa [hi0, v, Nat.mod_eq_of_lt (show 1 < P.length by omega)] using hpe)
      linarith [h1.2.2, h2.2.2]
    · by_cases hiL : i.val = P.length - 1
      · rcases hp_e with ⟨s, hs0, hs1, hpe⟩
        rcases hp_open with ⟨a, b, c, ha, hb, hc, habc, hpo⟩
        obtain ⟨_, huniq⟩ := barycentric_unique harea_v p
        have h1 := huniq a b c habc hpo
        have hmod : (P.length - 1 + 1) % P.length = 0 := by
          rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
        have h2 := huniq s 0 (1 - s) (by ring) (by
          have : p = ((1 - s : ℝ) : ℂ) * v 2 + (s : ℂ) * v 0 := by simpa [hiL, v, hmod] using hpe
          rw [this]; simp only [Complex.ofReal_zero, zero_mul, add_zero]; ring)
        linarith [h1.2.1, h2.2.1]
      · obtain ⟨htri, hgt⟩ := hchord_slice p hp_c
        exact absurd (hno_slice i hi0 hiL p hp_e htri) (not_le.mpr hgt)
  -- Define the two strictly smaller simple CCW polygons `P₁` and `P₂`!
  let P₁ : List ℂ := P.take (m + 1)
  let P₂ : List ℂ := P[0]'(by omega) :: P.drop m
  have hlen1 : P₁.length = m + 1 := by simp [P₁]; omega
  have hlen2 : P₂.length = P.length - m + 1 := by simp [P₂]
  have hopen_symm : ∀ a b : ℂ, openSeg a b = openSeg b a := fun a b => by
    ext q; simp only [openSeg, Set.mem_ofPred_eq]; constructor <;>
      (rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩)
  have harea1 : (0 : ℝ) < triSignedArea ![P₁[0]'(by omega), P₁[1]'(by omega), P₁[P₁.length - 1]'(by omega)] := by
    have h0 : P₁[0]'(by omega) = v 0 := List.getElem_take
    have h1 : P₁[1]'(by omega) = v 1 := List.getElem_take
    have h2 : P₁[P₁.length - 1]'(by omega) = P[m]'(by omega) := by
      simp only [P₁, hlen1, Nat.add_sub_cancel]; exact List.getElem_take
    rw [h0, h1, h2, hPm_bary]
    have hEq : triSignedArea ![v 0, v 1, (a_m : ℂ) * v 0 + (b_m : ℂ) * v 1 + (c_m : ℂ) * v 2] =
        c_m * triSignedArea v := by
      have ha_eq : a_m = 1 - b_m - c_m := by linarith
      simp only [ha_eq, triSignedArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hEq]; positivity
  have harea2 : (0 : ℝ) < triSignedArea ![P₂[0]'(by omega), P₂[1]'(by omega), P₂[P₂.length - 1]'(by omega)] := by
    have h0 : P₂[0]'(by omega) = v 0 := rfl
    have h1 : P₂[1]'(by omega) = P[m]'(by omega) := by simp [P₂, List.getElem_drop]
    have h2 : P₂[P₂.length - 1]'(by omega) = v 2 := by
      have : P₂.length - 1 = (P.length - 1 - m) + 1 := by omega
      simp only [P₂, this, List.getElem_cons_succ, List.getElem_drop, v, Matrix.cons_val_two]
      congr 1; omega
    rw [h0, h1, h2, hPm_bary]
    have hEq : triSignedArea ![v 0, (a_m : ℂ) * v 0 + (b_m : ℂ) * v 1 + (c_m : ℂ) * v 2, v 2] =
        b_m * triSignedArea v := by
      have ha_eq : a_m = 1 - b_m - c_m := by linarith
      simp only [ha_eq, triSignedArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hEq]; positivity
  have hP1_CCW : IsLexMaxCCW P₁ := by
    refine ⟨⟨by omega, hsimp.2.1.take, ?_, ?_⟩, by omega, ?_, harea1⟩
    · intro i j hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · have hgi1 : P₁[i.val] = P[i.val]'(by omega) := List.getElem_take
        have hgi2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (i.val + 1) % P₁.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), show (i.val + 1) % P.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        have hgj1 : P₁[j.val] = P[j.val]'(by omega) := List.getElem_take
        have hgj2 : P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (j.val + 1) % P₁.length = j.val + 1 from Nat.mod_eq_of_lt (by omega), show (j.val + 1) % P.length = j.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        rw [hgi1, hgi2, hgj1, hgj2]
        exact hsimp.2.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      · have hjeq : j.val = m := by omega
        have hgi1 : P₁[i.val] = P[i.val]'(by omega) := List.getElem_take
        have hgi2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (i.val + 1) % P₁.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), show (i.val + 1) % P.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        have hgj1 : P₁[j.val] = P[m]'(by omega) := by simp only [hjeq]; exact List.getElem_take
        have hgj2 : P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
          simp only [P₁, show (j.val + 1) % P₁.length = 0 by rw [hjeq, hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
        rw [hgi1, hgi2, hgj1, hgj2, hopen_symm (P[m]'(by omega)) (v 0)]
        exact hchord_disj_edge ⟨i.val, by omega⟩
      · have hieq : i.val = m := by omega
        have hgi1 : P₁[i.val] = P[m]'(by omega) := by simp only [hieq]; exact List.getElem_take
        have hgi2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
          simp only [P₁, show (i.val + 1) % P₁.length = 0 by rw [hieq, hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
        have hgj1 : P₁[j.val] = P[j.val]'(by omega) := List.getElem_take
        have hgj2 : P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(j.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (j.val + 1) % P₁.length = j.val + 1 from Nat.mod_eq_of_lt (by omega), show (j.val + 1) % P.length = j.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        rw [hgi1, hgi2, hgj1, hgj2, hopen_symm (P[m]'(by omega)) (v 0)]
        exact (hchord_disj_edge ⟨j.val, by omega⟩).symm
      · exfalso; apply hij; ext; omega
    · intro i j
      have hgj : P₁[j.val] = P[j.val]'(by omega) := List.getElem_take
      by_cases hi : i.val < m
      · have hgi1 : P₁[i.val] = P[i.val]'(by omega) := List.getElem_take
        have hgi2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (i.val + 1) % P₁.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), show (i.val + 1) % P.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        rw [hgj, hgi1, hgi2]
        exact hsimp.2.2.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      · have hieq : i.val = m := by omega
        have hgi1 : P₁[i.val] = P[m]'(by omega) := by simp only [hieq]; exact List.getElem_take
        have hgi2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
          simp only [P₁, show (i.val + 1) % P₁.length = 0 by rw [hieq, hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
        rw [hgj, hgi1, hgi2, hopen_symm (P[m]'(by omega)) (v 0)]
        exact hchord_disj_vert ⟨j.val, by omega⟩
    · intro j hj0
      have hgj : P₁[j.val] = P[j.val]'(by omega) := List.getElem_take
      have hg0 : P₁[0]'(by omega) = P[0]'(by omega) := List.getElem_take
      rw [hgj, hg0]; exact hmax ⟨j.val, by omega⟩ hj0
  have hP2_nodup : P₂.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hsimp.2.1.drop⟩
    intro hmem
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    rw [List.getElem_drop] at hget
    have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp hget
    omega
  have hP2_get : ∀ j : Fin P₂.length,
      P₂[j.val] = if j.val = 0 then P[0]'(by omega) else P[m + j.val - 1]'(by have := j.isLt; omega) := by
    intro j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, P₂, List.getElem_cons_zero]
    · simp only [hj0, ↓reduceIte]
      have hj1 : j.val = (j.val - 1) + 1 := by omega
      have hjLt := j.isLt
      have hget : P₂[j.val] = P₂[(j.val - 1) + 1]'(by omega) := by congr 1
      rw [hget]; simp only [P₂, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  have hP2_CCW : IsLexMaxCCW P₂ := by
    refine ⟨⟨by omega, hP2_nodup, ?_, ?_⟩, by omega, ?_, harea2⟩
    · intro i j hij
      have hedge2 : ∀ k : Fin P₂.length, k.val ≠ 0 →
          P₂[k.val] = P[m + k.val - 1]'(by omega) ∧
          P₂[(k.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
            P[(m + k.val - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
        intro k hk0
        refine ⟨by rw [hP2_get k, if_neg hk0], ?_⟩
        by_cases hlast : k.val + 1 < P₂.length
        · have hkLt := k.isLt
          have hmod_r : (m + k.val - 1 + 1) % P.length = m + k.val := by
            rw [show m + k.val - 1 + 1 = m + k.val by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [Nat.mod_eq_of_lt hlast, hP2_get ⟨k.val + 1, hlast⟩, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hmod_r]
          congr 1
        · have hkeq : k.val + 1 = P₂.length := by omega
          simp only [show (k.val + 1) % P₂.length = 0 by rw [hkeq, Nat.mod_self], show (m + k.val - 1 + 1) % P.length = 0 by rw [show m + k.val - 1 + 1 = P.length by omega, Nat.mod_self]]
          rfl
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exfalso; exact hij (Fin.ext (hi0.trans hj0.symm))
      · have hgi1 : P₂[i.val] = v 0 := by simp [hi0, P₂, v]
        have hgi2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) = P[m]'(by omega) := by
          simp only [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < P₂.length by omega), P₂, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
        rw [hgi1, hgi2, (hedge2 j hj0).1, (hedge2 j hj0).2]
        exact (hchord_disj_edge ⟨m + j.val - 1, by omega⟩).symm
      · have hgj1 : P₂[j.val] = v 0 := by simp [hj0, P₂, v]
        have hgj2 : P₂[(j.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) = P[m]'(by omega) := by
          simp only [hj0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < P₂.length by omega), P₂, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
        rw [hgj1, hgj2, (hedge2 i hi0).1, (hedge2 i hi0).2]
        exact hchord_disj_edge ⟨m + i.val - 1, by omega⟩
      · rw [(hedge2 i hi0).1, (hedge2 i hi0).2, (hedge2 j hj0).1, (hedge2 j hj0).2]
        exact hsimp.2.2.1 ⟨m + i.val - 1, by omega⟩ ⟨m + j.val - 1, by omega⟩
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · intro i j
      have hidx_j : ∃ j' : Fin P.length, P₂[j.val] = P[j'.val] := by
        by_cases hj0 : j.val = 0
        · exact ⟨⟨0, by omega⟩, by rw [hP2_get j, if_pos hj0]⟩
        · exact ⟨⟨m + j.val - 1, by omega⟩, by rw [hP2_get j, if_neg hj0]⟩
      rcases hidx_j with ⟨j', hj'⟩
      rw [hj']
      by_cases hi0 : i.val = 0
      · have hgi1 : P₂[i.val] = v 0 := by simp [hi0, P₂, v]
        have hgi2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) = P[m]'(by omega) := by
          simp only [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < P₂.length by omega), P₂, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
        rw [hgi1, hgi2]
        exact hchord_disj_vert j'
      · have hgi1 : P₂[i.val] = P[m + i.val - 1]'(by omega) := by rw [hP2_get i, if_neg hi0]
        have hgi2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
            P[(m + i.val - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          by_cases hlast : i.val + 1 < P₂.length
          · have hiLt := i.isLt
            have hmod_r : (m + i.val - 1 + 1) % P.length = m + i.val := by
              rw [show m + i.val - 1 + 1 = m + i.val by omega, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.mod_eq_of_lt hlast, hP2_get ⟨i.val + 1, hlast⟩, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hmod_r]
            congr 1
          · simp only [show (i.val + 1) % P₂.length = 0 by rw [show i.val + 1 = P₂.length by omega, Nat.mod_self], show (m + i.val - 1 + 1) % P.length = 0 by rw [show m + i.val - 1 + 1 = P.length by omega, Nat.mod_self]]
            rfl
        rw [hgi1, hgi2]
        exact hsimp.2.2.2 ⟨m + i.val - 1, by omega⟩ j'
    · intro j hj0
      rw [hP2_get j, if_neg hj0]
      exact hmax ⟨m + j.val - 1, by have := j.isLt; omega⟩ (by dsimp; omega)
  -- First prove the dichotomy for ALL points `w ∉ polyTrace P ∪ closedSeg (v 0) (P[m])`!
  -- Notice: `polyTrace P₁ ∪ polyTrace P₂ = polyTrace P ∪ closedSeg (v 0) (P[m])`!
  have htrace12 : ∀ w : ℂ, w ∉ polyTrace P → w ∉ closedSeg (v 0) (P[m]'(by omega)) →
      w ∉ polyTrace P₁ ∧ w ∉ polyTrace P₂ := by
    intro w hwP hwc
    have hcl_symm : ∀ a b : ℂ, closedSeg a b = closedSeg b a := fun a b => by
      ext q; simp only [closedSeg, Set.mem_ofPred_eq]; constructor <;>
        (rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩)
    constructor
    · rintro ⟨i, hi⟩
      by_cases him : i.val < m
      · have h1 : P₁[i.val] = P[i.val]'(by omega) := List.getElem_take
        have h2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P₁, show (i.val + 1) % P₁.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), show (i.val + 1) % P.length = i.val + 1 from Nat.mod_eq_of_lt (by omega), List.getElem_take]
        rw [h1, h2] at hi; exact hwP ⟨⟨i.val, by omega⟩, hi⟩
      · have hieq : i.val = m := by omega
        have h1 : P₁[i.val] = P[m]'(by omega) := by simp only [hieq]; exact List.getElem_take
        have h2 : P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) = v 0 := by
          simp only [P₁, show (i.val + 1) % P₁.length = 0 by rw [hieq, hlen1, Nat.mod_self], List.getElem_take, v, Matrix.cons_val_zero]
        rw [h1, h2, hcl_symm] at hi; exact hwc hi
    · rintro ⟨i, hi⟩
      by_cases hi0 : i.val = 0
      · have h1 : P₂[i.val] = v 0 := by simp [hi0, P₂, v]
        have h2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) = P[m]'(by omega) := by
          simp only [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < P₂.length by omega), P₂, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
        rw [h1, h2] at hi; exact hwc hi
      · have h1 : P₂[i.val] = P[m + i.val - 1]'(by omega) := by rw [hP2_get i, if_neg hi0]
        have h2 : P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
            P[(m + i.val - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          by_cases hlast : i.val + 1 < P₂.length
          · have hiLt := i.isLt
            have hmod_r : (m + i.val - 1 + 1) % P.length = m + i.val := by
              rw [show m + i.val - 1 + 1 = m + i.val by omega, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.mod_eq_of_lt hlast, hP2_get ⟨i.val + 1, hlast⟩, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hmod_r]
            congr 1
          · simp only [show (i.val + 1) % P₂.length = 0 by rw [show i.val + 1 = P₂.length by omega, Nat.mod_self], show (m + i.val - 1 + 1) % P.length = 0 by rw [show m + i.val - 1 + 1 = P.length by omega, Nat.mod_self]]
            rfl
        rw [h1, h2] at hi; exact hwP ⟨⟨m + i.val - 1, by omega⟩, hi⟩
  have hP1_ext_P2 := chord_split_P1_ext_P2 hsimp hP4 hmax hm2 hmk hchord_disj_vert hchord_disj_edge hP2_CCW harea1
  have hP2_ext_P1 := chord_split_P2_ext_P1 hsimp hP4 hmax hm2 hmk hchord_disj_vert hchord_disj_edge hP1_CCW harea2
  have hnot_both := chord_split_not_both hsimp hP4 hmax hm2 hmk hchord_disj_vert hchord_disj_edge hP1_CCW hP2_CCW htrace12 hP1_ext_P2 hP2_ext_P1
  have hdich_off : ∀ w : ℂ, w ∉ polyTrace P → w ∉ closedSeg (v 0) (P[m]'(by omega)) →
      windingSum P w = 0 ∨ windingSum P w = 2 * Real.pi := by
    intro w hwP hwc
    obtain ⟨hw1_not, hw2_not⟩ := htrace12 w hwP hwc
    have h1 := ih P₁.length (by omega) P₁ rfl hP1_CCW w hw1_not
    have h2 := ih P₂.length (by omega) P₂ rfl hP2_CCW w hw2_not
    have hsum := windingSum_eq_split_chord hm2 hmk hwc
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
    · right; linarith
    · exact False.elim (hnot_both w hwP hwc ⟨h1, h2⟩)
  by_cases hzc : z ∉ closedSeg (v 0) (P[m]'(by omega))
  · exact hdich_off z hz hzc
  · push Not at hzc
    obtain ⟨δ, hδ_pos, hball⟩ := windingSum_eq_on_ball (by omega) hz
    have hne_0m : P[m]'(by omega) - v 0 ≠ 0 := fun hc => by
      have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp (sub_eq_zero.mp hc); omega
    let n_off : ℂ := Complex.I * (P[m]'(by omega) - v 0) / ((‖P[m]'(by omega) - v 0‖ : ℝ) : ℂ)
    have hn_norm : ‖n_off‖ = 1 := by
      simp [n_off, norm_div, norm_mul, abs_of_pos (norm_pos_iff.mpr hne_0m),
            div_self (ne_of_gt (norm_pos_iff.mpr hne_0m))]
    let z' : ℂ := z + ((δ / 2 : ℝ) : ℂ) * n_off
    have hz'_dist : ‖z' - z‖ < δ := by
      have hsub : z' - z = ((δ / 2 : ℝ) : ℂ) * n_off := by simp [z']
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hn_norm, mul_one]; linarith
    obtain ⟨hz'_notP, hz'_eq⟩ := hball z' hz'_dist
    have hz'_notc : z' ∉ closedSeg (v 0) (P[m]'(by omega)) := by
      rintro ⟨r, _, _, hr⟩
      have hcr_z : cross2 (P[m]'(by omega) - v 0) (z - v 0) = 0 := by
        rcases hzc with ⟨s, _, _, hs⟩
        have : z - v 0 = (s : ℂ) * (P[m]'(by omega) - v 0) := by rw [hs]; push_cast; ring
        rw [this]; simp [cross2]; ring
      have hcr_z' : cross2 (P[m]'(by omega) - v 0) (z' - v 0) = 0 := by
        have : z' - v 0 = (r : ℂ) * (P[m]'(by omega) - v 0) := by rw [hr]; push_cast; ring
        rw [this]; simp [cross2]; ring
      have hcr_diff : cross2 (P[m]'(by omega) - v 0) (z' - z) = (δ / 2) * ‖P[m]'(by omega) - v 0‖ := by
        have hsub : z' - z = ((δ / 2 : ℝ) : ℂ) * n_off := by simp [z']
        rw [hsub]
        have hnsq : (P[m]'(by omega) - v 0).re ^ 2 + (P[m]'(by omega) - v 0).im ^ 2 =
            ‖P[m]'(by omega) - v 0‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        simp only [n_off, cross2, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
          Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_sub, zero_add, sub_zero, add_zero]
        have hEq : (P[m]'(by omega) - v 0).re * (δ / 2 * ((P[m]'(by omega) - v 0).re / ‖P[m]'(by omega) - v 0‖)) -
            (P[m]'(by omega) - v 0).im * (δ / 2 * (-(P[m]'(by omega) - v 0).im / ‖P[m]'(by omega) - v 0‖)) =
            (δ / 2) * ((P[m]'(by omega) - v 0).re ^ 2 + (P[m]'(by omega) - v 0).im ^ 2) / ‖P[m]'(by omega) - v 0‖ := by ring
        rw [hEq, hnsq]; field_simp [ne_of_gt (norm_pos_iff.mpr hne_0m)]
      have hadd : cross2 (P[m]'(by omega) - v 0) (z' - v 0) =
          cross2 (P[m]'(by omega) - v 0) (z - v 0) + cross2 (P[m]'(by omega) - v 0) (z' - z) := by
        simp [cross2]; ring
      have hpos_m : 0 < ‖P[m]'(by omega) - v 0‖ := norm_pos_iff.mpr hne_0m
      nlinarith
    rw [← hz'_eq]
    exact hdich_off z' hz'_notP hz'_notc

private lemma windingSum_dichotomy_caseA {P : List ℂ} (hsimp : IsSimplePolygon P) (hP4 : 4 ≤ P.length)
    (hmax : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by omega)))
    (harea_v : (0 : ℝ) < triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])
    (ih : ∀ m < P.length, ∀ Q : List ℂ, Q.length = m → IsLexMaxCCW Q →
      ∀ w : ℂ, w ∉ polyTrace Q → windingSum Q w = 0 ∨ windingSum Q w = 2 * Real.pi)
    (hinner : ¬ (Finset.univ.filter (fun j : Fin P.length =>
      2 ≤ j.val ∧ j.val + 1 < P.length ∧
      P[j.val] ∈ closedTriangle ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])).Nonempty)
    {z : ℂ} (hz : z ∉ polyTrace P) :
    windingSum P z = 0 ∨ windingSum P z = 2 * Real.pi := by
  let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)]
  let innerIdxs : Finset (Fin P.length) :=
    Finset.univ.filter (fun j : Fin P.length =>
      2 ≤ j.val ∧ j.val + 1 < P.length ∧ P[j.val] ∈ closedTriangle v)
  have hinner_eq : innerIdxs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hinner
  have hno : ∀ j : Fin P.length, 2 ≤ j.val → j.val + 1 < P.length → P[j.val] ∉ closedTriangle v := by
    intro j hj2 hjL hmem
    have : j ∈ innerIdxs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hjL, hmem⟩
    rw [hinner_eq] at this; exact Finset.notMem_empty j this
  have hdiag_disj := openSeg_diag_disjoint_of_no_vert hsimp hP4 harea_v hno
  let P' : List ℂ := P.tail
  have hP'_len : P'.length = P.length - 1 := by simp [P']
  have hP'_simp : IsSimplePolygon P' := by
    refine ⟨by omega, hsimp.2.1.tail, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val + 1 < P'.length <;> by_cases hj : j.val + 1 < P'.length
      · have h1i : P'[i.val] = P[i.val + 1]'(by omega) := List.getElem_tail _
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P', show (i.val + 1) % P'.length = i.val + 1 from Nat.mod_eq_of_lt hi, show (i.val + 1 + 1) % P.length = i.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
        have h1j : P'[j.val] = P[j.val + 1]'(by omega) := List.getElem_tail _
        have h2j : P'[(j.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
            P[(j.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P', show (j.val + 1) % P'.length = j.val + 1 from Nat.mod_eq_of_lt hj, show (j.val + 1 + 1) % P.length = j.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
        rw [h1i, h2i, h1j, h2j]
        exact hsimp.2.2.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · have hjeq : j.val = P'.length - 1 := by omega
        have h1i : P'[i.val] = P[i.val + 1]'(by omega) := List.getElem_tail _
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P', show (i.val + 1) % P'.length = i.val + 1 from Nat.mod_eq_of_lt hi, show (i.val + 1 + 1) % P.length = i.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
        have h1j : P'[j.val] = P[P.length - 1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have h2j : P'[(j.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by
          simp only [P', show (j.val + 1) % P'.length = 0 by rw [show j.val + 1 = P'.length by omega, Nat.mod_self], List.getElem_tail]
        rw [h1i, h2i, h1j, h2j]
        exact hdiag_disj ⟨i.val + 1, by have := i.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
      · have hieq : i.val = P'.length - 1 := by omega
        have h1i : P'[i.val] = P[P.length - 1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by
          simp only [P', show (i.val + 1) % P'.length = 0 by rw [show i.val + 1 = P'.length by omega, Nat.mod_self], List.getElem_tail]
        have h1j : P'[j.val] = P[j.val + 1]'(by omega) := List.getElem_tail _
        have h2j : P'[(j.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
            P[(j.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P', show (j.val + 1) % P'.length = j.val + 1 from Nat.mod_eq_of_lt hj, show (j.val + 1 + 1) % P.length = j.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
        rw [h1i, h2i, h1j, h2j]
        exact (hdiag_disj ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
      · exfalso; apply hij; ext; omega
    · intro i j
      have hgj : P'[j.val] = P[j.val + 1]'(by omega) := List.getElem_tail _
      by_cases hi : i.val + 1 < P'.length
      · have h1i : P'[i.val] = P[i.val + 1]'(by omega) := List.getElem_tail _
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P', show (i.val + 1) % P'.length = i.val + 1 from Nat.mod_eq_of_lt hi, show (i.val + 1 + 1) % P.length = i.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
        rw [hgj, h1i, h2i]
        exact hsimp.2.2.2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      · have hieq : i.val = P'.length - 1 := by omega
        have h1i : P'[i.val] = P[P.length - 1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by
          simp only [P', show (i.val + 1) % P'.length = 0 by rw [show i.val + 1 = P'.length by omega, Nat.mod_self], List.getElem_tail]
        rw [hgj, h1i, h2i]
        intro hmem
        -- `P[j + 1] ∈ openSeg (P[k-1]) (P[1]) ⊆ closedTriangle v`!
        have htri : P[j.val + 1]'(by omega) ∈ closedTriangle v := by
          rcases hmem with ⟨t, ht0, ht1, ht⟩
          exact ⟨0, t, 1 - t, le_refl 0, le_of_lt ht0, by linarith, by ring, by
            rw [ht]; simp [v]; ring⟩
        by_cases hj0 : j.val = 0
        · rcases hmem with ⟨t, ht0, ht1, ht⟩
          have hne : P[1]'(by omega) - P[P.length - 1]'(by omega) ≠ 0 := fun hc => by
            have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp (sub_eq_zero.mp hc); omega
          have hEq : ((1 - t : ℝ) : ℂ) * (P[P.length - 1]'(by omega) - P[1]'(by omega)) = 0 := by
            have : P[1]'(by omega) = ((1 - t : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (t : ℂ) * P[1]'(by omega) := by
              simpa [hj0] using ht
            push_cast at this ⊢; linear_combination -this
          have := (mul_eq_zero.mp hEq).resolve_right (fun hc => hne (by linear_combination -hc))
          linarith [Complex.ofReal_eq_zero.mp this]
        · by_cases hjL : j.val + 1 = P.length - 1
          · rcases hmem with ⟨t, ht0, ht1, ht⟩
            have hne : P[1]'(by omega) - P[P.length - 1]'(by omega) ≠ 0 := fun hc => by
              have := (List.Nodup.getElem_inj_iff hsimp.2.1).mp (sub_eq_zero.mp hc); omega
            have hEq : (t : ℂ) * (P[1]'(by omega) - P[P.length - 1]'(by omega)) = 0 := by
              have : P[P.length - 1]'(by omega) = ((1 - t : ℝ) : ℂ) * P[P.length - 1]'(by omega) + (t : ℂ) * P[1]'(by omega) := by
                simpa [hjL] using ht
              push_cast at this ⊢; linear_combination -this
            have := (mul_eq_zero.mp hEq).resolve_right hne
            linarith [Complex.ofReal_eq_zero.mp this]
          · exact hno ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega) (by dsimp; have := j.isLt; omega) htri
  -- Every point in `openTriangle v ∪ {v 0}` avoids `polyTrace P'` and has `windingSum P' = 0`!
  have hopen_avoids_P' : ∀ q ∈ openTriangle v, q ∉ polyTrace P' := by
    intro q hq ⟨i, hi⟩
    have hq_tri : q ∈ closedTriangle v := by
      rcases hq with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
      exact ⟨a, b, c, le_of_lt ha, le_of_lt hb, le_of_lt hc, habc, rfl⟩
    have hq_L_pos : 0 < cross2 (v 2 - v 1) (q - v 1) := by
      rcases hq with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
      have hEq : cross2 (v 2 - v 1) ((a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2 - v 1) =
          a * (2 * triSignedArea v) := by
        have hb_eq : b = 1 - a - c := by linarith
        simp only [hb_eq, cross2, triSignedArea, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hEq]; positivity
    by_cases hiL : i.val + 1 < P'.length
    · have h1i : P'[i.val] = P[i.val + 1]'(by omega) := List.getElem_tail _
      have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
          P[(i.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
        simp only [P', show (i.val + 1) % P'.length = i.val + 1 from Nat.mod_eq_of_lt hiL, show (i.val + 1 + 1) % P.length = i.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
      rw [h1i, h2i] at hi
      rcases hi with ⟨t, ht0, ht1, ht⟩
      by_cases ht0' : t = 0
      · rw [ht0'] at ht; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at ht
        rw [ht] at hq_tri hq_L_pos
        by_cases hi0 : i.val = 0
        · simp [hi0, v, cross2] at hq_L_pos
        · exact hno ⟨i.val + 1, by have := i.isLt; omega⟩ (by dsimp; omega) (by dsimp; have := i.isLt; omega) hq_tri
      · by_cases ht1' : t = 1
        · rw [ht1'] at ht; simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at ht
          rw [ht] at hq_tri hq_L_pos
          have hmod : (i.val + 1 + 1) % P.length = i.val + 2 := Nat.mod_eq_of_lt (by omega)
          have hpm : P[(i.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) = P[i.val + 2]'(by omega) := by congr 1
          rw [hpm] at hq_tri hq_L_pos
          by_cases hiL2 : i.val + 2 = P.length - 1
          · simp [hiL2, v, cross2] at hq_L_pos; linarith
          · exact hno ⟨i.val + 2, by have := i.isLt; omega⟩ (by dsimp; omega) (by dsimp; have := i.isLt; omega) hq_tri
        · have hle := no_edge_enters_slice hsimp hP4 harea_v (s₀ := 0) (le_refl 0)
            (fun j hj2 hjL hm => False.elim (hno j hj2 hjL hm)) ⟨i.val + 1, by have := i.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
            q ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', ht⟩ hq_tri
          linarith
    · have h1i : P'[i.val] = P[P.length - 1]'(by omega) := by rw [List.getElem_tail]; congr 1; omega
      have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) = P[1]'(by omega) := by
        simp only [P', show (i.val + 1) % P'.length = 0 by rw [show i.val + 1 = P'.length by omega, Nat.mod_self], List.getElem_tail, v, Matrix.cons_val_one]
      rw [h1i, h2i] at hi
      rcases hi with ⟨t, _, _, ht⟩
      have hL0 : cross2 (v 2 - v 1) (q - v 1) = 0 := by
        have ht' : q = ((1 - t : ℝ) : ℂ) * v 2 + (t : ℂ) * v 1 := by
          simpa [v, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using ht
        rw [ht']; simp only [cross2,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      linarith
  -- Rotate `P'` to its lex-max vertex `i₀` -> `Q = P'.rotate i₀`!
  obtain ⟨i₀, hi₀_max⟩ := exists_lexMax_index P' (by omega) hP'_simp.2.1
  let Q : List ℂ := P'.rotate i₀.val
  have hQ_len : Q.length = P'.length := List.length_rotate P' i₀.val
  have hQ_simp : IsSimplePolygon Q := isSimplePolygon_rotate hP'_simp i₀.val
  have hQ_max : ∀ j : Fin Q.length, j.val ≠ 0 → lexLt Q[j.val] (Q[0]'(by omega)) := by
    intro j hj0
    have h1 : Q[j.val] = P'[(j.val + i₀.val) % P'.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [Q]; rw [List.getElem_rotate]
    have h0 : Q[0]'(by omega) = P'[i₀.val] := by
      simp only [Q]; rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i₀.isLt]
    rw [h1, h0]
    refine hi₀_max ⟨(j.val + i₀.val) % P'.length, Nat.mod_lt _ (by omega)⟩ ?_
    intro heq
    have hval : (j.val + i₀.val) % P'.length = i₀.val := congrArg Fin.val heq
    have hjlt : j.val < P'.length := by omega
    by_cases hsum : j.val + i₀.val < P'.length
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · have hge : P'.length ≤ j.val + i₀.val := by omega
      have hsub : j.val + i₀.val - P'.length < P'.length := by have := i₀.isLt; omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hval; omega
  -- Since `Q[0]` is a vertex of `P'`, `lexLt Q[0] (v 0)`, so `v 0 ∉ polyTrace P'` AND `windingSum P' (v 0) = 0`!
  have hv0_lex : lexLt (Q[0]'(by omega)) (v 0) := by
    have h0 : Q[0]'(by omega) = P'[i₀.val] := by
      simp only [Q]; rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i₀.isLt]
    rw [h0, List.getElem_tail]
    exact hmax ⟨i₀.val + 1, by omega⟩ (by dsimp; omega)
  have hv0_P' := windingSum_eq_zero_of_lexLt_lexMax (P := Q) (by omega) hQ_max hv0_lex
  rw [polyTrace_rotate, windingSum_rotate] at hv0_P'
  -- Therefore EVERY `q ∈ openTriangle v` has `windingSum P' q = 0` (straight segment `[v 0, q]`)!
  have hopen_zero_P' : ∀ q ∈ openTriangle v, windingSum P' q = 0 := by
    intro q hq
    have hconst := windingSum_const_on_path P' (by omega)
      (γ := fun u : ℝ => ((1 - u : ℝ) : ℂ) * v 0 + (u : ℂ) * q) (by fun_prop) fun u hu j hj => by
        by_cases hu0 : u = 0
        · rw [hu0] at hj; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hj
          exact hv0_P'.1 ⟨j, hj⟩
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          rcases hq with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
          have hmem : ((1 - u : ℝ) : ℂ) * v 0 + (u : ℂ) * ((a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2) ∈ openTriangle v :=
            ⟨(1 - u) + u * a, u * b, u * c, by nlinarith [hu.1, hu.2, ha, hu_pos], by positivity, by positivity, by nlinarith [habc], by push_cast; ring⟩
          exact hopen_avoids_P' _ hmem ⟨j, hj⟩
    simpa [hv0_P'.2] using hconst.symm
  -- Show `Q` is CCW (`(0 : ℝ) < triSignedArea ![Q[0], Q[1], Q[last]]`) by checking the `+2π` jump across edge `(v 2, v 1)` of `P'`!
  have hP'_has_2pi : ∃ p : ℂ, p ∉ polyTrace P' ∧ windingSum P' p = 2 * Real.pi := by
    obtain ⟨δ, hδ_pos, hjump⟩ := windingSum_jump_across_edge hP'_simp ⟨P'.length - 1, by omega⟩
    have h1 : P'[P'.length - 1]'(by omega) = v 2 := by rw [List.getElem_tail]; congr 1; omega
    have h2 : P'[(P'.length - 1 + 1) % P'.length]'(Nat.mod_lt _ (by omega)) = v 1 := by
      simp only [P', show (P'.length - 1 + 1) % P'.length = 0 by rw [show P'.length - 1 + 1 = P'.length by omega, Nat.mod_self], List.getElem_tail]; rfl
    -- `m - ε n_L` lies inside `openTriangle v` for sufficiently small `ε > 0`!
    let m_e := (v 2 + v 1) / 2
    have hne_12 : v 1 - v 2 ≠ 0 := fun hc => by
      have h0 : triSignedArea v = 0 := by unfold triSignedArea; rw [sub_eq_zero.mp hc]; ring
      linarith
    let n_L := Complex.I * (v 1 - v 2) / ((‖v 1 - v 2‖ : ℝ) : ℂ)
    -- Check `-n_L` points INTO `openTriangle v` (`cross2 (v 2 - v 1) (-n_L) = ‖v 1 - v 2‖ > 0`)!
    have hcr_in : 0 < cross2 (v 2 - v 1) (-n_L) := by
      have hnsq : (v 1 - v 2).re ^ 2 + (v 1 - v 2).im ^ 2 = ‖v 1 - v 2‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hEq : cross2 (v 2 - v 1) (-n_L) = ((v 1 - v 2).re ^ 2 + (v 1 - v 2).im ^ 2) / ‖v 1 - v 2‖ := by
        simp only [n_L, cross2, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
          zero_mul, one_mul, zero_sub, zero_add]; ring
      rw [hEq, hnsq, sq, mul_div_cancel_right₀ _ (ne_of_gt (norm_pos_iff.mpr hne_12))]
      exact norm_pos_iff.mpr hne_12
    -- Compute barycentric coordinates of `m_e - ε n_L`: `a = ε * ‖v 1 - v 2‖ / D > 0`, `b, c → 1/2` as `ε → 0`!
    let D := 2 * triSignedArea v
    let b_n := cross2 (-n_L) (v 2 - v 0) / D
    let c_n := cross2 (v 1 - v 0) (-n_L) / D
    let ε : ℝ := min (δ / 2) (min (1 / (4 * (|b_n| + 1))) (1 / (4 * (|c_n| + 1))))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity)))
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hminus_open : m_e - (ε : ℂ) * n_L ∈ openTriangle v := by
      have hb_pos : 0 < (1 / 2 : ℝ) + ε * b_n := by
        have h1' : ε ≤ 1 / (4 * (|b_n| + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
        have hbd : ε * |b_n| < 1 / 4 := by
          have hp : 0 < |b_n| + 1 := by positivity
          calc ε * |b_n| ≤ (1 / (4 * (|b_n| + 1))) * |b_n| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
            _ < (1 / (4 * (|b_n| + 1))) * (|b_n| + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos (by positivity))
            _ = 1 / 4 := by field_simp [ne_of_gt hp]
        nlinarith [neg_abs_le b_n]
      have hc_pos : 0 < (1 / 2 : ℝ) + ε * c_n := by
        have h1' : ε ≤ 1 / (4 * (|c_n| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hbd : ε * |c_n| < 1 / 4 := by
          have hp : 0 < |c_n| + 1 := by positivity
          calc ε * |c_n| ≤ (1 / (4 * (|c_n| + 1))) * |c_n| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
            _ < (1 / (4 * (|c_n| + 1))) * (|c_n| + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos (by positivity))
            _ = 1 / 4 := by field_simp [ne_of_gt hp]
        nlinarith [neg_abs_le c_n]
      have ha_pos : 0 < -(ε * b_n + ε * c_n) := by
        have hsum_bc : -(b_n + c_n) = cross2 (v 2 - v 1) (-n_L) / D := by
          simp only [b_n, c_n, D, cross2, Complex.sub_re, Complex.sub_im]
          field_simp [show 2 * triSignedArea v ≠ 0 by linarith]; ring
        have : -(ε * b_n + ε * c_n) = ε * (-(b_n + c_n)) := by ring
        rw [this, hsum_bc]
        exact mul_pos hε_pos (div_pos hcr_in (by simp only [D]; linarith))
      refine ⟨-(ε * b_n + ε * c_n), 1 / 2 + ε * b_n, 1 / 2 + ε * c_n, ha_pos, hb_pos, hc_pos, by ring, ?_⟩
      have hvec := (barycentric_unique harea_v (v 0 + (-n_L))).1
      have hvn : -n_L = (b_n : ℂ) * (v 1 - v 0) + (c_n : ℂ) * (v 2 - v 0) := by
        have hvec' : v 0 + (-n_L) = ((1 - b_n - c_n : ℝ) : ℂ) * v 0 + (b_n : ℂ) * v 1 + (c_n : ℂ) * v 2 := by
          have hb_eq : cross2 ((v 0 + -n_L) - v 0) (v 2 - v 0) / (2 * triSignedArea v) = b_n := by
            simp only [add_sub_cancel_left, b_n, D]
          have hc_eq : cross2 (v 1 - v 0) ((v 0 + -n_L) - v 0) / (2 * triSignedArea v) = c_n := by
            simp only [add_sub_cancel_left, c_n, D]
          rwa [hb_eq, hc_eq] at hvec
        push_cast at hvec' ⊢; linear_combination hvec'
      have hsub : m_e - (ε : ℂ) * n_L = m_e + (ε : ℂ) * (-n_L) := by ring
      rw [hsub, hvn]; simp only [m_e]; push_cast; ring
    have hj := hjump ε hε_pos hε_lt
    rw [h1, h2] at hj
    have hzero_m := hopen_zero_P' (m_e - (ε : ℂ) * n_L) hminus_open
    exact ⟨m_e + (ε : ℂ) * n_L, hj.1, by linarith [hj.2.2]⟩
  -- Check sign of `triSignedArea ![Q[0], Q[1], Q[last]]`!
  have hQ_area_ne : triSignedArea ![Q[0]'(by omega), Q[1]'(by omega), Q[Q.length - 1]'(by omega)] ≠ 0 := by
    intro h0
    -- Collinear `Q[1] - Q[0]` and `Q[last] - Q[0]` in the same half-plane `lexLt _ 0` -> equal `posAngle`,
    -- so one vertex lies on the open segment of the other edge (contradicting `IsSimplePolygon Q`)!
    have hlex1 : lexLt (Q[1]'(by omega) - Q[0]'(by omega)) 0 := by
      rcases hQ_max ⟨1, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
      · exact Or.inl (by simp; linarith)
      · exact Or.inr ⟨by simp [hr], by simp; linarith⟩
    have hlexL : lexLt (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) 0 := by
      rcases hQ_max ⟨Q.length - 1, by omega⟩ (by dsimp; omega) with h | ⟨hr, hi⟩
      · exact Or.inl (by simp; linarith)
      · exact Or.inr ⟨by simp [hr], by simp; linarith⟩
    have hpa_eq : posAngle (Q[1]'(by omega) - Q[0]'(by omega)) =
        posAngle (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) := by
      have hcr0 : cross2 (Q[1]'(by omega) - Q[0]'(by omega)) (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) = 0 := by
        have : triSignedArea ![Q[0]'(by omega), Q[1]'(by omega), Q[Q.length - 1]'(by omega)] =
            cross2 (Q[1]'(by omega) - Q[0]'(by omega)) (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) / 2 := rfl
        linarith
      rcases lt_trichotomy (posAngle (Q[1]'(by omega) - Q[0]'(by omega)))
          (posAngle (Q[Q.length - 1]'(by omega) - Q[0]'(by omega))) with hlt | heq | hgt
      · exfalso; linarith [(cross2_pos_iff_posAngle_lt hlex1 hlexL).mpr hlt]
      · exact heq
      · exfalso
        have h := (cross2_pos_iff_posAngle_lt hlexL hlex1).mpr hgt
        have : cross2 (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) (Q[1]'(by omega) - Q[0]'(by omega)) =
            -cross2 (Q[1]'(by omega) - Q[0]'(by omega)) (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) := by
          simp [cross2]; ring
        linarith
    -- Same positive ray from `Q[0]`: shorter vector lies on `openSeg` of longer vector!
    have hn1 : (0 : ℝ) < ‖Q[1]'(by omega) - Q[0]'(by omega)‖ := norm_pos_iff.mpr fun h => by
      have h1 : Q[1]'(by omega) = Q[0]'(by omega) := sub_eq_zero.mp h
      have := (List.Nodup.getElem_inj_iff hQ_simp.2.1).mp h1; omega
    have hnL : (0 : ℝ) < ‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ := norm_pos_iff.mpr fun h => by
      have h1 : Q[Q.length - 1]'(by omega) = Q[0]'(by omega) := sub_eq_zero.mp h
      have := (List.Nodup.getElem_inj_iff hQ_simp.2.1).mp h1; omega
    have hunit_eq : (Q[1]'(by omega) - Q[0]'(by omega)) / ((‖Q[1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ) =
        (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) / ((‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ) := by
      have hu : ∀ z : ℂ, z ≠ 0 → z / ((‖z‖ : ℝ) : ℂ) = Complex.exp ((posAngle z : ℂ) * Complex.I) := by
        intro z hz
        have h1 : Complex.exp ((posAngle z : ℂ) * Complex.I) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
          unfold posAngle; split_ifs
          · rfl
          · rw [show (((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                  (Complex.arg z : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [h1]
        exact (eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
          (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])).symm
      rw [hu _ (norm_pos_iff.mp hn1), hu _ (norm_pos_iff.mp hnL), hpa_eq]
    rcases lt_trichotomy ‖Q[1]'(by omega) - Q[0]'(by omega)‖ ‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ with hlt | heq | hgt
    · refine hQ_simp.2.2.2 ⟨Q.length - 1, by omega⟩ ⟨1, by omega⟩
        ⟨1 - ‖Q[1]'(by omega) - Q[0]'(by omega)‖ / ‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖,
         by linarith [(div_lt_one hnL).mpr hlt], by linarith [div_pos hn1 hnL], ?_⟩
      have hmod : (Q.length - 1 + 1) % Q.length = 0 := by
        rw [show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
      simp only [hmod]
      have hmul : Q[1]'(by omega) - Q[0]'(by omega) =
          ((‖Q[1]'(by omega) - Q[0]'(by omega)‖ / ‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ) *
            (Q[Q.length - 1]'(by omega) - Q[0]'(by omega)) := by
        have := congrArg (· * ((‖Q[1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ)) hunit_eq
        push_cast at this ⊢
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hn1), Complex.ofReal_ne_zero.mpr (ne_of_gt hnL)] at this ⊢
        linear_combination this
      push_cast at hmul ⊢; linear_combination hmul
    · have heq_v : Q[1]'(by omega) = Q[Q.length - 1]'(by omega) := by
        rw [heq] at hunit_eq
        have hne_c : ((‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt hnL)
        have hmul := congrArg (· * ((‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ)) hunit_eq
        rw [div_mul_cancel₀ _ hne_c, div_mul_cancel₀ _ hne_c] at hmul
        linear_combination hmul
      have := (List.Nodup.getElem_inj_iff hQ_simp.2.1).mp heq_v; omega
    · refine hQ_simp.2.2.2 ⟨0, by omega⟩ ⟨Q.length - 1, by omega⟩
        ⟨‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ / ‖Q[1]'(by omega) - Q[0]'(by omega)‖,
         div_pos hnL hn1, (div_lt_one hn1).mpr hgt, ?_⟩
      have hmod : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      have hmul : Q[Q.length - 1]'(by omega) - Q[0]'(by omega) =
          ((‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ / ‖Q[1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ) *
            (Q[1]'(by omega) - Q[0]'(by omega)) := by
        have := congrArg (· * ((‖Q[Q.length - 1]'(by omega) - Q[0]'(by omega)‖ : ℝ) : ℂ)) hunit_eq.symm
        push_cast at this ⊢
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hn1), Complex.ofReal_ne_zero.mpr (ne_of_gt hnL)] at this ⊢
        linear_combination this
      push_cast at hmul ⊢; linear_combination hmul
  have hQ_CCW : IsLexMaxCCW Q := by
    rcases lt_or_gt_of_ne hQ_area_ne with hneg | hpos
    · -- Impossible! Then `Q_rev = Q.reverse.rotate (Q.length - 1)` is `IsLexMaxCCW` with length `< n`,
      -- so `windingSum P' p = -windingSum Q_rev p ∈ {0, -2π}`, contradicting `hP'_has_2pi`!
      exfalso
      let Qr : List ℂ := Q.reverse.rotate (Q.length - 1)
      have hQr_len : Qr.length = Q.length := by simp [Qr]
      have hQr_0 : Qr[0]'(by omega) = Q[0]'(by omega) := by
        simp only [Qr, List.getElem_rotate, Nat.zero_add,
          show (Q.length - 1) % Q.reverse.length = Q.length - 1 by rw [List.length_reverse, Nat.mod_eq_of_lt (by omega)],
          List.getElem_reverse]; congr 1; omega
      have hQr_1 : Qr[1]'(by omega) = Q[Q.length - 1]'(by omega) := by
        simp only [Qr, List.getElem_rotate,
          show (1 + (Q.length - 1)) % Q.reverse.length = 0 by rw [List.length_reverse, show 1 + (Q.length - 1) = Q.length by omega, Nat.mod_self],
          List.getElem_reverse, Nat.sub_zero]
      have hQr_last : Qr[Qr.length - 1]'(by omega) = Q[1]'(by omega) := by
        simp only [Qr]; rw [List.getElem_rotate, List.getElem_reverse]; congr 1
        have h1 : (Qr.length - 1 + (Q.length - 1)) % Q.reverse.length = Q.length - 2 := by
          rw [hQr_len, List.length_reverse,
              show Q.length - 1 + (Q.length - 1) = (Q.length - 2) + Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; omega
      have hQr_CCW : IsLexMaxCCW Qr := by
        refine ⟨isSimplePolygon_rotate (isSimplePolygon_reverse hQ_simp) _, by omega, ?_, ?_⟩
        · intro j hj0
          rw [hQr_0]
          have hget : Qr[j.val] = Q[Q.length - 1 - (j.val + (Q.length - 1)) % Q.length]'(by omega) := by
            simp only [Qr]; rw [List.getElem_rotate, List.getElem_reverse]; congr 1
            rw [List.length_reverse]
          rw [hget]
          refine hQ_max ⟨Q.length - 1 - (j.val + (Q.length - 1)) % Q.length, by omega⟩ ?_
          have hjlt : j.val < Q.length := by omega
          have hmod : (j.val + (Q.length - 1)) % Q.length = j.val - 1 := by
            rw [show j.val + (Q.length - 1) = (j.val - 1) + Q.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp; rw [hmod]; omega
        · rw [hQr_0, hQr_1, hQr_last]
          have : triSignedArea ![Q[0]'(by omega), Q[Q.length - 1]'(by omega), Q[1]'(by omega)] =
              -triSignedArea ![Q[0]'(by omega), Q[1]'(by omega), Q[Q.length - 1]'(by omega)] := by
            unfold triSignedArea; simp; ring
          linarith
      obtain ⟨p, hp_not, hp_2pi⟩ := hP'_has_2pi
      have hp_notQr : p ∉ polyTrace Qr := by
        simpa [Qr, polyTrace_rotate, polyTrace_reverse Q (by omega), Q] using hp_not
      have hdich := ih Qr.length (by omega) Qr rfl hQr_CCW p hp_notQr
      have hneg_w : windingSum Qr p = -windingSum P' p := by
        simp only [Qr, windingSum_rotate,
          windingSum_reverse Q (by omega) (by simpa [Q, polyTrace_rotate] using hp_not),
          Q, windingSum_rotate]
      rcases hdich with h0 | h2 <;> linarith [Real.pi_pos]
    · exact ⟨hQ_simp, by omega, hQ_max, hpos⟩
  -- Now IH on `Q` gives `windingSum P' w ∈ {0, 2π}` for all `w ∉ polyTrace P'`!
  have hP'_dich : ∀ w : ℂ, w ∉ polyTrace P' → windingSum P' w = 0 ∨ windingSum P' w = 2 * Real.pi := by
    intro w hw
    have hwQ : w ∉ polyTrace Q := by simpa [Q, polyTrace_rotate] using hw
    have h := ih Q.length (by omega) Q rfl hQ_CCW w hwQ
    simpa [Q, windingSum_rotate] using h
  -- Combine `windingSum P w = windingSum P' w + windingSum [v 0, v 1, v 2] w` for all `w ∉ polyTrace P ∪ closedSeg (v 2) (v 1)`!
  have hdich_off : ∀ w : ℂ, w ∉ polyTrace P → w ∉ closedSeg (v 2) (v 1) →
      windingSum P w = 0 ∨ windingSum P w = 2 * Real.pi := by
    intro w hwP hwd
    have hwP' : w ∉ polyTrace P' := by
      rintro ⟨i, hi⟩
      by_cases hiL : i.val + 1 < P'.length
      · have h1i : P'[i.val] = P[i.val + 1]'(by omega) := List.getElem_tail _
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) =
            P[(i.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [P', show (i.val + 1) % P'.length = i.val + 1 from Nat.mod_eq_of_lt hiL, show (i.val + 1 + 1) % P.length = i.val + 2 from Nat.mod_eq_of_lt (by omega), List.getElem_tail]
        rw [h1i, h2i] at hi; exact hwP ⟨⟨i.val + 1, by omega⟩, hi⟩
      · have h1i : P'[i.val] = v 2 := by rw [List.getElem_tail]; congr 1; omega
        have h2i : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (by omega)) = v 1 := by
          simp only [P', show (i.val + 1) % P'.length = 0 by rw [show i.val + 1 = P'.length by omega, Nat.mod_self], List.getElem_tail]; rfl
        rw [h1i, h2i] at hi; exact hwd hi
    have hsum := windingSum_eq_tail_add_ear hP4 hwP hwd
    by_cases hwtri : w ∈ closedTriangle v
    · rcases mem_closedTriangle_iff_open_or_edge_or_vert v hwtri with ho | ⟨j, hj⟩ | ⟨j, hj⟩
      · right
        have h1 := hopen_zero_P' w ho
        have h2 := windingSum_tri_open harea_v ho
        change windingSum P w = windingSum P' w + windingSum [v 0, v 1, v 2] w at hsum
        linarith
      · exfalso
        have hcl : w ∈ closedSeg (v (j + 1)) (v (j + 2)) := by
          rcases hj with ⟨t, ht0, ht1, rfl⟩; exact ⟨t, le_of_lt ht0, le_of_lt ht1, rfl⟩
        fin_cases j
        · rcases hcl with ⟨t, ht0, ht1, ht⟩
          exact hwd ⟨1 - t, by linarith, by linarith, by rw [ht]; push_cast; ring⟩
        · exact hwP ⟨⟨P.length - 1, by omega⟩, by
            have hmod : (P.length - 1 + 1) % P.length = 0 := by
              rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
            simpa [v, hmod] using hcl⟩
        · exact hwP ⟨⟨0, by omega⟩, by
            simpa [v, Nat.mod_eq_of_lt (show 1 < P.length by omega)] using hcl⟩
      · exfalso
        fin_cases j
        · exact hwP ⟨⟨0, by omega⟩, ⟨0, le_refl 0, zero_le_one, by simpa [v] using hj⟩⟩
        · exact hwP ⟨⟨1, by omega⟩, ⟨0, le_refl 0, zero_le_one, by simpa [v] using hj⟩⟩
        · exact hwP ⟨⟨P.length - 1, by omega⟩, ⟨0, le_refl 0, zero_le_one, by simpa [v] using hj⟩⟩
    · have htri0 := windingSum_tri_outside harea_v hwtri
      change windingSum P w = windingSum P' w + windingSum [v 0, v 1, v 2] w at hsum
      rcases hP'_dich w hwP' with h0 | h2
      · left; linarith
      · right; linarith
  by_cases hzd : z ∉ closedSeg (v 2) (v 1)
  · exact hdich_off z hz hzd
  · push Not at hzd
    obtain ⟨δ, hδ_pos, hball⟩ := windingSum_eq_on_ball (by omega) hz
    have hne_12 : v 1 - v 2 ≠ 0 := fun hc => by
      have h0 : triSignedArea v = 0 := by unfold triSignedArea; rw [sub_eq_zero.mp hc]; ring
      linarith
    let n_off : ℂ := Complex.I * (v 1 - v 2) / ((‖v 1 - v 2‖ : ℝ) : ℂ)
    have hn_norm : ‖n_off‖ = 1 := by
      simp [n_off, norm_div, norm_mul, abs_of_pos (norm_pos_iff.mpr hne_12),
            div_self (ne_of_gt (norm_pos_iff.mpr hne_12))]
    let z' : ℂ := z + ((δ / 2 : ℝ) : ℂ) * n_off
    have hz'_dist : ‖z' - z‖ < δ := by
      have hsub : z' - z = ((δ / 2 : ℝ) : ℂ) * n_off := by simp [z']
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hn_norm, mul_one]; linarith
    obtain ⟨hz'_notP, hz'_eq⟩ := hball z' hz'_dist
    have hz'_notd : z' ∉ closedSeg (v 2) (v 1) := by
      rintro ⟨r, _, _, hr⟩
      have hcr_z : cross2 (v 1 - v 2) (z - v 2) = 0 := by
        rcases hzd with ⟨s, _, _, hs⟩
        have : z - v 2 = (s : ℂ) * (v 1 - v 2) := by rw [hs]; push_cast; ring
        rw [this]; simp [cross2]; ring
      have hcr_z' : cross2 (v 1 - v 2) (z' - v 2) = 0 := by
        have : z' - v 2 = (r : ℂ) * (v 1 - v 2) := by rw [hr]; push_cast; ring
        rw [this]; simp [cross2]; ring
      have hcr_diff : cross2 (v 1 - v 2) (z' - z) = (δ / 2) * ‖v 1 - v 2‖ := by
        have hsub : z' - z = ((δ / 2 : ℝ) : ℂ) * n_off := by simp [z']
        rw [hsub]
        have hnsq : (v 1 - v 2).re ^ 2 + (v 1 - v 2).im ^ 2 = ‖v 1 - v 2‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        simp only [n_off, cross2, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
          Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_sub, zero_add, sub_zero, add_zero]
        have hEq : (v 1 - v 2).re * (δ / 2 * ((v 1 - v 2).re / ‖v 1 - v 2‖)) -
            (v 1 - v 2).im * (δ / 2 * (-(v 1 - v 2).im / ‖v 1 - v 2‖)) =
            (δ / 2) * ((v 1 - v 2).re ^ 2 + (v 1 - v 2).im ^ 2) / ‖v 1 - v 2‖ := by ring
        rw [hEq, hnsq]; field_simp [ne_of_gt (norm_pos_iff.mpr hne_12)]
      have hadd : cross2 (v 1 - v 2) (z' - v 2) =
          cross2 (v 1 - v 2) (z - v 2) + cross2 (v 1 - v 2) (z' - z) := by
        simp [cross2]; ring
      have hpos_12 : 0 < ‖v 1 - v 2‖ := norm_pos_iff.mpr hne_12
      nlinarith
    rw [← hz'_eq]
    exact hdich_off z' hz'_notP hz'_notd


theorem windingSum_eq_zero_or_two_pi_aux :
    ∀ (n : ℕ) (P : List ℂ), P.length = n → IsLexMaxCCW P →
      ∀ z : ℂ, z ∉ polyTrace P →
        windingSum P z = 0 ∨ windingSum P z = 2 * Real.pi := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hPlen hCCW z hz
    rcases hCCW with ⟨hsimp, h3, hmax, harea⟩
    by_cases hn3 : n = 3
    · have hP3 : P.length = 3 := by omega
      let v : Fin 3 → ℂ := ![P[0]'(by omega), P[1]'(by omega), P[2]'(by omega)]
      have hP_eq : P = [v 0, v 1, v 2] := by
        cases P with
        | nil => simp at hP3
        | cons a l1 => cases l1 with
          | nil => simp at hP3
          | cons b l2 => cases l2 with
            | nil => simp at hP3
            | cons c l3 => cases l3 with
              | nil => simp [v]
              | cons _ _ => simp at hP3
      have harea_v : (0 : ℝ) < triSignedArea v := by
        have hlast : P.length - 1 = 2 := by omega
        simpa [v, hlast] using harea
      by_cases hmem : z ∈ closedTriangle v
      · rcases mem_closedTriangle_iff_open_or_edge_or_vert v hmem with ho | ⟨j, hj⟩ | ⟨j, hj⟩
        · right; rw [hP_eq]; exact windingSum_tri_open harea_v ho
        · exfalso; apply hz
          rw [hP_eq]
          have hcl : z ∈ closedSeg (v (j + 1)) (v (j + 2)) := by
            rcases hj with ⟨t, ht0, ht1, rfl⟩; exact ⟨t, le_of_lt ht0, le_of_lt ht1, rfl⟩
          fin_cases j
          · exact ⟨⟨1, by simp⟩, by simpa using hcl⟩
          · exact ⟨⟨2, by simp⟩, by simpa using hcl⟩
          · exact ⟨⟨0, by simp⟩, by simpa using hcl⟩
        · exfalso; apply hz
          rw [hP_eq]
          fin_cases j
          · exact ⟨⟨0, by simp⟩, ⟨0, le_refl 0, zero_le_one, by simp [hj]⟩⟩
          · exact ⟨⟨1, by simp⟩, ⟨0, le_refl 0, zero_le_one, by simp [hj]⟩⟩
          · exact ⟨⟨2, by simp⟩, ⟨0, le_refl 0, zero_le_one, by simp [hj]⟩⟩
      · left; rw [hP_eq]; exact windingSum_tri_outside harea_v hmem
    · have hP4 : 4 ≤ P.length := by omega
      have ih' : ∀ m < P.length, ∀ Q : List ℂ, Q.length = m → IsLexMaxCCW Q →
          ∀ w : ℂ, w ∉ polyTrace Q → windingSum Q w = 0 ∨ windingSum Q w = 2 * Real.pi := by
        intro m hm; exact ih m (by omega)
      by_cases hinner : (Finset.univ.filter (fun j : Fin P.length =>
          2 ≤ j.val ∧ j.val + 1 < P.length ∧
          P[j.val] ∈ closedTriangle ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)])).Nonempty
      · exact windingSum_dichotomy_caseB hsimp hP4 hmax harea ih' hinner hz
      · exact windingSum_dichotomy_caseA hsimp hP4 hmax harea ih' hinner hz

/-- Wrapper: for any `IsLexMaxCCW` polygon `P` and `z ∉ polyTrace P`, `windingSum P z ∈ {0, 2π}`. -/
theorem windingSum_eq_zero_or_two_pi {P : List ℂ} (hP : IsLexMaxCCW P) {z : ℂ} (hz : z ∉ polyTrace P) :
    windingSum P z = 0 ∨ windingSum P z = 2 * Real.pi :=
  windingSum_eq_zero_or_two_pi_aux P.length P rfl hP z hz

end PercolationRSW
