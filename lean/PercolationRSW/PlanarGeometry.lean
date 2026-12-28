-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TwoSiteGates
public import PercolationRSW.InfiniteVolume
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

/-!
# Planar Geometry Bridges on Periodic Triangulations

Proves the pure Euclidean and lattice-geometry facts on `PeriodicTriangulation` directly from
`Defs.lean`.
1. `PeriodicTriangulation.dMax_pos`: `0 < T.dMax`.
2. `PeriodicTriangulation.ballVertsFinset` & `annulusVertsFinset`: every bounded Euclidean ball
   (resp. annulus) contains only finitely many non-isolated primal vertices (via Cramer's rule
   on the rank-two lattice `v₁, v₂`).
3. `dependsOnFinset_annulusCircuit` & `dependsOnFinset_armEvent`: exact finite-support dependence
   of annulus circuits and bulk arm events.
4. `PeriodicTriangulation.disjoint_closedSeg_of_disjoint_endpoints`: two primal edges with no
   shared vertex have disjoint closed segments (proved from `edges_planar`, `edge_two_faces`,
   `tri_pos_area`, `openTri_disjoint`, `pos_injective`).
5. `disjoint_arm_annulusCircuit`: a separating `(!c)`-circuit inside `B(x, R') \ B(x, r')`
   (`r + d_max < r'`, `R' + d_max < R`) is disjoint from any `c`-colored 1-arm across
   `B(x, R) \ B(x, r)`.
6. `one_arm_decay_from_annulus_circuits`: full end-to-end proof of **Proposition 2.14(1)**
   (`α₁(r, R) ≤ C (r / R)^{c₁}` for all `1 ≤ r ≤ R`) from uniform annulus-circuit probabilities.
-/

namespace PercolationRSW

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. Positive Diameter and Finite Ball / Annulus Vertex Sets -/

/-- Every triangle in `T` has positive diameter, hence `0 < T.dMax`. -/
theorem PeriodicTriangulation.dMax_pos (T : PeriodicTriangulation) : 0 < T.dMax := by
  rcases T.fundFaces_nonempty with ⟨t₀, _⟩
  have harea := T.tri_pos_area t₀
  have hne : T.pos (T.triVerts t₀ 1) ≠ T.pos (T.triVerts t₀ 0) := by
    intro h
    have : triSignedArea (fun j => T.pos (T.triVerts t₀ j)) = 0 := by
      unfold triSignedArea; simp [h]
    linarith
  have hpos : 0 < ‖T.pos (T.triVerts t₀ 1) - T.pos (T.triVerts t₀ 0)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact lt_of_lt_of_le hpos (T.tri_vertex_dist_le_dMax t₀ 1 0)

/-- Every vertex incident to an edge in `T.G` is a vertex of some triangle `t : T.F`. -/
lemma PeriodicTriangulation.mem_triVerts_of_adj (T : PeriodicTriangulation) {u v : T.V}
    (hadj : T.G.Adj u v) : ∃ (t : T.F) (j : Fin 3), T.triVerts t j = u := by
  obtain ⟨⟨t, j⟩, ⟨h1, _⟩, _⟩ := T.edge_two_faces hadj
  exact ⟨t, j + 1, h1⟩

/-- Every edge of `T.G` has Euclidean length at most `T.dMax`. -/
lemma PeriodicTriangulation.edge_dist_le_dMax (T : PeriodicTriangulation) {u v : T.V}
    (hadj : T.G.Adj u v) : ‖T.pos u - T.pos v‖ ≤ T.dMax := by
  obtain ⟨⟨t, j⟩, ⟨h1, h2⟩, _⟩ := T.edge_two_faces hadj
  rw [← h1, ← h2]
  exact T.tri_vertex_dist_le_dMax t (j + 1) (j + 2)

/-- Cramer's-rule bound: if `‖a.1 * v₁ + a.2 * v₂‖ ≤ B`, then `|a.1|` and `|a.2|` are bounded
by `B * (|v₁.re| + |v₁.im| + |v₂.re| + |v₂.im|) / |det(v₁, v₂)|`. -/
private lemma lattice_coords_bound (T : PeriodicTriangulation) (a : ℤ × ℤ) {B : ℝ}
    (hB : ‖(a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂‖ ≤ B) :
    let det := |T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re|
    let Mv := |T.v₁.re| + |T.v₁.im| + |T.v₂.re| + |T.v₂.im|
    |(a.1 : ℝ)| ≤ B * Mv / det ∧ |(a.2 : ℝ)| ≤ B * Mv / det := by
  intro det Mv
  set z : ℂ := (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂
  have hdet_pos : 0 < det := abs_pos.mpr T.lattice_indep
  have hzr : |z.re| ≤ B := le_trans (Complex.abs_re_le_norm z) hB
  have hzi : |z.im| ≤ B := le_trans (Complex.abs_im_le_norm z) hB
  have hzre : z.re = (a.1 : ℝ) * T.v₁.re + (a.2 : ℝ) * T.v₂.re := by simp [z]
  have hzim : z.im = (a.1 : ℝ) * T.v₁.im + (a.2 : ℝ) * T.v₂.im := by simp [z]
  have h1 : (a.1 : ℝ) * (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re) =
      z.re * T.v₂.im - z.im * T.v₂.re := by rw [hzre, hzim]; ring
  have h2 : (a.2 : ℝ) * (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re) =
      T.v₁.re * z.im - T.v₁.im * z.re := by rw [hzre, hzim]; ring
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg z) hB
  constructor
  · rw [le_div_iff₀ hdet_pos, ← abs_mul, h1]
    calc |z.re * T.v₂.im - z.im * T.v₂.re|
        ≤ |z.re * T.v₂.im| + |z.im * T.v₂.re| := abs_sub _ _
      _ = |z.re| * |T.v₂.im| + |z.im| * |T.v₂.re| := by rw [abs_mul, abs_mul]
      _ ≤ B * |T.v₂.im| + B * |T.v₂.re| := by nlinarith [abs_nonneg T.v₂.im, abs_nonneg T.v₂.re]
      _ ≤ B * Mv := by
          have : |T.v₂.im| + |T.v₂.re| ≤ Mv := by
            simp only [Mv]; linarith [abs_nonneg T.v₁.re, abs_nonneg T.v₁.im]
          nlinarith
  · rw [le_div_iff₀ hdet_pos, ← abs_mul, h2]
    calc |T.v₁.re * z.im - T.v₁.im * z.re|
        ≤ |T.v₁.re * z.im| + |T.v₁.im * z.re| := abs_sub _ _
      _ = |T.v₁.re| * |z.im| + |T.v₁.im| * |z.re| := by rw [abs_mul, abs_mul]
      _ ≤ |T.v₁.re| * B + |T.v₁.im| * B := by nlinarith [abs_nonneg T.v₁.re, abs_nonneg T.v₁.im]
      _ ≤ B * Mv := by
          have : |T.v₁.re| + |T.v₁.im| ≤ Mv := by
            simp only [Mv]; linarith [abs_nonneg T.v₂.re, abs_nonneg T.v₂.im]
          nlinarith

/-- Explicit finite set of ALL triangle vertices (hence all non-isolated vertices of `T.G`) lying
in the closed Euclidean ball `{v | ‖T.pos v - x‖ ≤ M}`. -/
noncomputable def PeriodicTriangulation.ballVertsFinset (T : PeriodicTriangulation)
    (x : ℂ) (M : ℝ) : Finset T.V := by
  classical
  let R₀ : ℝ := T.fundFaces.sup' T.fundFaces_nonempty
    (fun t => max (‖T.pos (T.triVerts t 0)‖)
                  (max (‖T.pos (T.triVerts t 1)‖) (‖T.pos (T.triVerts t 2)‖)))
  let B : ℝ := max M 0 + ‖x‖ + R₀
  let det := |T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re|
  let Mv := |T.v₁.re| + |T.v₁.im| + |T.v₂.re| + |T.v₂.im|
  let K : ℤ := Int.ceil (B * Mv / det)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  let allV : Finset T.V :=
    box.biUnion fun a => T.fundFaces.biUnion fun t₀ =>
      (Finset.univ : Finset (Fin 3)).image fun j => T.shiftV a (T.triVerts t₀ j)
  exact allV.filter (fun v => ‖T.pos v - x‖ ≤ M)

lemma PeriodicTriangulation.mem_ballVertsFinset_of_triVert (T : PeriodicTriangulation)
    (x : ℂ) (M : ℝ) {v : T.V} {t : T.F} {j : Fin 3}
    (hv : T.triVerts t j = v) (hdist : ‖T.pos v - x‖ ≤ M) :
    v ∈ T.ballVertsFinset x M := by
  classical
  unfold PeriodicTriangulation.ballVertsFinset
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, hdist⟩
  obtain ⟨⟨a, t₀⟩, ⟨ht₀_mem, hshift⟩, _⟩ := T.fundFaces_tile t
  have hv_eq : T.shiftV a (T.triVerts t₀ j) = v := by
    rw [← T.shiftF_verts, hshift, hv]
  let R₀ : ℝ := T.fundFaces.sup' T.fundFaces_nonempty
    (fun t => max (‖T.pos (T.triVerts t 0)‖)
                  (max (‖T.pos (T.triVerts t 1)‖) (‖T.pos (T.triVerts t 2)‖)))
  have hnorm_t₀ : ‖T.pos (T.triVerts t₀ j)‖ ≤ R₀ := by
    have h1 : ‖T.pos (T.triVerts t₀ j)‖ ≤
        max (‖T.pos (T.triVerts t₀ 0)‖)
            (max (‖T.pos (T.triVerts t₀ 1)‖) (‖T.pos (T.triVerts t₀ 2)‖)) := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans h1 (Finset.le_sup' (f := fun t => max (‖T.pos (T.triVerts t 0)‖)
      (max (‖T.pos (T.triVerts t 1)‖) (‖T.pos (T.triVerts t 2)‖))) ht₀_mem)
  have hpos_v : T.pos v = T.pos (T.triVerts t₀ j) + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ := by
    rw [← hv_eq, T.shiftV_pos]
  have hlat_eq : (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ =
      (T.pos v - x) + x - T.pos (T.triVerts t₀ j) := by rw [hpos_v]; ring
  have hlat_le : ‖(a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂‖ ≤ max M 0 + ‖x‖ + R₀ := by
    rw [hlat_eq]
    have h1 : ‖(T.pos v - x) + x - T.pos (T.triVerts t₀ j)‖ ≤
        ‖(T.pos v - x) + x‖ + ‖T.pos (T.triVerts t₀ j)‖ := norm_sub_le _ _
    have h2 : ‖(T.pos v - x) + x‖ ≤ ‖T.pos v - x‖ + ‖x‖ := norm_add_le _ _
    have hM : ‖T.pos v - x‖ ≤ max M 0 := le_trans hdist (le_max_left _ _)
    linarith
  obtain ⟨ha1, ha2⟩ := lattice_coords_bound T a hlat_le
  set K : ℤ := Int.ceil ((max M 0 + ‖x‖ + R₀) *
      (|T.v₁.re| + |T.v₁.im| + |T.v₂.re| + |T.v₂.im|) /
      |T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re|)
  have hleK : ∀ z : ℤ, |(z : ℝ)| ≤ (max M 0 + ‖x‖ + R₀) *
      (|T.v₁.re| + |T.v₁.im| + |T.v₂.re| + |T.v₂.im|) /
      |T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re| → -K ≤ z ∧ z ≤ K := by
    intro z hz
    have hzK : |(z : ℝ)| ≤ (K : ℝ) := le_trans hz (Int.le_ceil _)
    have hpair := abs_le.mp hzK
    constructor
    · exact_mod_cast hpair.1
    · exact_mod_cast hpair.2
  exact ⟨a, ⟨hleK a.1 ha1, hleK a.2 ha2⟩, t₀, ht₀_mem, j, hv_eq⟩

lemma PeriodicTriangulation.mem_ballVertsFinset_of_adj (T : PeriodicTriangulation)
    (x : ℂ) (M : ℝ) {u v : T.V} (hadj : T.G.Adj u v) (hdist : ‖T.pos u - x‖ ≤ M) :
    u ∈ T.ballVertsFinset x M := by
  obtain ⟨t, j, htj⟩ := T.mem_triVerts_of_adj hadj
  exact T.mem_ballVertsFinset_of_triVert x M htj hdist

/-- Finite set of all non-isolated vertices of `T` in the half-open Euclidean annulus
`r ≤ ‖T.pos v - x‖ < R`. -/
noncomputable def PeriodicTriangulation.annulusVertsFinset (T : PeriodicTriangulation)
    (x : ℂ) (r R : ℝ) : Finset T.V := by
  classical
  exact (T.ballVertsFinset x R).filter (fun v => r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R)

/-- `AnnulusCircuitEvent T c x r R` depends only on `T.annulusVertsFinset x r R`. -/
theorem dependsOnFinset_annulusCircuit (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (r R : ℝ) :
    DependsOnFinset (AnnulusCircuitEvent T c x r R) (T.annulusVertsFinset x r R) := by
  classical
  intro ω ω' hEq
  have hdir : ∀ (ω₁ ω₂ : T.V → Bool),
      (∀ v ∈ T.annulusVertsFinset x r R, ω₁ v = ω₂ v) →
      ω₁ ∈ AnnulusCircuitEvent T c x r R → ω₂ ∈ AnnulusCircuitEvent T c x r R := by
    intro ω₁ ω₂ hE ⟨cyc, hlen, hnodup, hadj, hcol, hsep⟩
    refine ⟨cyc, hlen, hnodup, hadj, ?_, hsep⟩
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hnb := hadj ⟨k, hk⟩
    have hv_spec := hcol cyc[k] hv
    have hv_mem : cyc[k] ∈ T.annulusVertsFinset x r R := by
      unfold PeriodicTriangulation.annulusVertsFinset
      refine Finset.mem_filter.mpr ⟨?_, hv_spec.2.1, hv_spec.2.2⟩
      exact T.mem_ballVertsFinset_of_adj x R hnb (le_of_lt hv_spec.2.2)
    rw [← hE _ hv_mem]
    exact hv_spec
  exact ⟨hdir ω ω' hEq, hdir ω' ω (fun v hv => (hEq v hv).symm)⟩

/-- `armEvent T word x r R` depends only on `T.ballVertsFinset x (max r R + 2 * T.dMax)`. -/
theorem dependsOnFinset_armEvent (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (x : ℂ) (r R : ℝ) :
    DependsOnFinset (armEvent T word x r R) (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  have hd : 0 ≤ T.dMax := T.dMax_nonneg
  intro ω ω' hEq
  have hdir : ∀ (ω₁ ω₂ : T.V → Bool),
      (∀ v ∈ T.ballVertsFinset x (max r R + 2 * T.dMax), ω₁ v = ω₂ v) →
      ω₁ ∈ armEvent T word x r R → ω₂ ∈ armEvent T word x r R := by
    intro ω₁ ω₂ hE ⟨arms, shift, harms, hdisj, hang⟩
    refine ⟨arms, shift, ?_, hdisj, hang⟩
    intro i
    rcases harms i with ⟨hlen, hnodup, hwalk, hcol, hint, hstart, hend⟩
    refine ⟨hlen, hnodup, hwalk, ?_, hint, hstart, hend⟩
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hadj : ∃ w, T.G.Adj (arms i)[k] w := by
      by_cases hk1 : k + 1 < (arms i).length
      · exact ⟨(arms i)[k + 1], hwalk k hk1⟩
      · have hkeq : k - 1 + 1 = k := by omega
        exact ⟨(arms i)[k - 1]'(by omega), by
          have hstep := (hwalk (k - 1) (by omega)).symm
          simpa [hkeq] using hstep⟩
    have h0_le : ‖T.pos (arms i)[0] - x‖ ≤ r + T.dMax := by
      rcases hstart with ⟨u, hu_eq | hu_adj, hu_lt⟩
      · rw [← hu_eq]; linarith
      · have hed := T.edge_dist_le_dMax hu_adj.symm
        have htri : ‖T.pos (arms i)[0] - x‖ ≤
            ‖T.pos (arms i)[0] - T.pos u‖ + ‖T.pos u - x‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (T.pos (arms i)[0] - T.pos u) (T.pos u - x)
        linarith
    have hdist : ‖T.pos (arms i)[k] - x‖ ≤ max r R + 2 * T.dMax := by
      by_cases hk0 : k = 0
      · subst hk0; linarith [le_max_left r R]
      · by_cases hk1 : k + 1 < (arms i).length
        · have hmid := (hint k (by omega) hk1).2
          linarith [le_max_right r R]
        · -- `k = (arms i).length - 1`: adjacent to `k - 1`
          have hk_eq : k = (arms i).length - 1 := by omega
          have hed := T.edge_dist_le_dMax (hwalk (k - 1) (by omega)).symm
          have htri : ‖T.pos (arms i)[k] - x‖ ≤
              ‖T.pos (arms i)[k] - T.pos (arms i)[k - 1]‖ + ‖T.pos (arms i)[k - 1] - x‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (T.pos (arms i)[k] - T.pos (arms i)[k - 1])
                (T.pos (arms i)[k - 1] - x)
          have hed' : ‖T.pos (arms i)[k] - T.pos (arms i)[k - 1]‖ ≤ T.dMax := by
            have hksub : k - 1 + 1 = k := by omega
            simpa [hksub] using hed
          by_cases hk10 : k - 1 = 0
          · have hprev : ‖T.pos (arms i)[k - 1] - x‖ ≤ r + T.dMax := by
              simpa [hk10] using h0_le
            linarith [le_max_left r R]
          · have hprev := (hint (k - 1) (by omega) (by omega)).2
            linarith [le_max_right r R]
    rcases hadj with ⟨w, hw⟩
    have hv_mem : (arms i)[k] ∈ T.ballVertsFinset x (max r R + 2 * T.dMax) :=
      T.mem_ballVertsFinset_of_adj x _ hw hdist
    rw [← hE _ hv_mem]
    exact hcol _ hv
  exact ⟨hdir ω ω' hEq, hdir ω' ω (fun v hv => (hEq v hv).symm)⟩

/-! ### 2. Straight-Edge Planarity: Disjoint-Endpoint Edges Have Disjoint Closed Segments -/

/-- 2D real cross product `det(z, w) = z.re * w.im - z.im * w.re`. -/
private def cross2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private lemma triSignedArea_cyclic (v : Fin 3 → ℂ) (j : Fin 3) :
    triSignedArea v = cross2 (v (j + 2) - v (j + 1)) (v j - v (j + 1)) / 2 := by
  unfold triSignedArea cross2
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
    Complex.sub_re, Complex.sub_im] <;> ring

private lemma barycentric_mem_openTriangle {v : Fin 3 → ℂ} {p : ℂ} (j : Fin 3)
    (harea : 0 < triSignedArea v)
    (ha : 0 < cross2 (v (j + 2) - v (j + 1)) (p - v (j + 1)))
    (hb : 0 < cross2 (v j - v (j + 2)) (p - v (j + 2)))
    (hc : 0 < cross2 (v (j + 1) - v j) (p - v j)) :
    p ∈ openTriangle v := by
  set D : ℝ := 2 * triSignedArea v
  have hD : 0 < D := by linarith
  let α : ℝ := cross2 (v (j + 2) - v (j + 1)) (p - v (j + 1)) / D
  let β : ℝ := cross2 (v j - v (j + 2)) (p - v (j + 2)) / D
  let γ : ℝ := cross2 (v (j + 1) - v j) (p - v j) / D
  have hα : 0 < α := div_pos ha hD
  have hβ : 0 < β := div_pos hb hD
  have hγ : 0 < γ := div_pos hc hD
  have hsum : α + β + γ = 1 := by
    simp only [α, β, γ]
    rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hD)]
    simp only [D, triSignedArea_cyclic v j, cross2, Complex.sub_re, Complex.sub_im]
    ring
  have hp_eq : p = (α : ℂ) * v j + (β : ℂ) * v (j + 1) + (γ : ℂ) * v (j + 2) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hre : (α * (v j).re + β * (v (j + 1)).re + γ * (v (j + 2)).re) * D = p.re * D := by
        simp only [α, β, γ]
        field_simp [ne_of_gt hD]
        simp only [D, triSignedArea_cyclic v j, cross2, Complex.sub_re, Complex.sub_im]
        ring
      exact (mul_right_cancel₀ (ne_of_gt hD) hre).symm
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      have him : (α * (v j).im + β * (v (j + 1)).im + γ * (v (j + 2)).im) * D = p.im * D := by
        simp only [α, β, γ]
        field_simp [ne_of_gt hD]
        simp only [D, triSignedArea_cyclic v j, cross2, Complex.sub_re, Complex.sub_im]
        ring
      exact (mul_right_cancel₀ (ne_of_gt hD) him).symm
  -- Reorder `(α, β, γ)` to indices `(0, 1, 2)` by `fin_cases j`!
  fin_cases j
  · exact ⟨α, β, γ, hα, hβ, hγ, hsum, by simpa using hp_eq⟩
  · exact ⟨γ, α, β, hγ, hα, hβ, by linarith, by
      simp only [Fin.mk_one, Fin.reduceAdd] at hp_eq; rw [hp_eq]; ring⟩
  · exact ⟨β, γ, α, hβ, hγ, hα, by linarith, by
      simp only [Fin.reduceFinMk, Fin.reduceAdd] at hp_eq; rw [hp_eq]; ring⟩

/-- No vertex `v` of a triangle in `T` can lie in the open segment `openSeg (pos u) (pos w)`
of any primal edge `(u, w)` of `T.G`. -/
lemma PeriodicTriangulation.vertex_not_mem_openSeg (T : PeriodicTriangulation)
    {v u w : T.V} {t : T.F} {jv : Fin 3} (hv : T.triVerts t jv = v)
    (huw : T.G.Adj u w) :
    T.pos v ∉ openSeg (T.pos u) (T.pos w) := by
  rintro ⟨s, hs0, hs1, hpos_v⟩
  -- Let `t₁` be the triangle with oriented edge `(u, w)` and `t₂` with oriented edge `(w, u)`.
  obtain ⟨⟨t₁, j₁⟩, ⟨h1u, h1w⟩, _⟩ := T.edge_two_faces huw
  obtain ⟨⟨t₂, j₂⟩, ⟨h2w, h2u⟩, _⟩ := T.edge_two_faces huw.symm
  -- Check cross product of the other two vertices of `t` with `(pos w - pos u)`!
  let b : ℂ := T.pos (T.triVerts t (jv + 1))
  let c : ℂ := T.pos (T.triVerts t (jv + 2))
  have harea_t := T.tri_pos_area t
  have hcr_nonzero : cross2 (T.pos w - T.pos u) (b - T.pos u) ≠ 0 ∨
      cross2 (T.pos w - T.pos u) (c - T.pos u) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hb0, hc0⟩
    have hvu : T.pos v - T.pos u = (s : ℂ) * (T.pos w - T.pos u) := by
      rw [hpos_v]; push_cast; ring
    have hbv : cross2 (T.pos w - T.pos u) (b - T.pos v) = 0 := by
      have : b - T.pos v = (b - T.pos u) - (T.pos v - T.pos u) := by ring
      rw [this, hvu]
      simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hb0 ⊢
      linarith
    have hcv : cross2 (T.pos w - T.pos u) (c - T.pos v) = 0 := by
      have : c - T.pos v = (c - T.pos u) - (T.pos v - T.pos u) := by ring
      rw [this, hvu]
      simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hc0 ⊢
      linarith
    -- Since `pos w ≠ pos u` (by `huw.ne` and `pos_injective`), both `b - pos v` and `c - pos v`
    -- are parallel to `pos w - pos u`, forcing `triSignedArea t = 0`!
    have hwu : T.pos w - T.pos u ≠ 0 := sub_ne_zero.mpr fun h => huw.ne (T.pos_injective h.symm)
    have htri0 : triSignedArea (T.triPos t) = 0 := by
      rw [triSignedArea_cyclic (T.triPos t) jv]
      have hbv' : (T.pos w - T.pos u).re * (b - T.pos v).im =
          (T.pos w - T.pos u).im * (b - T.pos v).re := by
        unfold cross2 at hbv; linarith
      have hcv' : (T.pos w - T.pos u).re * (c - T.pos v).im =
          (T.pos w - T.pos u).im * (c - T.pos v).re := by
        unfold cross2 at hcv; linarith
      have hcr_eq : cross2 (T.triPos t (jv + 2) - T.triPos t (jv + 1))
          (T.triPos t jv - T.triPos t (jv + 1)) = cross2 (b - T.pos v) (c - T.pos v) := by
        simp only [PeriodicTriangulation.triPos, hv, b, c, cross2, Complex.sub_re, Complex.sub_im]
        ring
      rw [hcr_eq]
      have hne_or : (T.pos w - T.pos u).re ≠ 0 ∨ (T.pos w - T.pos u).im ≠ 0 := by
        by_contra h0; push Not at h0
        exact hwu (Complex.ext h0.1 h0.2)
      have hzero : cross2 (b - T.pos v) (c - T.pos v) = 0 := by
        rcases hne_or with hr | hi
        · apply mul_left_cancel₀ hr
          have : (T.pos w - T.pos u).re * cross2 (b - T.pos v) (c - T.pos v) =
              (b - T.pos v).re * ((T.pos w - T.pos u).re * (c - T.pos v).im) -
              (c - T.pos v).re * ((T.pos w - T.pos u).re * (b - T.pos v).im) := by
            unfold cross2; ring
          rw [this, hcv', hbv']; ring
        · apply mul_left_cancel₀ hi
          have : (T.pos w - T.pos u).im * cross2 (b - T.pos v) (c - T.pos v) =
              (c - T.pos v).im * ((T.pos w - T.pos u).im * (b - T.pos v).re) -
              (b - T.pos v).im * ((T.pos w - T.pos u).im * (c - T.pos v).re) := by
            unfold cross2; ring
          rw [this, ← hbv', ← hcv']; ring
      rw [hzero]; ring
    exact (ne_of_gt harea_t) htri0
  -- Helper: if some triangle `t'` has oriented edge `(u', w')` with `pos v = (1 - s') pos u' + s' pos w'`
  -- (`0 < s' < 1`) and `cross2 (pos w' - pos u') (b' - pos u') > 0` for one of `{b, c}`,
  -- we construct `p ∈ openTriangle t ∩ openTriangle t'`, forcing `t = t'` and contradiction!
  have hcontra_side : ∀ (t' : T.F) (j' : Fin 3) (u' w' : T.V) (s' : ℝ),
      0 < s' → s' < 1 →
      T.triVerts t' (j' + 1) = u' → T.triVerts t' (j' + 2) = w' →
      T.pos v = ((1 - s' : ℝ) : ℂ) * T.pos u' + (s' : ℂ) * T.pos w' →
      (0 < cross2 (T.pos w' - T.pos u') (b - T.pos u') ∨
       0 < cross2 (T.pos w' - T.pos u') (c - T.pos u')) → False := by
    intro t' j' u' w' s' hs'0 hs'1 htu htw hpos' hpos_cr
    -- Let `d₁, d₂` be `{b, c}` ordered so `0 < cross2 (pos w' - pos u') (d₁ - pos u')`
    have hdir : ∃ (p : ℂ), p ∈ openTriangle (T.triPos t) ∧ p ∈ openTriangle (T.triPos t') := by
      -- For `ε ∈ (0, 1/4)`, take `p(ε) = (1 - ε - ε²) pos v + ε d₁ + ε² d₂ ∈ openTriangle t`
      have hchoose : ∃ d₁ d₂ : ℂ,
          (∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
            (((1 - ε - ε ^ 2 : ℝ) : ℂ) * T.pos v + (ε : ℂ) * d₁ + ((ε ^ 2 : ℝ) : ℂ) * d₂) ∈
              openTriangle (T.triPos t)) ∧
          0 < cross2 (T.pos w' - T.pos u') (d₁ - T.pos u') := by
        rcases hpos_cr with hbpos | hcpos
        · refine ⟨b, c, fun ε hε0 hε1 => ?_, hbpos⟩
          fin_cases jv
          · exact ⟨1 - ε - ε ^ 2, ε, ε ^ 2, by nlinarith, hε0, by positivity, by ring, by
              rw [← hv]; simp only [PeriodicTriangulation.triPos, b, c, Fin.zero_eta, Fin.reduceAdd]⟩
          · exact ⟨ε ^ 2, 1 - ε - ε ^ 2, ε, by positivity, by nlinarith, hε0, by ring, by
              rw [← hv]; simp only [PeriodicTriangulation.triPos, b, c, Fin.mk_one, Fin.reduceAdd]; ring⟩
          · exact ⟨ε, ε ^ 2, 1 - ε - ε ^ 2, hε0, by positivity, by nlinarith, by ring, by
              rw [← hv]; simp only [PeriodicTriangulation.triPos, b, c, Fin.reduceFinMk, Fin.reduceAdd]; ring⟩
        · refine ⟨c, b, fun ε hε0 hε1 => ?_, hcpos⟩
          fin_cases jv
          · exact ⟨1 - ε - ε ^ 2, ε ^ 2, ε, by nlinarith, by positivity, hε0, by ring, by
              rw [← hv]; simp only [PeriodicTriangulation.triPos, b, c, Fin.zero_eta, Fin.reduceAdd]; ring⟩
          · exact ⟨ε, 1 - ε - ε ^ 2, ε ^ 2, hε0, by nlinarith, by positivity, by ring, by
              rw [← hv]; simp only [PeriodicTriangulation.triPos, b, c, Fin.mk_one, Fin.reduceAdd]; ring⟩
          · exact ⟨ε ^ 2, ε, 1 - ε - ε ^ 2, by positivity, hε0, by nlinarith, by ring, by
              rw [← hv]; simp only [PeriodicTriangulation.triPos, b, c, Fin.reduceFinMk, Fin.reduceAdd]; ring⟩
      rcases hchoose with ⟨d₁, d₂, hp_in_t, hd₁_pos⟩
      let a' : ℂ := T.pos (T.triVerts t' j')
      have harea_t' : 0 < triSignedArea (T.triPos t') := T.tri_pos_area t'
      have hD' : 0 < 2 * triSignedArea (T.triPos t') := by linarith
      have hcr_a' : cross2 (T.pos w' - T.pos u') (a' - T.pos u') = 2 * triSignedArea (T.triPos t') := by
        rw [triSignedArea_cyclic (T.triPos t') j']
        simp only [PeriodicTriangulation.triPos, htu, htw, a']
        ring
      -- Evaluate the three `t'`-cross-products at `p(ε)`!
      let C₁ : ℝ := cross2 (T.pos w' - T.pos u') (d₁ - T.pos u')
      let C₂ : ℝ := cross2 (T.pos w' - T.pos u') (d₂ - T.pos u')
      let K₁ : ℝ := |cross2 (a' - T.pos w') (d₁ - T.pos v)| + |cross2 (a' - T.pos w') (d₂ - T.pos v)|
      let K₂ : ℝ := |cross2 (T.pos u' - a') (d₁ - T.pos v)| + |cross2 (T.pos u' - a') (d₂ - T.pos v)|
      -- Choose small `ε > 0`:
      let ε : ℝ := min (1 / 8)
        (min (C₁ / (2 * (|C₂| + 1)))
          (min ((1 - s') * (2 * triSignedArea (T.triPos t')) / (2 * (K₁ + 1)))
               (s' * (2 * triSignedArea (T.triPos t')) / (2 * (K₂ + 1)))))
      have hε_pos : 0 < ε := by
        apply lt_min (by norm_num)
        apply lt_min (div_pos hd₁_pos (by positivity))
        apply lt_min
        · exact div_pos (mul_pos (by linarith) hD') (by positivity)
        · exact div_pos (mul_pos hs'0 hD') (by positivity)
      have hε_lt : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_le1 : ε ≤ C₁ / (2 * (|C₂| + 1)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le2 : ε ≤ (1 - s') * (2 * triSignedArea (T.triPos t')) / (2 * (K₁ + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hε_le3 : ε ≤ s' * (2 * triSignedArea (T.triPos t')) / (2 * (K₂ + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      set p : ℂ := ((1 - ε - ε ^ 2 : ℝ) : ℂ) * T.pos v + (ε : ℂ) * d₁ + ((ε ^ 2 : ℝ) : ℂ) * d₂
      refine ⟨p, hp_in_t ε hε_pos hε_lt, ?_⟩
      apply barycentric_mem_openTriangle (v := T.triPos t') j' harea_t'
      · -- `0 < cross2 (pos w' - pos u') (p - pos u')`
        have hcr_v0 : cross2 (T.pos w' - T.pos u') (T.pos v - T.pos u') = 0 := by
          rw [hpos']; unfold cross2
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          ring
        have hcr_p : cross2 (T.triPos t' (j' + 2) - T.triPos t' (j' + 1))
            (p - T.triPos t' (j' + 1)) = ε * C₁ + ε ^ 2 * C₂ := by
          simp only [PeriodicTriangulation.triPos, htu, htw, p, C₁, C₂, cross2,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          have hv0 : (T.pos w' - T.pos u').re * (T.pos v - T.pos u').im -
              (T.pos w' - T.pos u').im * (T.pos v - T.pos u').re = 0 := hcr_v0
          simp only [Complex.sub_re, Complex.sub_im] at hv0
          linear_combination (1 - ε - ε ^ 2) * hv0
        rw [hcr_p]
        have h1 : ε * (|C₂| + 1) ≤ C₁ / 2 := by
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C₂| + 1))).mp hε_le1
          linarith
        have h2 : |ε ^ 2 * C₂| ≤ ε * (|C₂| + 1) * ε := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
          nlinarith [abs_nonneg C₂]
        have h3 : -(ε ^ 2 * C₂) ≤ |ε ^ 2 * C₂| := neg_le_abs _
        nlinarith [le_abs_self C₂]
      · -- `0 < cross2 (a' - pos w') (p - pos w')`
        have hcr_vw : cross2 (a' - T.pos w') (T.pos v - T.pos w') =
            (1 - s') * (2 * triSignedArea (T.triPos t')) := by
          rw [← hcr_a', hpos']; unfold cross2
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          ring
        have hcr_p : cross2 (T.triPos t' j' - T.triPos t' (j' + 2))
            (p - T.triPos t' (j' + 2)) =
            (1 - s') * (2 * triSignedArea (T.triPos t')) +
            ε * cross2 (a' - T.pos w') (d₁ - T.pos v) +
            ε ^ 2 * cross2 (a' - T.pos w') (d₂ - T.pos v) := by
          rw [← hcr_vw]
          simp only [PeriodicTriangulation.triPos, htw, a', p, cross2,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          ring
        rw [hcr_p]
        have h1 : ε * (K₁ + 1) ≤ (1 - s') * (2 * triSignedArea (T.triPos t')) / 2 := by
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K₁ + 1))).mp hε_le2
          linarith
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        have ha1 : -cross2 (a' - T.pos w') (d₁ - T.pos v) ≤ |cross2 (a' - T.pos w') (d₁ - T.pos v)| :=
          neg_le_abs _
        have ha2 : -cross2 (a' - T.pos w') (d₂ - T.pos v) ≤ |cross2 (a' - T.pos w') (d₂ - T.pos v)| :=
          neg_le_abs _
        have hK1_nn : 0 ≤ K₁ := by positivity
        nlinarith [abs_nonneg (cross2 (a' - T.pos w') (d₂ - T.pos v))]
      · -- `0 < cross2 (pos u' - a') (p - a')`
        have hcr_va : cross2 (T.pos u' - a') (T.pos v - a') =
            s' * (2 * triSignedArea (T.triPos t')) := by
          rw [← hcr_a', hpos']; unfold cross2
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          ring
        have hcr_p : cross2 (T.triPos t' (j' + 1) - T.triPos t' j')
            (p - T.triPos t' j') =
            s' * (2 * triSignedArea (T.triPos t')) +
            ε * cross2 (T.pos u' - a') (d₁ - T.pos v) +
            ε ^ 2 * cross2 (T.pos u' - a') (d₂ - T.pos v) := by
          rw [← hcr_va]
          simp only [PeriodicTriangulation.triPos, htu, a', p, cross2,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          ring
        rw [hcr_p]
        have h1 : ε * (K₂ + 1) ≤ s' * (2 * triSignedArea (T.triPos t')) / 2 := by
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K₂ + 1))).mp hε_le3
          linarith
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        have ha1 : -cross2 (T.pos u' - a') (d₁ - T.pos v) ≤ |cross2 (T.pos u' - a') (d₁ - T.pos v)| :=
          neg_le_abs _
        have ha2 : -cross2 (T.pos u' - a') (d₂ - T.pos v) ≤ |cross2 (T.pos u' - a') (d₂ - T.pos v)| :=
          neg_le_abs _
        have hK2_nn : 0 ≤ K₂ := by positivity
        nlinarith [abs_nonneg (cross2 (T.pos u' - a') (d₂ - T.pos v))]
    rcases hdir with ⟨p, hpt, hpt'⟩
    have htt' : t = t' := by
      by_contra hne
      exact Set.disjoint_left.mp (T.openTri_disjoint t t' hne) hpt hpt'
    subst htt'
    -- So `v = T.triVerts t jv` is one of `u', w', T.triVerts t j'`!
    have hcr_v0 : cross2 (T.pos w' - T.pos u') (T.pos v - T.pos u') = 0 := by
      rw [hpos']; unfold cross2
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    have hcases : jv = j' ∨ jv = j' + 1 ∨ jv = j' + 2 := by
      fin_cases jv <;> fin_cases j' <;> decide
    rcases hcases with rfl | rfl | rfl
    · -- `v = T.triVerts t j'`: contradicts `tri_pos_area > 0`!
      have harea : 0 < triSignedArea (T.triPos t) := T.tri_pos_area t
      rw [triSignedArea_cyclic (T.triPos t) jv] at harea
      simp only [PeriodicTriangulation.triPos, htu, htw, hv] at harea
      linarith
    · -- `v = u'`: contradicts `s' > 0` and `pos w' ≠ pos u'`!
      have heq : T.pos u' = T.pos v := by rw [← hv, htu]
      have hwu : T.pos w' - T.pos u' ≠ 0 := by
        intro h
        have harea : 0 < triSignedArea (T.triPos t) := T.tri_pos_area t
        rw [triSignedArea_cyclic (T.triPos t) j'] at harea
        simp only [PeriodicTriangulation.triPos, htu, htw, h, cross2,
          Complex.zero_re, Complex.zero_im, zero_mul, sub_self, zero_div] at harea
        linarith
      have h0 : (s' : ℂ) * (T.pos w' - T.pos u') = 0 := by
        calc (s' : ℂ) * (T.pos w' - T.pos u')
            = T.pos v - T.pos u' := by rw [hpos']; push_cast; ring
          _ = 0 := by rw [heq, sub_self]
      rcases mul_eq_zero.mp h0 with hs0' | hwu0
      · exact (ne_of_gt hs'0) (Complex.ofReal_eq_zero.mp hs0')
      · exact hwu hwu0
    · -- `v = w'`: contradicts `s' < 1` and `pos w' ≠ pos u'`!
      have heq : T.pos w' = T.pos v := by rw [← hv, htw]
      have hwu : T.pos w' - T.pos u' ≠ 0 := by
        intro h
        have harea : 0 < triSignedArea (T.triPos t) := T.tri_pos_area t
        rw [triSignedArea_cyclic (T.triPos t) j'] at harea
        simp only [PeriodicTriangulation.triPos, htu, htw, h, cross2,
          Complex.zero_re, Complex.zero_im, zero_mul, sub_self, zero_div] at harea
        linarith
      have h0 : ((1 - s' : ℝ) : ℂ) * (T.pos w' - T.pos u') = 0 := by
        calc ((1 - s' : ℝ) : ℂ) * (T.pos w' - T.pos u')
            = T.pos w' - T.pos v := by rw [hpos']; push_cast; ring
          _ = 0 := by rw [heq, sub_self]
      rcases mul_eq_zero.mp h0 with hs1' | hwu0
      · have : 1 - s' = 0 := Complex.ofReal_eq_zero.mp hs1'
        linarith
      · exact hwu hwu0
  -- Split on sign of the nonzero cross product!
  rcases hcr_nonzero with hbne | hcne
  · rcases lt_or_gt_of_ne hbne with hlt | hgt
    · -- `< 0` for `(u, w)` means `> 0` for `(w, u)` (`t₂`)!
      apply hcontra_side t₂ j₂ w u (1 - s) (by linarith) (by linarith) h2w h2u
      · rw [hpos_v]; push_cast; ring
      · left
        have : cross2 (T.pos u - T.pos w) (b - T.pos w) =
            -cross2 (T.pos w - T.pos u) (b - T.pos u) := by
          unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
        linarith
    · exact hcontra_side t₁ j₁ u w s hs0 hs1 h1u h1w hpos_v (Or.inl hgt)
  · rcases lt_or_gt_of_ne hcne with hlt | hgt
    · apply hcontra_side t₂ j₂ w u (1 - s) (by linarith) (by linarith) h2w h2u
      · rw [hpos_v]; push_cast; ring
      · right
        have : cross2 (T.pos u - T.pos w) (c - T.pos w) =
            -cross2 (T.pos w - T.pos u) (c - T.pos u) := by
          unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
        linarith
    · exact hcontra_side t₁ j₁ u w s hs0 hs1 h1u h1w hpos_v (Or.inr hgt)

/-- Two primal edges of `T.G` with pairwise distinct endpoints have disjoint closed segments! -/
theorem PeriodicTriangulation.disjoint_closedSeg_of_disjoint_endpoints (T : PeriodicTriangulation)
    {u₁ v₁ u₂ v₂ : T.V} (h1 : T.G.Adj u₁ v₁) (h2 : T.G.Adj u₂ v₂)
    (hne11 : u₁ ≠ u₂) (hne12 : u₁ ≠ v₂) (hne21 : v₁ ≠ u₂) (hne22 : v₁ ≠ v₂) :
    Disjoint (closedSeg (T.pos u₁) (T.pos v₁)) (closedSeg (T.pos u₂) (T.pos v₂)) := by
  rw [Set.disjoint_left]
  rintro z ⟨t₁, ht10, ht11, hz1⟩ ⟨t₂, ht20, ht21, hz2⟩
  have hmem_open : ∀ {a b : ℂ} {t : ℝ}, 0 ≤ t → t ≤ 1 →
      ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b = z →
      z = a ∨ z = b ∨ z ∈ openSeg a b := by
    intro a b t h0 h1 hz
    by_cases ht0 : t = 0
    · left; subst ht0; simpa using hz.symm
    · by_cases ht1 : t = 1
      · right; left; subst ht1; simpa using hz.symm
      · right; right; exact ⟨t, lt_of_le_of_ne h0 (Ne.symm ht0), lt_of_le_of_ne h1 ht1, hz.symm⟩
  have h1' := hmem_open ht10 ht11 hz1.symm
  have h2' := hmem_open ht20 ht21 hz2.symm
  obtain ⟨tf1, jf1, htf1⟩ := T.mem_triVerts_of_adj h1
  obtain ⟨tg1, jg1, htg1⟩ := T.mem_triVerts_of_adj h1.symm
  obtain ⟨tf2, jf2, htf2⟩ := T.mem_triVerts_of_adj h2
  obtain ⟨tg2, jg2, htg2⟩ := T.mem_triVerts_of_adj h2.symm
  rcases h1' with rfl | rfl | h1o
  · rcases h2' with h | h | h2o
    · exact hne11 (T.pos_injective h)
    · exact hne12 (T.pos_injective h)
    · exact T.vertex_not_mem_openSeg htf1 h2 h2o
  · rcases h2' with h | h | h2o
    · exact hne21 (T.pos_injective h)
    · exact hne22 (T.pos_injective h)
    · exact T.vertex_not_mem_openSeg htg1 h2 h2o
  · rcases h2' with rfl | rfl | h2o
    · exact T.vertex_not_mem_openSeg htf2 h1 h1o
    · exact T.vertex_not_mem_openSeg htg2 h1 h1o
    · have hne_edge : s(u₁, v₁) ≠ s(u₂, v₂) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hne11 rfl
        · exact hne12 rfl
      exact Set.disjoint_left.mp (T.edges_planar h1 h2 hne_edge) h1o h2o

/-! ### 3. Piecewise-Linear Curve Along a Walk & Arm–Circuit Disjointness -/

/-- Recursive piecewise-linear curve on `[0, 1]` traversing a list of points `l` (`l.length ≥ 2`). -/
noncomputable def plCurve : List ℂ → ℝ → ℂ
  | [], _ => 0
  | [a], _ => a
  | [a, b], t => ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b
  | a :: b :: c :: rest, t =>
      if t ≤ 1 / 2 then ((1 - 2 * t : ℝ) : ℂ) * a + ((2 * t : ℝ) : ℂ) * b
      else plCurve (b :: c :: rest) (2 * t - 1)

lemma plCurve_zero : ∀ (l : List ℂ) (hl : 2 ≤ l.length),
    plCurve l 0 = l[0]'(by omega)
  | [], hl => by simp at hl
  | [_], hl => by simp at hl
  | [a, b], _ => by simp [plCurve]
  | a :: b :: c :: rest, _ => by simp [plCurve]

lemma plCurve_one : ∀ (l : List ℂ) (hl : 2 ≤ l.length),
    plCurve l 1 = l[l.length - 1]'(by omega)
  | [], hl => by simp at hl
  | [_], hl => by simp at hl
  | [a, b], _ => by simp [plCurve]
  | a :: b :: c :: rest, _ => by
    have ih := plCurve_one (b :: c :: rest) (by simp)
    have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [plCurve, hnot, ↓reduceIte]
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h2, ih]
    simp

lemma plCurve_continuousOn : ∀ (l : List ℂ) (_hl : 2 ≤ l.length),
    ContinuousOn (plCurve l) (Set.Icc 0 1)
  | [], hl => by simp at hl
  | [_], hl => by simp at hl
  | [a, b], _ => by
    have hfun : plCurve [a, b] = fun t : ℝ => ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by
      funext t; rfl
    rw [hfun]
    fun_prop
  | a :: b :: c :: rest, _ => by
    have ih := plCurve_continuousOn (b :: c :: rest) (by simp)
    have hEq : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
      ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · rintro ⟨h0, h1⟩; rcases le_total t (1 / 2) with h | h
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    rw [hEq]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · have hc1 : ContinuousOn (fun t : ℝ => ((1 - 2 * t : ℝ) : ℂ) * a + ((2 * t : ℝ) : ℂ) * b)
          (Set.Icc 0 (1 / 2)) := by fun_prop
      exact hc1.congr fun t ht => by simp only [plCurve, ht.2, ↓reduceIte]
    · have hc2 : ContinuousOn (fun t : ℝ => plCurve (b :: c :: rest) (2 * t - 1))
          (Set.Icc (1 / 2) 1) := by
        refine ih.comp (by fun_prop) (fun t ht => ?_)
        simp only [Set.mem_Icc] at ht ⊢
        constructor <;> linarith
      exact hc2.congr fun t ht => by
        by_cases hhalf : t ≤ 1 / 2
        · have ht_eq : t = 1 / 2 := le_antisymm hhalf ht.1
          subst ht_eq
          dsimp only
          have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
          rw [h0, plCurve_zero (b :: c :: rest) (by simp)]
          simp only [plCurve, le_refl, ↓reduceIte, List.getElem_cons_zero]
          norm_num
        · simp only [plCurve, hhalf, ↓reduceIte]

lemma plCurve_mem_seg : ∀ (l : List ℂ) (hl : 2 ≤ l.length) {t : ℝ},
    t ∈ Set.Icc (0 : ℝ) 1 →
    ∃ (k : ℕ) (hk : k + 1 < l.length), plCurve l t ∈ closedSeg l[k] l[k + 1]
  | [], hl, _, _ => by simp at hl
  | [_], hl, _, _ => by simp at hl
  | [a, b], _, t, ht => ⟨0, by simp, ⟨t, ht.1, ht.2, rfl⟩⟩
  | a :: b :: c :: rest, _, t, ht => by
    by_cases hhalf : t ≤ 1 / 2
    · refine ⟨0, by simp, ?_⟩
      simp only [plCurve, hhalf, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ]
      exact ⟨2 * t, by linarith [ht.1], by linarith, rfl⟩
    · have ht' : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      obtain ⟨k, hk, hseg⟩ := plCurve_mem_seg (b :: c :: rest) (by simp) ht'
      refine ⟨k + 1, by simpa using hk, ?_⟩
      simp only [plCurve, hhalf, ↓reduceIte, List.getElem_cons_succ]
      exact hseg

/-- **Arm–Circuit Disjointness**:
Any `(!c)`-colored separating circuit in `B(x, R') \ B(x, r')` with `r + T.dMax < r'` and
`R' + T.dMax < R` is disjoint from the `c`-colored 1-arm event across `B(x, R) \ B(x, r)`. -/
theorem disjoint_arm_annulusCircuit (T : PeriodicTriangulation) (c : Bool) (x : ℂ)
    {r R r' R' : ℝ} (hr : r + T.dMax < r') (hR : R' + T.dMax < R) :
    Disjoint (armEvent T (fun _ : Fin 1 => c) x r R)
             (AnnulusCircuitEvent T (!c) x r' R') := by
  rw [Set.disjoint_left]
  rintro ω ⟨arms, shift, harms, -, -⟩ ⟨cyc, hclen, -, hcadj, hccol, hcsep⟩
  have hl := harms 0
  set l := arms 0
  rcases hl with ⟨hlen, -, hwalk, hcol, -, hstart, hend⟩
  have hcol_c : ∀ v ∈ l, ω v = c := fun v hv => (hcol v hv).1
  -- Endpoints of `l`: `pos l[0] ∈ openDisk x r'` and `pos l[last] ∉ openDisk x R'`!
  have h0_in : T.pos (l[0]'(by omega)) ∈ openDisk x r' := by
    unfold openDisk; simp only [Set.mem_ofPred_eq]
    rcases hstart with ⟨u, hu_eq | hu_adj, hu_lt⟩
    · rw [← hu_eq]; linarith [T.dMax_nonneg]
    · have hed := T.edge_dist_le_dMax hu_adj.symm
      have htri : ‖T.pos (l[0]'(by omega)) - x‖ ≤
          ‖T.pos (l[0]'(by omega)) - T.pos u‖ + ‖T.pos u - x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (T.pos (l[0]'(by omega)) - T.pos u) (T.pos u - x)
      linarith
  have hlast_out : T.pos (l[l.length - 1]'(by omega)) ∉ openDisk x R' := by
    unfold openDisk; simp only [Set.mem_ofPred_eq, not_lt]
    rcases hend with ⟨w, hw_eq | hw_adj, hw_ge⟩
    · rw [← hw_eq]; linarith [T.dMax_nonneg]
    · have hed := T.edge_dist_le_dMax hw_adj
      have htri : ‖T.pos w - x‖ ≤
          ‖T.pos w - T.pos (l[l.length - 1]'(by omega))‖ +
            ‖T.pos (l[l.length - 1]'(by omega)) - x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (T.pos w - T.pos (l[l.length - 1]'(by omega)))
            (T.pos (l[l.length - 1]'(by omega)) - x)
      linarith
  -- Build piecewise-linear curve `γ` along `l.map T.pos`!
  let pts : List ℂ := l.map T.pos
  have hpts_len : 2 ≤ pts.length := by simpa [pts] using hlen
  let γ : ℝ → ℂ := plCurve pts
  have hcont : ContinuousOn γ (Set.Icc 0 1) := plCurve_continuousOn pts hpts_len
  have hγ0 : γ 0 ∈ openDisk x r' := by
    have h0 := plCurve_zero pts hpts_len
    simpa [γ, pts, h0] using h0_in
  have hγ1 : γ 1 ∉ openDisk x R' := by
    have h1 := plCurve_one pts hpts_len
    simpa [γ, pts, h1] using hlast_out
  obtain ⟨t, ht, i, hmem_cyc⟩ := hcsep γ hcont hγ0 hγ1
  obtain ⟨k, hk, hmem_l⟩ := plCurve_mem_seg pts hpts_len ht
  have hk_l : k + 1 < l.length := by simpa [pts] using hk
  have hmem_l' : γ t ∈ closedSeg (T.pos l[k]) (T.pos l[k + 1]) := by
    simpa [γ, pts] using hmem_l
  -- The two primal edges `(l[k], l[k+1])` (color `c`) and `(cyc[i], cyc[i+1])` (color `!c`)
  -- have pairwise distinct endpoints!
  let u₁ := l[k]
  let v₁ := l[k + 1]
  let u₂ := cyc[i.val]
  let v₂ := cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
  have hne : ∀ a b : T.V, ω a = c → ω b = !c → a ≠ b := by
    intro a b ha hb heq; subst heq; rw [ha] at hb; cases c <;> simp at hb
  have hu₁ : ω u₁ = c := hcol_c _ (List.getElem_mem (by omega))
  have hv₁ : ω v₁ = c := hcol_c _ (List.getElem_mem hk_l)
  have hu₂ : ω u₂ = !c := (hccol _ (List.getElem_mem i.isLt)).1
  have hv₂ : ω v₂ = !c := (hccol _ (List.getElem_mem (Nat.mod_lt _ (by omega)))).1
  exact Set.disjoint_left.mp
    (T.disjoint_closedSeg_of_disjoint_endpoints (hwalk k hk_l) (hcadj i)
      (hne _ _ hu₁ hu₂) (hne _ _ hu₁ hv₂) (hne _ _ hv₁ hu₂) (hne _ _ hv₁ hv₂))
    hmem_l' hmem_cyc

/-! ### 4. Proposition 2.14(1): End-to-End One-Arm Polynomial Decay from Annulus Circuits -/

/-- **Proposition 2.14(1) (`prop:inf-vol-bessel`, one-arm polynomial decay)**:
From a uniform annulus-circuit lower bound `c_circ ∈ (0, 1)` on every Euclidean annulus
`B(x, 2 r) \ B(x, r)` for `r ≥ r_circ` (implied immediately by Theorem 2.13 / Theorem 1.1(1)),
there exist `c₁ > 0` and `C > 0` depending only on `(T, c_circ, r_circ)` such that for ALL
`1 ≤ r ≤ R` and both colors `c : Bool`,
`alphaArm T halfParam (fun _ : Fin 1 => c) r R ≤ C * (r / R) ^ c₁`! -/
theorem one_arm_decay_from_annulus_circuits (T : PeriodicTriangulation)
    {c_circ r_circ : ℝ} (hc0 : 0 < c_circ) (hc1 : c_circ < 1)
    (hr_circ : 1 ≤ r_circ)
    (hcirc : ∀ (b : Bool) (x : ℂ) (r : ℝ), r_circ ≤ r →
      c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r))) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ (c : Bool) {r R : ℝ}, 1 ≤ r → r ≤ R →
        alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
          C * (r / R) ^ c₁ := by
  have hd_pos : 0 < T.dMax := T.dMax_pos
  obtain ⟨c₁, C₀, hc₁_pos, hC₀_pos, hgeom⟩ := one_arm_geometric_to_power hc0 hc1
  -- Set threshold `M_cut = max r_circ (2 * T.dMax + 1)` and buffer factor `K_buf = 4 * M_cut`
  let M_cut : ℝ := max r_circ (2 * T.dMax + 1)
  have hM_ge1 : 1 ≤ M_cut := le_trans hr_circ (le_max_left _ _)
  have hM_rc : r_circ ≤ M_cut := le_max_left _ _
  have hM_d : 2 * T.dMax + 1 ≤ M_cut := le_max_right _ _
  let K_buf : ℝ := 4 * M_cut
  have hK_ge4 : 4 ≤ K_buf := by linarith
  -- Final constant `C = max (K_buf ^ c₁) (C₀ * K_buf ^ c₁)`
  let C : ℝ := max (K_buf ^ c₁) (C₀ * K_buf ^ c₁)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_left _ _)
  refine ⟨c₁, C, hc₁_pos, hC_pos, ?_⟩
  intro c r R hr1 hrR
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  have hr_pos : 0 < r := by linarith
  have hR_pos : 0 < R := by linarith
  have hrR_pos : 0 < r / R := div_pos hr_pos hR_pos
  unfold alphaArm
  split_ifs with hle
  · -- `R ≤ r`, so `r = R` and `r / R = 1`, `alphaArm = 1 ≤ C`!
    have heq : r = R := le_antisymm hrR hle
    subst heq
    rw [div_self (ne_of_gt hr_pos), Real.one_rpow, mul_one]
    have hK1 : (1 : ℝ) ≤ K_buf ^ c₁ := Real.one_le_rpow (by linarith) (le_of_lt hc₁_pos)
    exact le_trans hK1 (le_max_left _ _)
  · -- `r < R`: bound `⨆ x : ℂ, ℙ(armEvent T _ x r R)`
    have hlt : r < R := not_le.mp hle
    apply ciSup_le
    intro x
    by_cases hsmall : R ≤ K_buf * r
    · -- Short range `R ≤ K_buf * r`: probability ≤ 1 ≤ K_buf^{c₁} * (r / R)^{c₁} ≤ C * (r / R)^{c₁}!
      have hprob1 : (T.percMeasure PeriodicTriangulation.halfParam).real
          (armEvent T (fun _ : Fin 1 => c) x r R) ≤ 1 := by
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hratio : 1 / K_buf ≤ r / R := by
        rw [div_le_div_iff₀ (by linarith) hR_pos]; linarith
      have hpow : (1 / K_buf) ^ c₁ ≤ (r / R) ^ c₁ :=
        Real.rpow_le_rpow (by positivity) hratio (le_of_lt hc₁_pos)
      have hinv : K_buf ^ c₁ * (1 / K_buf) ^ c₁ = 1 := by
        rw [← Real.mul_rpow (by linarith) (by positivity)]
        have : K_buf * (1 / K_buf) = 1 := mul_one_div_cancel (by linarith)
        rw [this, Real.one_rpow]
      have h1_le : 1 ≤ K_buf ^ c₁ * (r / R) ^ c₁ := by
        calc (1 : ℝ) = K_buf ^ c₁ * (1 / K_buf) ^ c₁ := hinv.symm
          _ ≤ K_buf ^ c₁ * (r / R) ^ c₁ :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith) _)
      exact le_trans hprob1 (le_trans h1_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hrR_pos) _)))
    · -- Long range `K_buf * r < R`: place `k = ⌊log_4(R / (K_buf * r))⌋` concentric annuli
      -- with inner radii `r_j = 4^j * (2 * M_cut * r)`!
      have hbig : K_buf * r < R := not_le.mp hsmall
      let r_base : ℝ := 2 * M_cut * r
      have hr_base_pos : 0 < r_base := by positivity
      have hr_base_le : r_base ≤ R / 2 := by simp only [r_base, K_buf] at *; linarith
      let k : ℕ := Nat.floor (Real.log ((R / 2) / r_base) / Real.log 4)
      let rad : Fin k → ℝ := fun j => (4 : ℝ) ^ j.val * r_base
      let E : Fin k → Set (T.V → Bool) :=
        fun j => AnnulusCircuitEvent T (!c) x (rad j) (2 * rad j)
      let S : Fin k → Finset T.V :=
        fun j => T.annulusVertsFinset x (rad j) (2 * rad j)
      have hdep : ∀ j, DependsOnFinset (E j) (S j) :=
        fun j => dependsOnFinset_annulusCircuit T (!c) x (rad j) (2 * rad j)
      have hrad_ge : ∀ j : Fin k, r_circ ≤ rad j := by
        intro j
        have h4j : (1 : ℝ) ≤ (4 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
        have hrb : r_circ ≤ r_base := by simp only [r_base]; nlinarith
        simp only [rad]; nlinarith
      have hprob : ∀ j : Fin k, c_circ ≤ (T.percMeasure PeriodicTriangulation.halfParam).real (E j) :=
        fun j => hcirc (!c) x (rad j) (hrad_ge j)
      -- Disjointness of `S i` and `S j` for `i ≠ j` (since `2 * 4^i < 4^{i+1} ≤ 4^j` when `i < j`)
      have hdisj : Pairwise fun i j : Fin k => Disjoint (S i) (S j) := by
        intro i j hij
        have haux : ∀ a b : Fin k, a.val < b.val → Disjoint (S a) (S b) := by
          intro a b hab
          rw [Finset.disjoint_left]
          intro v hva hvb
          have ha_lt : ‖T.pos v - x‖ < 2 * rad a :=
            (Finset.mem_filter.mp hva).2.2
          have hb_ge : rad b ≤ ‖T.pos v - x‖ :=
            (Finset.mem_filter.mp hvb).2.1
          have hpow_le : (4 : ℝ) ^ (a.val + 1) ≤ (4 : ℝ) ^ b.val :=
            pow_le_pow_right₀ (by norm_num) hab
          have hstep : 2 * rad a < rad b := by
            simp only [rad]
            have h4a : (4 : ℝ) ^ (a.val + 1) = 4 * (4 : ℝ) ^ a.val := pow_succ' 4 a.val
            have hpos4 : 0 < (4 : ℝ) ^ a.val := by positivity
            nlinarith
          linarith
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
        · exact haux i j hlt'
        · exact (haux j i hgt').symm
      -- Every `E j` blocks `armEvent T _ x r R` via `disjoint_arm_annulusCircuit`!
      have hblock : ∀ j : Fin k,
          Disjoint (armEvent T (fun _ : Fin 1 => c) x r R) (E j) := by
        intro j
        apply disjoint_arm_annulusCircuit T c x
        · -- `r + T.dMax < rad j`
          have h4j : (1 : ℝ) ≤ (4 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
          simp only [rad, r_base]; nlinarith
        · -- `2 * rad j + T.dMax < R`
          have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
          have hrat_ge1 : 1 ≤ (R / 2) / r_base := (one_le_div hr_base_pos).mpr hr_base_le
          have hj_le : (j.val + 1 : ℝ) ≤ (k : ℝ) := by
            have : j.val + 1 ≤ k := j.isLt
            exact_mod_cast this
          have hk_le : (k : ℝ) ≤ Real.log ((R / 2) / r_base) / Real.log 4 :=
            Nat.floor_le (div_nonneg (Real.log_nonneg hrat_ge1) (le_of_lt hlog4_pos))
          have h4j1 : (4 : ℝ) ^ (j.val + 1) ≤ (R / 2) / r_base := by
            have h1 : ((j.val + 1 : ℕ) : ℝ) * Real.log 4 ≤ Real.log ((R / 2) / r_base) := by
              have hle' : ((j.val + 1 : ℕ) : ℝ) ≤ Real.log ((R / 2) / r_base) / Real.log 4 := by
                push_cast; linarith
              exact (le_div_iff₀ hlog4_pos).mp hle'
            rw [← Real.exp_log (div_pos (by linarith) hr_base_pos)]
            have hLHS : (4 : ℝ) ^ (j.val + 1) = Real.exp (((j.val + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
            rw [hLHS]
            exact Real.exp_le_exp.mpr h1
          have h4j_mul : (4 : ℝ) ^ (j.val + 1) * r_base ≤ R / 2 :=
            (le_div_iff₀ hr_base_pos).mp h4j1
          have h2rad : 2 * rad j ≤ R / 4 := by
            simp only [rad]
            have h4eq : (4 : ℝ) ^ (j.val + 1) = 4 * (4 : ℝ) ^ j.val := pow_succ' 4 j.val
            nlinarith
          have hd_le : T.dMax < R / 2 := by simp only [K_buf] at hbig; nlinarith
          linarith
      -- Apply `prob_le_pow_of_disjoint_blocking_events` + `one_arm_geometric_to_power`!
      have hpow_bd := prob_le_pow_of_disjoint_blocking_events T PeriodicTriangulation.halfParam
        E S hdep hdisj hprob hblock
      have hgeom_bd := hgeom hr_base_pos hr_base_le
      have hratio_eq : r_base / (R / 2) = K_buf * (r / R) := by
        simp only [r_base, K_buf]; ring
      rw [hratio_eq, Real.mul_rpow (by linarith) (le_of_lt hrR_pos)] at hgeom_bd
      have hC_ge : C₀ * (K_buf ^ c₁ * (r / R) ^ c₁) ≤ C * (r / R) ^ c₁ := by
        have h1 : C₀ * K_buf ^ c₁ ≤ C := le_max_right _ _
        have h2 : 0 ≤ (r / R) ^ c₁ := Real.rpow_nonneg (le_of_lt hrR_pos) _
        nlinarith
      exact le_trans hpow_bd (le_trans hgeom_bd hC_ge)

/-- **Proposition 2.14(1), second half (`prop:inf-vol-bessel`, a.s. finite clusters)**:
From one-arm polynomial decay `α₁(r, R) ≤ C (r / R)^{c₁}`, `ℙ_{1/2}`-almost surely every
monochromatic cluster of `T` is bounded (hence finite, by `PeriodicTriangulation.ballVertsFinset`)! -/
theorem as_no_infinite_cluster_of_one_arm (T : PeriodicTriangulation)
    {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C)
    (h1 : ∀ (c : Bool) {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
        C * (r / R) ^ c₁) :
    T.critMeasure {ω : T.V → Bool | ∃ (v : T.V) (c : Bool),
      ∀ R : ℕ, ∃ (w : T.V) (walk : T.G.Walk v w),
        (∀ z ∈ walk.support, ω z = c) ∧ (R : ℝ) ≤ ‖T.pos w - T.pos v‖} = 0 := by
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  let E_vc : T.V → Bool → Set (T.V → Bool) := fun v c =>
    {ω | ∀ R : ℕ, ∃ (w : T.V) (walk : T.G.Walk v w),
      (∀ z ∈ walk.support, ω z = c) ∧ (R : ℝ) ≤ ‖T.pos w - T.pos v‖}
  have hsub_union :
      {ω : T.V → Bool | ∃ (v : T.V) (c : Bool),
        ∀ R : ℕ, ∃ (w : T.V) (walk : T.G.Walk v w),
          (∀ z ∈ walk.support, ω z = c) ∧ (R : ℝ) ≤ ‖T.pos w - T.pos v‖} =
      ⋃ (p : T.V × Bool), E_vc p.1 p.2 := by
    ext ω; simp [E_vc]
  rw [hsub_union]
  apply measure_iUnion_null
  rintro ⟨v, c⟩
  -- For every `R ≥ 2`, `E_vc v c ⊆ armEvent T (fun _ => c) (T.pos v) 1 R`!
  have hsub_arm : ∀ R : ℕ, 2 ≤ R →
      E_vc v c ⊆ armEvent T (fun _ : Fin 1 => c) (T.pos v) 1 (R : ℝ) := by
    intro R hR ω hω
    obtain ⟨w, walk, hcol, hdist⟩ := hω R
    have hrR : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
    have hv0 : ‖T.pos v - T.pos v‖ < 1 := by simp
    obtain ⟨l, hl⟩ := exists_arm_of_monochromatic_walk T Set.univ c (T.pos v) hrR ω walk
      (fun z hz => ⟨hcol z hz, trivial⟩) hv0 hdist
    refine ⟨fun _ => l, 0, fun i => by simpa using hl, fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne, ?_⟩
    intro i₁ i₂ hlt; exfalso; omega
  -- Hence `(T.critMeasure).real (E_vc v c) ≤ C * (1 / R)^{c₁}` for all `R ≥ 2`!
  have hreal_le : ∀ R : ℕ, 2 ≤ R →
      (T.critMeasure).real (E_vc v c) ≤ C * (1 / (R : ℝ)) ^ c₁ := by
    intro R hR
    have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
    have hle1 : (T.critMeasure).real (E_vc v c) ≤
        (T.critMeasure).real (armEvent T (fun _ : Fin 1 => c) (T.pos v) 1 (R : ℝ)) :=
      measureReal_mono (hsub_arm R hR)
    have hbdd : BddAbove (Set.range fun y : ℂ =>
        (T.percMeasure PeriodicTriangulation.halfParam).real
          (armEvent T (fun _ : Fin 1 => c) y 1 (R : ℝ))) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hle2 : (T.critMeasure).real (armEvent T (fun _ : Fin 1 => c) (T.pos v) 1 (R : ℝ)) ≤
        alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) 1 (R : ℝ) := by
      unfold alphaArm PeriodicTriangulation.critMeasure
      simp only [not_le.mpr hR1, ↓reduceIte]
      exact le_ciSup hbdd (T.pos v)
    exact le_trans hle1 (le_trans hle2 (h1 c le_rfl (le_of_lt hR1)))
  -- Show `(T.critMeasure).real (E_vc v c) = 0` by squeezing with `R → ∞`!
  have hreal_zero : (T.critMeasure).real (E_vc v c) = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    by_contra hpos
    push Not at hpos
    -- Pick `R : ℕ` large enough so `C * (1 / R)^{c₁} < (T.critMeasure).real (E_vc v c)`!
    let eps : ℝ := (T.critMeasure).real (E_vc v c)
    have hM_pos : 0 < (2 * C / eps) ^ (1 / c₁) :=
      Real.rpow_pos_of_pos (div_pos (by linarith) hpos) _
    let R : ℕ := max 2 (Nat.ceil ((2 * C / eps) ^ (1 / c₁)) + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hR_gt : (2 * C / eps) ^ (1 / c₁) < (R : ℝ) := by
      have h1 : Nat.ceil ((2 * C / eps) ^ (1 / c₁)) < R := by omega
      have h2 : (2 * C / eps) ^ (1 / c₁) ≤ (Nat.ceil ((2 * C / eps) ^ (1 / c₁)) : ℝ) :=
        Nat.le_ceil _
      have h3 : (Nat.ceil ((2 * C / eps) ^ (1 / c₁)) : ℝ) < (R : ℝ) := by exact_mod_cast h1
      linarith
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
    have hpow_gt : 2 * C / eps < (R : ℝ) ^ c₁ := by
      have h := Real.rpow_lt_rpow (le_of_lt hM_pos) hR_gt hc₁
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C / eps),
          one_div_mul_cancel (ne_of_gt hc₁), Real.rpow_one] at h
      exact h
    have hbound := hreal_le R hR2
    have hinv_pow : (1 / (R : ℝ)) ^ c₁ = ((R : ℝ) ^ c₁)⁻¹ := by
      rw [one_div, Real.inv_rpow (le_of_lt hR_pos)]
    rw [hinv_pow] at hbound
    have hRpow_pos : 0 < (R : ℝ) ^ c₁ := Real.rpow_pos_of_pos hR_pos c₁
    have hmul : eps * (R : ℝ) ^ c₁ ≤ C := by
      have := mul_le_mul_of_nonneg_right hbound (le_of_lt hRpow_pos)
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hRpow_pos), mul_one] at this
      exact this
    have h2C : 2 * C < eps * (R : ℝ) ^ c₁ := by
      have hpos' : 0 < eps := hpos
      have := (div_lt_iff₀ hpos').mp hpow_gt
      linarith
    linarith
  have hne_top : T.critMeasure (E_vc v c) ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal_zero |>.resolve_right hne_top

/-! ### 5. Exact Rectangle Crossing Identities (Theorem 2.13 Helpers) -/

private lemma norm_sub_le_of_rot_bound (θ : ℝ) (x z : ℂ) {A B : ℝ}
    (hre : |(Complex.exp (-(θ * Complex.I)) * (z - x)).re| ≤ A)
    (him : |(Complex.exp (-(θ * Complex.I)) * (z - x)).im| ≤ B) :
    ‖z - x‖ ≤ A + B := by
  set w : ℂ := Complex.exp (-(θ * Complex.I)) * (z - x)
  have hnorm_w : ‖w‖ = ‖z - x‖ := by
    rw [norm_mul]
    have hexp : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
      have h : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  rw [← hnorm_w]
  exact le_trans (Complex.norm_le_abs_re_add_abs_im w) (add_le_add hre him)

/-- `HasColorCrossing T c (rotatedRect θ x a b) S₁ S₂` depends only on
`T.ballVertsFinset x (|a| / 2 + |b| / 2 + 2 * T.dMax)` whenever `S₁, S₂` lie in the closed
disk of radius `|a| / 2 + |b| / 2` around `x`. -/
theorem dependsOnFinset_hasColorCrossing_rect (T : PeriodicTriangulation) (c : Bool)
    (θ : ℝ) (x : ℂ) (a b : ℝ) {S₁ S₂ : Set ℂ}
    (hS₁ : ∀ z ∈ S₁, ‖z - x‖ ≤ |a| / 2 + |b| / 2)
    (hS₂ : ∀ z ∈ S₂, ‖z - x‖ ≤ |a| / 2 + |b| / 2) :
    DependsOnFinset
      {ω | HasColorCrossing T c (rotatedRect θ x a b) S₁ S₂ ω}
      (T.ballVertsFinset x (|a| / 2 + |b| / 2 + 2 * T.dMax)) := by
  have hd : 0 ≤ T.dMax := T.dMax_nonneg
  have hrect_norm : ∀ z ∈ rotatedRect θ x a b, ‖z - x‖ ≤ |a| / 2 + |b| / 2 := by
    intro z ⟨hre, him⟩
    exact norm_sub_le_of_rot_bound θ x z
      (le_trans hre (by linarith [le_abs_self a]))
      (le_trans him (by linarith [le_abs_self b]))
  have hseg_bound : ∀ {u v : T.V} {z : ℂ}, T.G.Adj u v →
      z ∈ closedSeg (T.pos u) (T.pos v) → ‖z - x‖ ≤ |a| / 2 + |b| / 2 →
      ‖T.pos u - x‖ ≤ |a| / 2 + |b| / 2 + T.dMax ∧
      ‖T.pos v - x‖ ≤ |a| / 2 + |b| / 2 + T.dMax := by
    intro u v z hadj ⟨t, ht0, ht1, hz⟩ hzd
    have hed := T.edge_dist_le_dMax hadj
    have hzu : ‖T.pos u - z‖ ≤ T.dMax := by
      have heq : T.pos u - z = (t : ℂ) * (T.pos u - T.pos v) := by rw [hz]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith [norm_nonneg (T.pos u - T.pos v)]
    have hzv : ‖T.pos v - z‖ ≤ T.dMax := by
      have heq : T.pos v - z = ((1 - t : ℝ) : ℂ) * (T.pos v - T.pos u) := by
        rw [hz]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t),
        norm_sub_rev]
      nlinarith [norm_nonneg (T.pos u - T.pos v)]
    have htu : ‖T.pos u - x‖ ≤ ‖T.pos u - z‖ + ‖z - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T.pos u - z) (z - x)
    have htv : ‖T.pos v - x‖ ≤ ‖T.pos v - z‖ + ‖z - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T.pos v - z) (z - x)
    exact ⟨by linarith, by linarith⟩
  intro ω ω' hEq
  have hdir : ∀ (ω₁ ω₂ : T.V → Bool),
      (∀ v ∈ T.ballVertsFinset x (|a| / 2 + |b| / 2 + 2 * T.dMax), ω₁ v = ω₂ v) →
      HasColorCrossing T c (rotatedRect θ x a b) S₁ S₂ ω₁ →
      HasColorCrossing T c (rotatedRect θ x a b) S₁ S₂ ω₂ := by
    intro ω₁ ω₂ hE ⟨l, hlen, hwalk, hcol, hint, ⟨z₁, hz1seg, hz1S⟩, ⟨z₂, hz2seg, hz2S⟩⟩
    refine ⟨l, hlen, hwalk, ?_, hint, ⟨z₁, hz1seg, hz1S⟩, ⟨z₂, hz2seg, hz2S⟩⟩
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hadj : ∃ w, T.G.Adj l[k] w := by
      by_cases hk1 : k + 1 < l.length
      · exact ⟨l[k + 1], hwalk k hk1⟩
      · have hkeq : k - 1 + 1 = k := by omega
        exact ⟨l[k - 1]'(by omega), by
          have hstep := (hwalk (k - 1) (by omega)).symm
          simpa [hkeq] using hstep⟩
    have hdist : ‖T.pos l[k] - x‖ ≤ |a| / 2 + |b| / 2 + 2 * T.dMax := by
      by_cases hk0 : k = 0
      · subst hk0
        have hb0 := (hseg_bound (hwalk 0 (by omega)) hz1seg (hS₁ z₁ hz1S)).1
        linarith
      · by_cases hk1 : k + 1 < l.length
        · have hmid := hrect_norm (T.pos l[k]) (hint k (by omega) hk1)
          linarith
        · have hk_eq : k = l.length - 1 := by omega
          have h2 : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
            have h := hwalk (l.length - 2) (by omega)
            have hsub : l.length - 2 + 1 = l.length - 1 := by omega
            simpa [hsub] using h
          have hb2 := (hseg_bound h2 hz2seg (hS₂ z₂ hz2S)).2
          have hl_eq : l[k] = l[l.length - 1]'(by omega) := by congr 1
          rw [hl_eq]; linarith
    rcases hadj with ⟨w, hw⟩
    have hv_mem := T.mem_ballVertsFinset_of_adj x _ hw hdist
    rw [← hE _ hv_mem]
    exact hcol _ hv
  exact ⟨hdir ω ω' hEq, hdir ω' ω (fun v hv => (hEq v hv).symm)⟩

/-- `horizBlackCross T θ x a b` depends on finitely many vertices. -/
theorem dependsOnFinset_horizBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    DependsOnFinset (horizBlackCross T θ x a b)
      (T.ballVertsFinset x (|a| / 2 + |b| / 2 + 2 * T.dMax)) :=
  dependsOnFinset_hasColorCrossing_rect T true θ x a b
    (fun z ⟨hre, him⟩ => norm_sub_le_of_rot_bound θ x z
      (by rw [hre, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      (le_trans him (by linarith [le_abs_self b])))
    (fun z ⟨hre, him⟩ => norm_sub_le_of_rot_bound θ x z
      (by rw [hre, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      (le_trans him (by linarith [le_abs_self b])))

/-- `vertBlackCross T θ x a b` depends on finitely many vertices. -/
theorem dependsOnFinset_vertBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    DependsOnFinset (vertBlackCross T θ x a b)
      (T.ballVertsFinset x (|a| / 2 + |b| / 2 + 2 * T.dMax)) :=
  dependsOnFinset_hasColorCrossing_rect T true θ x a b
    (fun z ⟨hre, him⟩ => norm_sub_le_of_rot_bound θ x z
      (le_trans hre (by linarith [le_abs_self a]))
      (by rw [him, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
    (fun z ⟨hre, him⟩ => norm_sub_le_of_rot_bound θ x z
      (le_trans hre (by linarith [le_abs_self a]))
      (by rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))

/-- Color-swap equality at criticality `p = 1/2`: `ℙ(H_W(R)) = ℙ(H_B(R))` and `ℙ(V_W(R)) = ℙ(V_B(R))`. -/
theorem critMeasure_horizWhite_eq_horizBlack (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    (T.critMeasure).real (horizWhiteCross T θ x a b) =
      (T.critMeasure).real (horizBlackCross T θ x a b) := by
  have hpre : horizWhiteCross T θ x a b = flipConfig ⁻¹' horizBlackCross T θ x a b := by
    ext ω
    simp only [Set.mem_preimage, horizWhiteCross, horizBlackCross, Set.mem_ofPred_eq,
      HasColorCrossing, flipConfig]
    constructor <;> rintro ⟨l, hlen, hwalk, hcol, hint, hs1, hs2⟩ <;>
      exact ⟨l, hlen, hwalk, fun v hv => by have h := hcol v hv; cases hω : ω v <;> simp [hω] at h ⊢, hint, hs1, hs2⟩
  rw [hpre]
  exact critMeasure_flip_eq T (dependsOnFinset_horizBlackCross T θ x a b)

theorem critMeasure_vertWhite_eq_vertBlack (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    (T.critMeasure).real (vertWhiteCross T θ x a b) =
      (T.critMeasure).real (vertBlackCross T θ x a b) := by
  have hpre : vertWhiteCross T θ x a b = flipConfig ⁻¹' vertBlackCross T θ x a b := by
    ext ω
    simp only [Set.mem_preimage, vertWhiteCross, vertBlackCross, Set.mem_ofPred_eq,
      HasColorCrossing, flipConfig]
    constructor <;> rintro ⟨l, hlen, hwalk, hcol, hint, hs1, hs2⟩ <;>
      exact ⟨l, hlen, hwalk, fun v hv => by have h := hcol v hv; cases hω : ω v <;> simp [hω] at h ⊢, hint, hs1, hs2⟩
  rw [hpre]
  exact critMeasure_flip_eq T (dependsOnFinset_vertBlackCross T θ x a b)

/-- Height monotonicity (Theorem 2.13 `ρ < 1` reduction): if `b₁ ≤ b₂`, then every horizontal
crossing of `x + R_θ(a, b₁)` is also a horizontal crossing of `x + R_θ(a, b₂)`. -/
theorem horizBlackCross_mono_height (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) {a b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    horizBlackCross T θ x a b₁ ⊆ horizBlackCross T θ x a b₂ := by
  rintro ω ⟨l, hlen, hwalk, hcol, hint, ⟨z₁, hz1seg, hz1re, hz1im⟩, ⟨z₂, hz2seg, hz2re, hz2im⟩⟩
  refine ⟨l, hlen, hwalk, hcol, ?_, ⟨z₁, hz1seg, hz1re, by linarith⟩, ⟨z₂, hz2seg, hz2re, by linarith⟩⟩
  intro i h0 hi
  rcases hint i h0 hi with ⟨hre, him⟩
  exact ⟨hre, by linarith⟩

/-- Quarter-turn rotation equivalence: horizontal black crossings of `x + R_θ(a, b)` are
IDENTICAL to vertical black crossings of `x + R_{θ + π/2}(b, a)`. -/
theorem horizBlackCross_eq_vertBlackCross_rotate (T : PeriodicTriangulation)
    (θ : ℝ) (x : ℂ) (a b : ℝ) :
    horizBlackCross T θ x a b = vertBlackCross T (θ + Real.pi / 2) x b a := by
  have hexp_rot : ∀ z : ℂ,
      Complex.exp (-(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * (z - x) =
        (-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)) := by
    intro z
    have hsplit : -(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        -((Real.pi / 2 : ℂ) * Complex.I) + -((θ : ℂ) * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, mul_assoc]
    congr 1
    have hpi : -((Real.pi / 2 : ℂ) * Complex.I) = (-(Real.pi / 2) : ℝ) * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
  have hrect_eq : rotatedRect θ x a b = rotatedRect (θ + Real.pi / 2) x b a := by
    ext z
    unfold rotatedRect
    simp only [Set.mem_ofPred_eq]
    rw [hexp_rot]
    have hre : ((-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x))).re =
        (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)).im := by simp
    have him : ((-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x))).im =
        -(Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)).re := by simp
    rw [hre, him, abs_neg]
    exact and_comm
  have hleft_top : rectLeftSide θ x a b = rectTopSide (θ + Real.pi / 2) x b a := by
    ext z
    unfold rectLeftSide rectTopSide
    simp only [Set.mem_ofPred_eq]
    rw [hexp_rot]
    have hre : ((-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x))).re =
        (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)).im := by simp
    have him : ((-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x))).im =
        -(Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)).re := by simp
    rw [hre, him]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  have hright_bot : rectRightSide θ x a b = rectBottomSide (θ + Real.pi / 2) x b a := by
    ext z
    unfold rectRightSide rectBottomSide
    simp only [Set.mem_ofPred_eq]
    rw [hexp_rot]
    have hre : ((-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x))).re =
        (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)).im := by simp
    have him : ((-Complex.I) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x))).im =
        -(Complex.exp (-((θ : ℂ) * Complex.I)) * (z - x)).re := by simp
    rw [hre, him]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  -- Reversing the vertex path swaps `S₁` and `S₂`!
  have hrev_cross : ∀ (R S₁ S₂ : Set ℂ) (ω : T.V → Bool),
      HasColorCrossing T true R S₁ S₂ ω → HasColorCrossing T true R S₂ S₁ ω := by
    rintro R S₁ S₂ ω ⟨l, hlen, hwalk, hcol, hint, ⟨z₁, hz1seg, hz1S⟩, ⟨z₂, hz2seg, hz2S⟩⟩
    have hseg_symm : ∀ {p q z : ℂ}, z ∈ closedSeg p q → z ∈ closedSeg q p := by
      rintro p q z ⟨t, ht0, ht1, hz⟩
      exact ⟨1 - t, by linarith, by linarith, by rw [hz]; push_cast; ring⟩
    refine ⟨l.reverse, by simpa using hlen, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hil : i + 1 < l.length := by simpa using hi
      simp only [List.getElem_reverse]
      have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
      have hstep := (hwalk (l.length - 1 - (i + 1)) (by omega)).symm
      simpa [hidx] using hstep
    · intro v hv; exact hcol v (List.mem_reverse.mp hv)
    · intro i h0 hi
      have hil : i + 1 < l.length := by simpa using hi
      simp only [List.getElem_reverse]
      exact hint (l.length - 1 - i) (by omega) (by omega)
    · refine ⟨z₂, ?_, hz2S⟩
      simp only [List.getElem_reverse]
      have h0 : l.length - 1 - 0 = l.length - 1 := by omega
      have h1 : l.length - 1 - 1 = l.length - 2 := by omega
      simpa [h0, h1] using hseg_symm hz2seg
    · refine ⟨z₁, ?_, hz1S⟩
      simp only [List.length_reverse, List.getElem_reverse]
      have h0 : l.length - 1 - (l.length - 2) = 1 := by omega
      have h1 : l.length - 1 - (l.length - 1) = 0 := by omega
      simpa [h0, h1] using hseg_symm hz1seg
  ext ω
  simp only [horizBlackCross, vertBlackCross, Set.mem_ofPred_eq, hrect_eq, hleft_top, hright_bot]
  exact ⟨hrev_cross _ _ _ ω, hrev_cross _ _ _ ω⟩

/-- If `A` and `B` both depend only on a finite vertex set `F`, then `disjointOccur A B` also
depends only on `F`. -/
lemma dependsOnFinset_disjointOccur {V : Type*} [DecidableEq V] {A B : Set (V → Bool)}
    {F : Finset V} (hA : DependsOnFinset A F) (hB : DependsOnFinset B F) :
    DependsOnFinset (disjointOccur A B) F := by
  have hdir : ∀ ω₁ ω₂ : V → Bool, (∀ v ∈ F, ω₁ v = ω₂ v) →
      ω₁ ∈ disjointOccur A B → ω₂ ∈ disjointOccur A B := by
    intro ω₁ ω₂ hEq ⟨K, L, hKL, hK, hL⟩
    refine ⟨K ∩ F, L ∩ F, hKL.mono Finset.inter_subset_left Finset.inter_subset_left, ?_, ?_⟩
    · intro ω' hω'
      let ω'' : V → Bool := fun v => if v ∈ F then ω' v else ω₁ v
      have h1 : ω'' ∈ A := hK ω'' fun v hvK => by
        by_cases hvF : v ∈ F
        · simp only [ω'', hvF, ↓reduceIte]
          rw [hω' v (Finset.mem_inter.mpr ⟨hvK, hvF⟩), ← hEq v hvF]
        · simp only [ω'', hvF, ↓reduceIte]
      exact (hA ω'' ω' fun v hvF => by simp [ω'', hvF]).mp h1
    · intro ω' hω'
      let ω'' : V → Bool := fun v => if v ∈ F then ω' v else ω₁ v
      have h1 : ω'' ∈ B := hL ω'' fun v hvL => by
        by_cases hvF : v ∈ F
        · simp only [ω'', hvF, ↓reduceIte]
          rw [hω' v (Finset.mem_inter.mpr ⟨hvL, hvF⟩), ← hEq v hvF]
        · simp only [ω'', hvF, ↓reduceIte]
      exact (hB ω'' ω' fun v hvF => by simp [ω'', hvF]).mp h1
  intro ω₁ ω₂ hEq
  exact ⟨hdir ω₁ ω₂ hEq, hdir ω₂ ω₁ fun v hv => (hEq v hv).symm⟩

/-- `DependsOnFinset` is monotone under enlarging the finite support set. -/
lemma dependsOnFinset_mono {V : Type*} {A : Set (V → Bool)} {F₁ F₂ : Finset V}
    (hsub : F₁ ⊆ F₂) (hA : DependsOnFinset A F₁) : DependsOnFinset A F₂ :=
  fun ω₁ ω₂ hEq => hA ω₁ ω₂ fun v hv => hEq v (hsub hv)

/-- **Lemma 2.23 locality**: whenever `12 * T.dMax ≤ s` and `s < S`, the local near-return witness
event `nearReturnWitness T x s S` depends only on vertices inside `T.ballVertsFinset x S`
(in fact inside `B(x, S)`). -/
theorem dependsOnFinset_nearReturnWitness (T : PeriodicTriangulation) (x : ℂ) {s S : ℝ}
    (hs : 12 * T.dMax ≤ s) (_hsS : s < S) :
    DependsOnFinset (nearReturnWitness T x s S) (T.ballVertsFinset x S) := by
  unfold nearReturnWitness
  split_ifs with hshort
  · intro _ _ _; simp
  · have hlong : 40 * s ≤ S := not_lt.mp hshort
    have hd : 0 ≤ T.dMax := T.dMax_nonneg
    have hrad : max (6 * s) (S / 6) + 2 * T.dMax ≤ S := by
      have hmax : max (6 * s) (S / 6) = S / 6 := max_eq_right (by linarith)
      rw [hmax]; linarith
    have hsub : T.ballVertsFinset x (max (6 * s) (S / 6) + 2 * T.dMax) ⊆ T.ballVertsFinset x S := by
      intro v hv
      unfold PeriodicTriangulation.ballVertsFinset at hv
      rcases Finset.mem_filter.mp hv with ⟨hall, hdist⟩
      rcases Finset.mem_biUnion.mp hall with ⟨a, _, ht⟩
      rcases Finset.mem_biUnion.mp ht with ⟨t₀, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
      have htv : T.triVerts (T.shiftF a t₀) j = T.shiftV a (T.triVerts t₀ j) := T.shiftF_verts a t₀ j
      exact T.mem_ballVertsFinset_of_triVert x S htv (le_trans hdist hrad)
    have d5 := dependsOnFinset_mono hsub (dependsOnFinset_armEvent T word5Poly x (6 * s) (S / 6))
    have d5d := dependsOnFinset_mono hsub (dependsOnFinset_armEvent T word5PolyDual x (6 * s) (S / 6))
    have d1B := dependsOnFinset_mono hsub (dependsOnFinset_armEvent T word1B x (6 * s) (S / 6))
    have d1W := dependsOnFinset_mono hsub (dependsOnFinset_armEvent T word1W x (6 * s) (S / 6))
    have hA := dependsOnFinset_disjointOccur d5 d1B
    have hB := dependsOnFinset_disjointOccur d5d d1W
    intro ω₁ ω₂ hEq
    simp only [Set.mem_union]
    exact or_congr (hA ω₁ ω₂ hEq) (hB ω₁ ω₂ hEq)

end PercolationRSW
