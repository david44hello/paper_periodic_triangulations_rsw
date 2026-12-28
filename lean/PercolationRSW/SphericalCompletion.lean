-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PolygonWinding

@[expose] public section

/-!
# Section 2.1: Spherical Completion (Lemma 2.10)

The proof of Lemma 2.10 builds on `PercolationRSW.PolygonWinding`.
1. Opposite-face spoke involution `T.oppFace` and barycentric coordinates `baryCoords`.
2. Any simple primal cycle `cyc` in `T` traces a `IsSimplePolygon` in `ℂ` and can be oriented
   as `IsLexMaxCCW`.
3. Interior face patch `T.interiorFaces cyc` and exact boundary matching
   (`exact_boundary_interiorFaces`) from `windingSum_eq_zero_or_two_pi` and
   `windingSum_jump_across_edge`.
4. Disk dual-connectivity and Disk Euler Formula `|V_in| + |F_in| = |E_in| + 1`
   (`interiorFaces_disk_properties`) by strong induction on `(T.interiorFaces cyc).card`.
5. Deterministic annulus cycle `cyc` in `B(x, R + 2 dMax) \ B(x, R - 2 dMax)` via 4 quarter-circle
   walks (`exists_walk_near_curve` + `extract_simple_cycle_nonzero_winding`), coned to `v_∞`
   to produce `FiniteSphericalTriangulation` `T_sph` and `PlanarPatch P` (`spherical_completion`).
-/

namespace PercolationRSW

open scoped BigOperators Classical

/-! ### 1. Fin 3 Helpers, Barycentric Coordinates, and Opposite-Face Involution -/

lemma fin3_add1_ne_add2 (j : Fin 3) : j + 1 ≠ j + 2 := by fin_cases j <;> decide
lemma fin3_add2_ne_add1 (j : Fin 3) : j + 2 ≠ j + 1 := by fin_cases j <;> decide
lemma fin3_add1_ne_self (j : Fin 3) : j + 1 ≠ j := by fin_cases j <;> decide
lemma fin3_add2_ne_self (j : Fin 3) : j + 2 ≠ j := by fin_cases j <;> decide

lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
lemma fin3_tri_cases (j k : Fin 3) : k = j ∨ k = j + 1 ∨ k = j + 2 := by
  fin_cases j <;> fin_cases k <;> simp
lemma fin3_add1_add1 (j : Fin 3) : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
lemma fin3_add1_add2 (j : Fin 3) : j + 1 + 2 = j := by fin_cases j <;> decide
lemma fin3_add2_add1 (j : Fin 3) : j + 2 + 1 = j := by fin_cases j <;> decide
lemma fin3_add2_add2 (j : Fin 3) : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
lemma fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by fin_cases q <;> simp

private lemma PeriodicTriangulation.edge_norm_le_dMax (T : PeriodicTriangulation)
    {u v : T.V} (hadj : T.G.Adj u v) : ‖T.pos v - T.pos u‖ ≤ T.dMax := by
  set p := (T.edge_two_faces hadj).choose
  have hp1 : T.triVerts p.1 (p.2 + 1) = u := (T.edge_two_faces hadj).choose_spec.1.1
  have hp2 : T.triVerts p.1 (p.2 + 2) = v := (T.edge_two_faces hadj).choose_spec.1.2
  have hmem : T.pos u ∈ closedTriangle (T.triPos p.1) := by
    rw [← hp1]
    rcases fin3_cases p.2 with hj | hj | hj <;> rw [hj]
    · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
    · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
    · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
  simpa only [hp2] using T.dist_vert_le_dMax_of_mem_closedTriangle p.1 hmem (p.2 + 2)

private lemma triSignedArea_cyclic' (v : Fin 3 → ℂ) (j : Fin 3) :
    triSignedArea v = (1 / 2 : ℝ) * cross2 (v (j + 1) - v j) (v (j + 2) - v j) := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [triSignedArea, cross2, Complex.sub_re, Complex.sub_im,
      Fin.reduceAdd, Fin.isValue] <;> ring

/-- Explicit continuous barycentric coordinates of `z : ℂ` with respect to a positively oriented
triangle `v : Fin 3 → ℂ`. -/
noncomputable def baryCoords (v : Fin 3 → ℂ) (z : ℂ) (j : Fin 3) : ℝ :=
  cross2 (v (j + 1) - z) (v (j + 2) - z) / (2 * triSignedArea v)

lemma baryCoords_sum {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) (z : ℂ) :
    baryCoords v z 0 + baryCoords v z 1 + baryCoords v z 2 = 1 := by
  have hD : 2 * triSignedArea v ≠ 0 := by linarith
  simp only [baryCoords, Fin.reduceAdd, Fin.isValue]
  rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
  simp only [triSignedArea, cross2, Complex.sub_re, Complex.sub_im]
  ring

lemma baryCoords_combo {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) (z : ℂ) :
    ((baryCoords v z 0 : ℝ) : ℂ) * v 0 + ((baryCoords v z 1 : ℝ) : ℂ) * v 1 +
      ((baryCoords v z 2 : ℝ) : ℂ) * v 2 = z := by
  have hD : 2 * triSignedArea v ≠ 0 := by linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, baryCoords, Fin.reduceAdd, Fin.isValue]
    field_simp [hD]
    simp only [triSignedArea, cross2, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, baryCoords, Fin.reduceAdd, Fin.isValue]
    field_simp [hD]
    simp only [triSignedArea, cross2, Complex.sub_re, Complex.sub_im]
    ring

lemma baryCoords_continuous (v : Fin 3 → ℂ) (j : Fin 3) :
    Continuous (fun z : ℂ => baryCoords v z j) := by
  unfold baryCoords cross2
  fun_prop

lemma mem_openTriangle_of_baryCoords_pos {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v)
    {z : ℂ} (h : ∀ j : Fin 3, 0 < baryCoords v z j) :
    z ∈ openTriangle v :=
  ⟨baryCoords v z 0, baryCoords v z 1, baryCoords v z 2,
    h 0, h 1, h 2, baryCoords_sum hpos z, (baryCoords_combo hpos z).symm⟩

lemma baryCoords_on_edge {v : Fin 3 → ℂ} (hpos : (0 : ℝ) < triSignedArea v) (j : Fin 3) (s : ℝ) :
    baryCoords v (((1 - s : ℝ) : ℂ) * v (j + 1) + (s : ℂ) * v (j + 2)) j = 0 ∧
    baryCoords v (((1 - s : ℝ) : ℂ) * v (j + 1) + (s : ℂ) * v (j + 2)) (j + 1) = 1 - s ∧
    baryCoords v (((1 - s : ℝ) : ℂ) * v (j + 1) + (s : ℂ) * v (j + 2)) (j + 2) = s := by
  have hD : 2 * triSignedArea v ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold baryCoords cross2
    rw [div_eq_zero_iff]
    left
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  · unfold baryCoords
    rw [div_eq_iff hD]
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [triSignedArea, cross2, Fin.reduceAdd, Fin.isValue,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] <;> ring
  · unfold baryCoords
    rw [div_eq_iff hD]
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [triSignedArea, cross2, Fin.reduceAdd, Fin.isValue,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] <;> ring

/-- Opposite face-spoke `(t', j')` across side `j` of triangle `t` in `T`. -/
noncomputable def PeriodicTriangulation.oppFace (T : PeriodicTriangulation) (d : T.F × Fin 3) :
    T.F × Fin 3 :=
  (T.edge_two_faces (T.tri_adj d.1 (d.2 + 2) (d.2 + 1) (fin3_add2_ne_add1 d.2))).choose

lemma PeriodicTriangulation.oppFace_verts_1 (T : PeriodicTriangulation) (t : T.F) (j : Fin 3) :
    T.triVerts (T.oppFace (t, j)).1 ((T.oppFace (t, j)).2 + 1) = T.triVerts t (j + 2) :=
  (T.edge_two_faces (T.tri_adj t (j + 2) (j + 1) (fin3_add2_ne_add1 j))).choose_spec.1.1

lemma PeriodicTriangulation.oppFace_verts_2 (T : PeriodicTriangulation) (t : T.F) (j : Fin 3) :
    T.triVerts (T.oppFace (t, j)).1 ((T.oppFace (t, j)).2 + 2) = T.triVerts t (j + 1) :=
  (T.edge_two_faces (T.tri_adj t (j + 2) (j + 1) (fin3_add2_ne_add1 j))).choose_spec.1.2

lemma PeriodicTriangulation.oppFace_invol (T : PeriodicTriangulation) (d : T.F × Fin 3) :
    T.oppFace (T.oppFace d) = d := by
  rcases d with ⟨t, j⟩
  set p := T.oppFace (t, j)
  have h1 : T.triVerts p.1 (p.2 + 1) = T.triVerts t (j + 2) := T.oppFace_verts_1 t j
  have h2 : T.triVerts p.1 (p.2 + 2) = T.triVerts t (j + 1) := T.oppFace_verts_2 t j
  have hadj := T.tri_adj p.1 (p.2 + 2) (p.2 + 1) (fin3_add2_ne_add1 p.2)
  have huniq := (T.edge_two_faces hadj).choose_spec.2 (t, j) ⟨h2.symm, h1.symm⟩
  exact huniq.symm

lemma PeriodicTriangulation.oppFace_ne_face (T : PeriodicTriangulation) (t : T.F) (j : Fin 3) :
    (T.oppFace (t, j)).1 ≠ t := by
  intro heq
  have h1 := T.oppFace_verts_1 t j
  have h2 := T.oppFace_verts_2 t j
  rw [heq] at h1 h2
  have hinj1 := T.triVerts_injective t h1
  have hinj2 := T.triVerts_injective t h2
  generalize hk : (T.oppFace (t, j)).2 = k at hinj1 hinj2
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    first | exact absurd hinj1 (by decide) | exact absurd hinj2 (by decide)

lemma PeriodicTriangulation.oppFace_spoke_injective (T : PeriodicTriangulation) (t : T.F) :
    Function.Injective (fun j : Fin 3 => (T.oppFace (t, j)).1) := by
  intro j₁ j₂ heq
  dsimp only at heq
  by_contra hne
  set t' := (T.oppFace (t, j₁)).1
  have ht'_ne : t' ≠ t := T.oppFace_ne_face t j₁
  -- Every vertex of `t` is also a vertex of `t'`, so `T.barycenter t ∈ openTriangle t ∩ openTriangle t'`!
  have hmem_v : ∀ i : Fin 3, ∃ k : Fin 3, T.triVerts t' k = T.triVerts t i := by
    intro i
    have h1a := T.oppFace_verts_1 t j₁
    have h1b := T.oppFace_verts_2 t j₁
    have h2a := T.oppFace_verts_1 t j₂
    have h2b := T.oppFace_verts_2 t j₂
    rw [← heq] at h2a h2b
    rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact ⟨_, h1a⟩ | exact ⟨_, h1b⟩ | exact ⟨_, h2a⟩ | exact ⟨_, h2b⟩
  choose f hf using hmem_v
  have hf_inj : Function.Injective f := by
    intro a b hab
    have htv : T.triVerts t a = T.triVerts t b := by rw [← hf a, ← hf b, hab]
    exact T.triVerts_injective t htv
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hsum_eq : T.triPos t' 0 + T.triPos t' 1 + T.triPos t' 2 =
      T.triPos t 0 + T.triPos t 1 + T.triPos t 2 := by
    have he1 : ∑ k : Fin 3, T.triPos t' k = ∑ i : Fin 3, T.triPos t i := by
      let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      rw [← Equiv.sum_comp e (T.triPos t')]
      refine Finset.sum_congr rfl fun i _ => ?_
      change T.pos (T.triVerts t' (f i)) = T.pos (T.triVerts t i)
      rw [hf i]
    simpa only [Fin.sum_univ_three] using he1
  have hb1 : T.barycenter t ∈ openTriangle (T.triPos t) :=
    ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
  have hb2 : T.barycenter t ∈ openTriangle (T.triPos t') :=
    ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by
      simp only [PeriodicTriangulation.barycenter, triBarycenter]
      rw [← hsum_eq]; push_cast; ring⟩
  exact Set.disjoint_left.mp (T.openTri_disjoint t' t ht'_ne) hb2 hb1

/-- No vertex of a triangle `t_w` can lie in the open primal edge `(u, v)` of `T`. -/
lemma PeriodicTriangulation.not_vertex_in_openSeg (T : PeriodicTriangulation)
    {u v w : T.V} (hadj : T.G.Adj u v) {t_w : T.F} {k_w : Fin 3} (hw : T.triVerts t_w k_w = w) :
    T.pos w ∉ openSeg (T.pos u) (T.pos v) := by
  intro ⟨s, hs0, hs1, hws⟩
  set p := (T.edge_two_faces hadj).choose
  set t := p.1
  set j := p.2
  have htu : T.triVerts t (j + 1) = u := (T.edge_two_faces hadj).choose_spec.1.1
  have htv : T.triVerts t (j + 2) = v := (T.edge_two_faces hadj).choose_spec.1.2
  set p' := T.oppFace (t, j)
  set t' := p'.1
  set j' := p'.2
  have ht'v : T.triVerts t' (j' + 1) = v := by rw [← htv]; exact T.oppFace_verts_1 t j
  have ht'u : T.triVerts t' (j' + 2) = u := by rw [← htu]; exact T.oppFace_verts_2 t j
  -- Neither `t` nor `t'` can equal `t_w`, because no vertex of `t` or `t'` lies in `openSeg u v`.
  have hnot_vert_seg : ∀ (f : T.F) (jf : Fin 3),
      (T.triVerts f (jf + 1) = u ∧ T.triVerts f (jf + 2) = v) ∨
      (T.triVerts f (jf + 1) = v ∧ T.triVerts f (jf + 2) = u) →
      f ≠ t_w := by
    intro f jf hfv heq
    subst heq
    have harea : (0 : ℝ) < triSignedArea (T.triPos f) := T.tri_pos_area f
    rw [triSignedArea_cyclic' (T.triPos f) jf] at harea
    have hkw_eq : k_w = jf ∨ k_w = jf + 1 ∨ k_w = jf + 2 := by
      fin_cases jf <;> fin_cases k_w <;> simp
    rcases hkw_eq with rfl | rfl | rfl
    · have hzero : cross2 (T.triPos f (k_w + 1) - T.triPos f k_w)
          (T.triPos f (k_w + 2) - T.triPos f k_w) = 0 := by
        simp only [PeriodicTriangulation.triPos, hw, hws]
        rcases hfv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
          simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] <;> ring
      linarith
    · have hneq : T.pos u ≠ T.pos v := fun h => hadj.ne (T.pos_injective h)
      rcases hfv with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hEq : T.pos u = ((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v :=
          (congrArg T.pos (h1.symm.trans hw)).trans hws
        have hmul : (s : ℂ) * (T.pos v - T.pos u) = 0 := by
          rw [Complex.ofReal_sub, Complex.ofReal_one] at hEq; linear_combination -hEq
        rcases mul_eq_zero.mp hmul with hs0' | hvu
        · exact absurd (Complex.ofReal_eq_zero.mp hs0') (ne_of_gt hs0)
        · exact hneq (sub_eq_zero.mp hvu).symm
      · have hEq : T.pos v = ((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v :=
          (congrArg T.pos (h1.symm.trans hw)).trans hws
        have hmul : ((1 - s : ℝ) : ℂ) * (T.pos v - T.pos u) = 0 := by
          rw [Complex.ofReal_sub, Complex.ofReal_one] at hEq ⊢; linear_combination hEq
        rcases mul_eq_zero.mp hmul with hs1' | hvu
        · exact absurd (Complex.ofReal_eq_zero.mp hs1') (by linarith)
        · exact hneq (sub_eq_zero.mp hvu).symm
    · have hneq : T.pos u ≠ T.pos v := fun h => hadj.ne (T.pos_injective h)
      rcases hfv with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hEq : T.pos v = ((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v :=
          (congrArg T.pos (h2.symm.trans hw)).trans hws
        have hmul : ((1 - s : ℝ) : ℂ) * (T.pos v - T.pos u) = 0 := by
          rw [Complex.ofReal_sub, Complex.ofReal_one] at hEq ⊢; linear_combination hEq
        rcases mul_eq_zero.mp hmul with hs1' | hvu
        · exact absurd (Complex.ofReal_eq_zero.mp hs1') (by linarith)
        · exact hneq (sub_eq_zero.mp hvu).symm
      · have hEq : T.pos u = ((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v :=
          (congrArg T.pos (h2.symm.trans hw)).trans hws
        have hmul : (s : ℂ) * (T.pos v - T.pos u) = 0 := by
          rw [Complex.ofReal_sub, Complex.ofReal_one] at hEq; linear_combination -hEq
        rcases mul_eq_zero.mp hmul with hs0' | hvu
        · exact absurd (Complex.ofReal_eq_zero.mp hs0') (ne_of_gt hs0)
        · exact hneq (sub_eq_zero.mp hvu).symm
  have ht_ne : t ≠ t_w := hnot_vert_seg t j (Or.inl ⟨htu, htv⟩)
  have ht'_ne : t' ≠ t_w := hnot_vert_seg t' j' (Or.inr ⟨ht'v, ht'u⟩)
  -- On a small open neighborhood `U` of `T.pos w`, the four off-edge barycentric coordinates of
  -- `t` and `t'` remain strictly positive, so `U ⊆ openTriangle t ∪ closedSeg u v ∪ openTriangle t'`.
  have hbt := baryCoords_on_edge (v := T.triPos t) (T.tri_pos_area t) j s
  have hbt' := baryCoords_on_edge (v := T.triPos t') (T.tri_pos_area t') j' (1 - s)
  have hpw_eq1 : ((1 - s : ℝ) : ℂ) * T.triPos t (j + 1) + (s : ℂ) * T.triPos t (j + 2) = T.pos w := by
    simp only [PeriodicTriangulation.triPos, htu, htv, hws]
  have hpw_eq2 : ((1 - (1 - s) : ℝ) : ℂ) * T.triPos t' (j' + 1) + ((1 - s : ℝ) : ℂ) * T.triPos t' (j' + 2) =
      T.pos w := by
    simp only [PeriodicTriangulation.triPos, ht'v, ht'u, hws]; push_cast; ring
  rw [hpw_eq1] at hbt
  rw [hpw_eq2] at hbt'
  let U : Set ℂ :=
    {z | 0 < baryCoords (T.triPos t) z (j + 1) ∧ 0 < baryCoords (T.triPos t) z (j + 2) ∧
         0 < baryCoords (T.triPos t') z (j' + 1) ∧ 0 < baryCoords (T.triPos t') z (j' + 2)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (baryCoords_continuous _ _)).inter
      ((isOpen_lt continuous_const (baryCoords_continuous _ _)).inter
        ((isOpen_lt continuous_const (baryCoords_continuous _ _)).inter
          (isOpen_lt continuous_const (baryCoords_continuous _ _))))
  have hwU : T.pos w ∈ U := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hbt.2.1, hbt.2.2, hbt'.2.1, hbt'.2.2]
  -- Since `T.pos w ∈ closedTriangle (T.triPos t_w) ⊆ closure (openTriangle (T.triPos t_w))`,
  -- `U` must intersect `openTriangle (T.triPos t_w)`!
  have hwt_mem : T.pos w ∈ closedTriangle (T.triPos t_w) := by
    rw [← hw]
    rcases fin3_cases k_w with rfl | rfl | rfl
    · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
    · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
    · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by norm_num, by simp [PeriodicTriangulation.triPos]⟩
  have hclos := mem_closure_openTriangle_of_mem_closedTriangle hwt_mem
  obtain ⟨z, hz_U, hz_open⟩ := mem_closure_iff.mp hclos U hU_open hwU
  -- Check the sign of `cross2 (T.pos u - z) (T.pos v - z)`!
  have hsign1 : baryCoords (T.triPos t) z j =
      cross2 (T.pos u - z) (T.pos v - z) / (2 * triSignedArea (T.triPos t)) := by
    simp only [baryCoords, PeriodicTriangulation.triPos, htu, htv]
  have hsign2 : baryCoords (T.triPos t') z j' =
      -cross2 (T.pos u - z) (T.pos v - z) / (2 * triSignedArea (T.triPos t')) := by
    simp only [baryCoords, PeriodicTriangulation.triPos, ht'v, ht'u, cross2]
    ring
  have harea_t : (0 : ℝ) < triSignedArea (T.triPos t) := T.tri_pos_area t
  have harea_t' : (0 : ℝ) < triSignedArea (T.triPos t') := T.tri_pos_area t'
  rcases lt_trichotomy (cross2 (T.pos u - z) (T.pos v - z)) 0 with hneg | hzero | hpos
  · have hpos' : 0 < baryCoords (T.triPos t') z j' := by
      rw [hsign2]; exact div_pos (by linarith) (by linarith)
    have hz_t' : z ∈ openTriangle (T.triPos t') := by
      refine mem_openTriangle_of_baryCoords_pos harea_t' fun k => ?_
      rcases fin3_tri_cases j' k with rfl | rfl | rfl
      · exact hpos'
      · exact hz_U.2.2.1
      · exact hz_U.2.2.2
    exact Set.disjoint_left.mp (T.openTri_disjoint t' t_w ht'_ne) hz_t' hz_open
  · have hb0 : baryCoords (T.triPos t) z j = 0 := by rw [hsign1, hzero, zero_div]
    have hsum1 : baryCoords (T.triPos t) z (j + 1) + baryCoords (T.triPos t) z (j + 2) = 1 := by
      have hs := baryCoords_sum harea_t z
      rcases fin3_cases j with hj | hj | hj <;> rw [hj] at hb0 ⊢ <;> simp only [Fin.reduceAdd] at hb0 ⊢ <;> linarith
    have hz_seg : z ∈ closedSeg (T.pos u) (T.pos v) := by
      refine ⟨baryCoords (T.triPos t) z (j + 2), le_of_lt hz_U.2.1, by linarith [hz_U.1], ?_⟩
      have hcomb := baryCoords_combo harea_t z
      have h1sub : 1 - baryCoords (T.triPos t) z (j + 2) = baryCoords (T.triPos t) z (j + 1) := by linarith
      rw [h1sub, ← htu, ← htv]
      rcases fin3_cases j with hj | hj | hj <;> rw [hj] at hb0 ⊢ <;>
        simp only [Fin.reduceAdd] at hb0 ⊢ <;>
        rw [hb0] at hcomb <;> simp only [PeriodicTriangulation.triPos, Complex.ofReal_zero, zero_mul, zero_add, add_zero] at hcomb ⊢ <;>
        linear_combination -hcomb
    exact Set.disjoint_left.mp (T.openTriangle_disjoint_closedSeg t_w hadj) hz_open hz_seg
  · have hpos1 : 0 < baryCoords (T.triPos t) z j := by
      rw [hsign1]; exact div_pos hpos (by linarith)
    have hz_t : z ∈ openTriangle (T.triPos t) := by
      refine mem_openTriangle_of_baryCoords_pos harea_t fun k => ?_
      rcases fin3_tri_cases j k with rfl | rfl | rfl
      · exact hpos1
      · exact hz_U.1
      · exact hz_U.2.1
    exact Set.disjoint_left.mp (T.openTri_disjoint t t_w ht_ne) hz_t hz_open

/-! ### 2. Simple Primal Cycles as Lex-Max-CCW Simple Polygons -/

lemma PeriodicTriangulation.isSimplePolygon_of_isSimplePrimalCycle (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) :
    IsSimplePolygon (cyc.map T.pos) := by
  rcases hcyc with ⟨hlen, hnodup, hadj⟩
  refine ⟨by simpa using hlen, hnodup.map T.pos_injective, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < cyc.length := by simpa using i.isLt
    have hj : j.val < cyc.length := by simpa using j.isLt
    have h1 := hadj ⟨i.val, hi⟩
    have h2 := hadj ⟨j.val, hj⟩
    simp only [List.length_map, List.getElem_map]
    apply T.edges_planar h1 h2
    intro hsym
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Sym2.eq_iff.mp hsym with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact hij_val ((List.Nodup.getElem_inj_iff hnodup).mp ha)
    · have h1' : i.val = (j.val + 1) % cyc.length := (List.Nodup.getElem_inj_iff hnodup).mp ha
      have h2' : (i.val + 1) % cyc.length = j.val := (List.Nodup.getElem_inj_iff hnodup).mp hb
      have hmod2 : (j.val + 2) % cyc.length = j.val := by
        calc (j.val + 2) % cyc.length = ((j.val + 1) + 1) % cyc.length := by congr 1
          _ = ((j.val + 1) % cyc.length + 1) % cyc.length := (Nat.mod_add_mod _ _ _).symm
          _ = (i.val + 1) % cyc.length := by rw [← h1']
          _ = j.val := h2'
      by_cases hjlt : j.val + 2 < cyc.length
      · rw [Nat.mod_eq_of_lt hjlt] at hmod2; omega
      · have hsub : (j.val + 2) % cyc.length = j.val + 2 - cyc.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  · intro i j
    have hi := hadj ⟨i.val, by simpa using i.isLt⟩
    have hj := hadj ⟨j.val, by simpa using j.isLt⟩
    simp only [List.length_map, List.getElem_map]
    let p := (T.edge_two_faces hj).choose
    exact T.not_vertex_in_openSeg hi (k_w := p.2 + 1) (T.edge_two_faces hj).choose_spec.1.1

lemma PeriodicTriangulation.isSimplePrimalCycle_rotate (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (d : ℕ) :
    T.IsSimplePrimalCycle (cyc.rotate d) := by
  rcases hcyc with ⟨hlen, hnodup, hadj⟩
  refine ⟨by simpa using hlen, List.nodup_rotate.mpr hnodup, fun i => ?_⟩
  have hk : 0 < cyc.length := by omega
  have hi : i.val < cyc.length := by simpa using i.isLt
  have h1 : (cyc.rotate d)[i.val]'(by simpa using hi) = cyc[(i.val + d) % cyc.length]'(Nat.mod_lt _ hk) := by
    rw [List.getElem_rotate]
  have h2 : (cyc.rotate d)[(i.val + 1) % (cyc.rotate d).length]'(Nat.mod_lt _ (by simpa using hk)) =
      cyc[((i.val + d) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ hk) := by
    simp only [List.length_rotate]
    rw [List.getElem_rotate]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [h1, h2]
  exact hadj ⟨(i.val + d) % cyc.length, Nat.mod_lt _ hk⟩

lemma PeriodicTriangulation.isSimplePrimalCycle_reverse (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) :
    T.IsSimplePrimalCycle cyc.reverse := by
  rcases hcyc with ⟨hlen, hnodup, hadj⟩
  refine ⟨by simpa using hlen, List.nodup_reverse.mpr hnodup, fun i => ?_⟩
  have hk : 0 < cyc.length := by omega
  have hi : i.val < cyc.length := by simpa using i.isLt
  simp only [List.length_reverse]
  rw [List.getElem_reverse, List.getElem_reverse]
  by_cases hlast : i.val + 1 = cyc.length
  · have hmod : (i.val + 1) % cyc.length = 0 := by rw [hlast, Nat.mod_self]
    have hidx1 : cyc.length - 1 - i.val = 0 := by omega
    have hidx2 : cyc.length - 1 - (i.val + 1) % cyc.length = cyc.length - 1 := by rw [hmod]; omega
    have he := hadj ⟨cyc.length - 1, by omega⟩
    have hmod2 : (cyc.length - 1 + 1) % cyc.length = 0 := by
      rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
    have hget1 : cyc[cyc.length - 1 - i.val]'(by omega) =
        cyc[(cyc.length - 1 + 1) % cyc.length]'(Nat.mod_lt _ hk) := by congr 1; omega
    have hget2 : cyc[cyc.length - 1 - (i.val + 1) % cyc.length]'(by omega) =
        cyc[cyc.length - 1]'(by omega) := by congr 1
    rw [hget1, hget2]
    exact he.symm
  · have hlt : i.val + 1 < cyc.length := by omega
    have hmod : (i.val + 1) % cyc.length = i.val + 1 := Nat.mod_eq_of_lt hlt
    let j := cyc.length - 2 - i.val
    have hj : j < cyc.length := by omega
    have he := hadj ⟨j, hj⟩
    have hj1 : (j + 1) % cyc.length = cyc.length - 1 - i.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hget1 : cyc[cyc.length - 1 - i.val]'(by omega) = cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ hk) := by
      congr 1; exact hj1.symm
    have hget2 : cyc[cyc.length - 1 - (i.val + 1) % cyc.length]'(by omega) = cyc[j]'hj := by
      congr 1; rw [hmod]; omega
    rw [hget1, hget2]
    exact he.symm

/-- For a simple polygon `P` whose vertex `0` is the unique lex-max, the corner signed area
`triSignedArea ![P[0], P[1], P[last]]` is nonzero! -/
lemma triSignedArea_lexMax_ne_zero {P : List ℂ} (hP : IsSimplePolygon P)
    (hlex : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by have := hP.1; omega))) :
    triSignedArea ![P[0]'(by have := hP.1; omega), P[1]'(by have := hP.1; omega),
      P[P.length - 1]'(by have := hP.1; omega)] ≠ 0 := by
  have hk : 3 ≤ P.length := hP.1
  intro hzero
  rw [triSignedArea_eq_half_cross2] at hzero
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hzero
  have hc0 : cross2 (P[1]'(by omega) - P[0]'(by omega))
      (P[P.length - 1]'(by omega) - P[0]'(by omega)) = 0 := by linarith
  have h1 : lexLt (P[1]'(by omega) - P[0]'(by omega)) 0 := by
    have := hlex ⟨1, by omega⟩ (by norm_num)
    unfold lexLt at this ⊢
    rcases this with h | ⟨h1, h2⟩
    · exact Or.inl (by simp; linarith)
    · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
  have h2 : lexLt (P[P.length - 1]'(by omega) - P[0]'(by omega)) 0 := by
    have := hlex ⟨P.length - 1, by omega⟩ (by dsimp; omega)
    unfold lexLt at this ⊢
    rcases this with h | ⟨h1, h2⟩
    · exact Or.inl (by simp; linarith)
    · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
  have hne1 : P[1]'(by omega) - P[0]'(by omega) ≠ 0 := fun h => by
    rw [h] at h1; exact lexLt_irrefl 0 h1
  have hne2 : P[P.length - 1]'(by omega) - P[0]'(by omega) ≠ 0 := fun h => by
    rw [h] at h2; exact lexLt_irrefl 0 h2
  -- Two nonzero vectors with `lexLt · 0` and `cross2 = 0` must be positive multiples of each other!
  have hpos_ratio : ∃ t : ℝ, 0 < t ∧
      P[P.length - 1]'(by omega) - P[0]'(by omega) = (t : ℂ) * (P[1]'(by omega) - P[0]'(by omega)) := by
    set u := P[1]'(by omega) - P[0]'(by omega)
    set w := P[P.length - 1]'(by omega) - P[0]'(by omega)
    unfold cross2 at hc0
    unfold lexLt at h1 h2
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    by_cases hu_re : u.re = 0
    · have hu_im : u.im < 0 := by
        rcases h1 with h | ⟨_, h⟩
        · linarith
        · exact h
      have hw_re : w.re = 0 := by
        have hprod : u.im * w.re = 0 := by linarith [hc0, show u.re * w.im = 0 by rw [hu_re, zero_mul]]
        rcases mul_eq_zero.mp hprod with h | h
        · linarith
        · exact h
      have hw_im : w.im < 0 := by
        rcases h2 with h | ⟨_, h⟩
        · linarith
        · exact h
      refine ⟨w.im / u.im, div_pos_of_neg_of_neg hw_im hu_im, ?_⟩
      apply Complex.ext
      · simp [hu_re, hw_re]
      · simp [Complex.mul_im, hu_re]; field_simp [ne_of_lt hu_im]
    · have hu_neg : u.re < 0 := by
        rcases h1 with h | ⟨h, _⟩
        · exact h
        · exact absurd h hu_re
      have hw_neg : w.re < 0 := by
        rcases h2 with h | ⟨h, _⟩
        · exact h
        · have hprod : u.re * w.im = 0 := by linarith [hc0, show u.im * w.re = 0 by rw [h, mul_zero]]
          rcases mul_eq_zero.mp hprod with h' | h'
          · exact absurd h' hu_re
          · exact absurd (Complex.ext h h') hne2
      refine ⟨w.re / u.re, div_pos_of_neg_of_neg hw_neg hu_neg, ?_⟩
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp [ne_of_lt hu_neg]
      · simp [Complex.mul_im]; field_simp [ne_of_lt hu_neg]; linarith
  rcases hpos_ratio with ⟨t, ht_pos, htw⟩
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · -- `P[last] ∈ openSeg P[0] P[1]`!
    have hmem : P[P.length - 1]'(by omega) ∈ openSeg (P[0]'(by omega)) (P[1]'(by omega)) :=
      ⟨t, ht_pos, ht1, by push_cast; linear_combination htw⟩
    have h0mod : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hno := hP.2.2.2 ⟨0, by omega⟩ ⟨P.length - 1, by omega⟩
    simp only [h0mod] at hno
    exact hno hmem
  · simp only [Complex.ofReal_one, one_mul, sub_left_inj] at htw
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp htw
    omega
  · -- `P[1] ∈ openSeg P[last] P[0]`!
    have hmem : P[1]'(by omega) ∈ openSeg (P[P.length - 1]'(by omega)) (P[0]'(by omega)) := by
      refine ⟨1 - t⁻¹, by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ ht1,
        by linarith [inv_pos.mpr ht_pos], ?_⟩
      have hsub : P[1]'(by omega) - P[0]'(by omega) = ((t⁻¹ : ℝ) : ℂ) * (P[P.length - 1]'(by omega) - P[0]'(by omega)) := by
        rw [htw, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt ht_pos), Complex.ofReal_one, one_mul]
      have h1m : ((1 - (1 - t⁻¹ : ℝ) : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by congr 1; ring
      rw [h1m, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination hsub
    have hLmod : (P.length - 1 + 1) % P.length = 0 := by
      rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
    have hno := hP.2.2.2 ⟨P.length - 1, by omega⟩ ⟨1, by omega⟩
    simp only [hLmod] at hno
    exact hno hmem

/-- If a simple polygon `P` has its lex-max at index `0` and NEGATIVE corner signed area,
then `windingSum P z ∈ {0, -2π}` for all `z ∉ polyTrace P`! -/
lemma windingSum_eq_zero_or_neg_two_pi_of_lexMax_cw {P : List ℂ} (hP : IsSimplePolygon P)
    (hlex : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by have := hP.1; omega)))
    (hneg : triSignedArea ![P[0]'(by have := hP.1; omega), P[1]'(by have := hP.1; omega),
      P[P.length - 1]'(by have := hP.1; omega)] < 0)
    {z : ℂ} (hz : z ∉ polyTrace P) :
    windingSum P z = 0 ∨ windingSum P z = -(2 * Real.pi) := by
  have hk : 3 ≤ P.length := hP.1
  let Q := P.reverse.rotate (P.length - 1)
  have hQ_len : Q.length = P.length := by simp [Q]
  have hQ_get : ∀ i : Fin Q.length, Q[i.val] = P[(P.length - i.val) % P.length]'(Nat.mod_lt _ (by omega)) := by
    intro i
    have hi : i.val < P.length := by simpa [Q] using i.isLt
    change (P.reverse.rotate (P.length - 1))[i.val]'(by simp [hi]) = _
    rw [List.getElem_rotate, List.getElem_reverse]
    simp only [List.length_reverse]
    congr 1
    by_cases hi0 : i.val = 0
    · rw [hi0]
      simp only [zero_add, Nat.mod_eq_of_lt (show P.length - 1 < P.length by omega),
        Nat.sub_self, Nat.sub_zero, Nat.mod_self]
    · have hmod : (i.val + (P.length - 1)) % P.length = i.val - 1 := by
        rw [show i.val + (P.length - 1) = P.length + (i.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
  have hQ0 : Q[0]'(by omega) = P[0]'(by omega) := by
    have := hQ_get ⟨0, by omega⟩; simpa [Nat.mod_self] using this
  have hQ1 : Q[1]'(by omega) = P[P.length - 1]'(by omega) := by
    have := hQ_get ⟨1, by omega⟩
    simpa [Nat.mod_eq_of_lt (show P.length - 1 < P.length by omega)] using this
  have hQL : Q[Q.length - 1]'(by omega) = P[1]'(by omega) := by
    have := hQ_get ⟨Q.length - 1, by omega⟩
    have h1 : (P.length - (Q.length - 1)) % P.length = 1 := by
      rw [hQ_len, show P.length - (P.length - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    simpa [h1] using this
  have hQ_ccw : IsLexMaxCCW Q := by
    refine ⟨isSimplePolygon_rotate (isSimplePolygon_reverse hP) _, by omega, ?_, ?_⟩
    · intro j hj0
      rw [hQ_get j, hQ0]
      have hjlt : j.val < P.length := by omega
      have hne0 : (P.length - j.val) % P.length ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact hlex ⟨(P.length - j.val) % P.length, Nat.mod_lt _ (by omega)⟩ hne0
    · rw [hQ0, hQ1, hQL]
      have hswap : triSignedArea ![P[0]'(by omega), P[P.length - 1]'(by omega), P[1]'(by omega)] =
          -triSignedArea ![P[0]'(by omega), P[1]'(by omega), P[P.length - 1]'(by omega)] := by
        simp only [triSignedArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im]
        ring
      linarith
  have hzQ : z ∉ polyTrace Q := by
    rw [show polyTrace Q = polyTrace P by
      simp only [Q, polyTrace_rotate, polyTrace_reverse P (by omega)]]
    exact hz
  have hsum : windingSum Q z = -windingSum P z := by
    simp only [Q, windingSum_rotate, windingSum_reverse P (by omega) hz]
  rcases windingSum_eq_zero_or_two_pi hQ_ccw hzQ with h0 | h2pi
  · left; linarith
  · right; linarith

/-- If a simple polygon `P` has its lex-max at index `0` and achieves `windingSum P z = 2π` at some
`z ∉ polyTrace P`, then `IsLexMaxCCW P` holds! -/
lemma isLexMaxCCW_of_lexMax_of_winding_two_pi {P : List ℂ} (hP : IsSimplePolygon P)
    (hlex : ∀ j : Fin P.length, j.val ≠ 0 → lexLt P[j.val] (P[0]'(by have := hP.1; omega)))
    {z : ℂ} (hz : z ∉ polyTrace P) (hw : windingSum P z = 2 * Real.pi) :
    IsLexMaxCCW P := by
  have hk : 3 ≤ P.length := hP.1
  have hne := triSignedArea_lexMax_ne_zero hP hlex
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rcases windingSum_eq_zero_or_neg_two_pi_of_lexMax_cw hP hlex hneg hz with h0 | h2
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  · exact ⟨hP, hk, hlex, hpos⟩

/-- Orient any simple primal cycle `cyc` in `T` (by rotating and optionally reversing) to make
`cyc'.map T.pos` satisfy `IsLexMaxCCW` while preserving vertex set, trace, and `|windingSum|`. -/
lemma PeriodicTriangulation.orient_lexMaxCCW (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) :
    ∃ cyc' : List T.V, T.IsSimplePrimalCycle cyc' ∧ IsLexMaxCCW (cyc'.map T.pos) ∧
      (∀ v, v ∈ cyc' ↔ v ∈ cyc) ∧
      polyTrace (cyc'.map T.pos) = polyTrace (cyc.map T.pos) ∧
      ∀ z, z ∉ polyTrace (cyc.map T.pos) →
        windingSum (cyc'.map T.pos) z = windingSum (cyc.map T.pos) z ∨
        windingSum (cyc'.map T.pos) z = -windingSum (cyc.map T.pos) z := by
  have hP := T.isSimplePolygon_of_isSimplePrimalCycle hcyc
  have hk : 3 ≤ cyc.length := hcyc.1
  obtain ⟨i₀, hi₀⟩ := exists_lexMax_index (cyc.map T.pos) (by simpa using (show 1 ≤ cyc.length by omega))
    hP.2.1
  let cyc₁ := cyc.rotate i₀.val
  have hcyc₁ : T.IsSimplePrimalCycle cyc₁ := T.isSimplePrimalCycle_rotate hcyc i₀.val
  have hP₁ : IsSimplePolygon (cyc₁.map T.pos) := T.isSimplePolygon_of_isSimplePrimalCycle hcyc₁
  have hmap₁ : cyc₁.map T.pos = (cyc.map T.pos).rotate i₀.val := List.map_rotate T.pos cyc i₀.val
  have hlex₁ : ∀ j : Fin (cyc₁.map T.pos).length, j.val ≠ 0 →
      lexLt (cyc₁.map T.pos)[j.val] ((cyc₁.map T.pos)[0]'(by simp [cyc₁]; omega)) := by
    intro j hj0
    simp only [hmap₁, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt i₀.isLt]
    refine hi₀ ⟨(j.val + i₀.val) % (cyc.map T.pos).length, Nat.mod_lt _ (by simp; omega)⟩ ?_
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    have h1 : (j.val + i₀.val) % (cyc.map T.pos).length = i₀.val := hv
    have hi0lt := i₀.isLt
    have hj_lt : j.val < (cyc.map T.pos).length := by simpa [cyc₁] using j.isLt
    by_cases hlt : j.val + i₀.val < (cyc.map T.pos).length
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hne := triSignedArea_lexMax_ne_zero hP₁ hlex₁
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let cyc₂ := cyc₁.reverse.rotate (cyc₁.length - 1)
    have hcyc₂ : T.IsSimplePrimalCycle cyc₂ :=
      T.isSimplePrimalCycle_rotate (T.isSimplePrimalCycle_reverse hcyc₁) _
    have hP₂ : IsSimplePolygon (cyc₂.map T.pos) := T.isSimplePolygon_of_isSimplePrimalCycle hcyc₂
    have hmap₂ : cyc₂.map T.pos = (cyc₁.map T.pos).reverse.rotate ((cyc₁.map T.pos).length - 1) := by
      simp only [cyc₂, List.map_rotate, List.map_reverse, List.length_map]
    -- Show `IsLexMaxCCW (cyc₂.map T.pos)` directly!
    set P₁ := cyc₁.map T.pos
    set Q := cyc₂.map T.pos
    have hQ_len : Q.length = P₁.length := by simp [Q, hmap₂]
    have hQ_get : ∀ i : Fin Q.length, Q[i.val] = P₁[(P₁.length - i.val) % P₁.length]'(Nat.mod_lt _ (by simp [P₁, cyc₁]; omega)) := by
      intro i
      have hi : i.val < P₁.length := by omega
      simp only [Q, hmap₂]
      rw [List.getElem_rotate, List.getElem_reverse]
      simp only [List.length_reverse]
      congr 1
      by_cases hi0 : i.val = 0
      · rw [hi0]
        simp only [zero_add, Nat.mod_eq_of_lt (show P₁.length - 1 < P₁.length by simp [P₁, cyc₁]; omega),
          Nat.sub_self, Nat.sub_zero, Nat.mod_self]
      · have hmod : (i.val + (P₁.length - 1)) % P₁.length = i.val - 1 := by
          rw [show i.val + (P₁.length - 1) = P₁.length + (i.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
    have hQ0 : Q[0]'(by simp [Q, cyc₂, cyc₁]; omega) = P₁[0]'(by simp [P₁, cyc₁]; omega) := by
      have := hQ_get ⟨0, by simp [Q, cyc₂, cyc₁]; omega⟩; simpa [Nat.mod_self] using this
    have hQ1 : Q[1]'(by simp [Q, cyc₂, cyc₁]; omega) = P₁[P₁.length - 1]'(by simp [P₁, cyc₁]; omega) := by
      have := hQ_get ⟨1, by simp [Q, cyc₂, cyc₁]; omega⟩
      simpa [Nat.mod_eq_of_lt (show P₁.length - 1 < P₁.length by simp [P₁, cyc₁]; omega)] using this
    have hQL : Q[Q.length - 1]'(by simp [Q, cyc₂, cyc₁]; omega) = P₁[1]'(by simp [P₁, cyc₁]; omega) := by
      have := hQ_get ⟨Q.length - 1, by simp [Q, cyc₂, cyc₁]; omega⟩
      have h1 : (P₁.length - (Q.length - 1)) % P₁.length = 1 := by
        rw [hQ_len, show P₁.length - (P₁.length - 1) = 1 by simp [P₁, cyc₁]; omega,
          Nat.mod_eq_of_lt (by simp [P₁, cyc₁]; omega)]
      simpa [h1] using this
    have hQ_ccw : IsLexMaxCCW Q := by
      refine ⟨hP₂, by simp [Q, cyc₂, cyc₁]; omega, ?_, ?_⟩
      · intro j hj0
        rw [hQ_get j, hQ0]
        have hjlt : j.val < P₁.length := by omega
        have hne0 : (P₁.length - j.val) % P₁.length ≠ 0 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact hlex₁ ⟨(P₁.length - j.val) % P₁.length, Nat.mod_lt _ (by omega)⟩ hne0
      · rw [hQ0, hQ1, hQL]
        have hswap : triSignedArea ![P₁[0]'(by simp [P₁, cyc₁]; omega),
            P₁[P₁.length - 1]'(by simp [P₁, cyc₁]; omega), P₁[1]'(by simp [P₁, cyc₁]; omega)] =
            -triSignedArea ![P₁[0]'(by simp [P₁, cyc₁]; omega),
            P₁[1]'(by simp [P₁, cyc₁]; omega), P₁[P₁.length - 1]'(by simp [P₁, cyc₁]; omega)] := by
          simp only [triSignedArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im]
          ring
        linarith
    refine ⟨cyc₂, hcyc₂, hQ_ccw, ?_, ?_, ?_⟩
    · intro v; simp [cyc₂, cyc₁, List.mem_rotate, List.mem_reverse]
    · change polyTrace Q = polyTrace (cyc.map T.pos)
      rw [hmap₂, polyTrace_rotate, polyTrace_reverse P₁ (by simp [P₁, cyc₁]; omega), hmap₁, polyTrace_rotate]
    · intro z hz
      right
      have hz₁ : z ∉ polyTrace P₁ := by simpa only [P₁, hmap₁, polyTrace_rotate] using hz
      change windingSum Q z = -windingSum (cyc.map T.pos) z
      rw [hmap₂, windingSum_rotate, windingSum_reverse P₁ (by simp [P₁, cyc₁]; omega) hz₁, hmap₁, windingSum_rotate]
  · refine ⟨cyc₁, hcyc₁, ⟨hP₁, by simp [cyc₁]; omega, hlex₁, hpos⟩, ?_, ?_, ?_⟩
    · intro v; simp [cyc₁, List.mem_rotate]
    · simp only [hmap₁, polyTrace_rotate]
    · intro z _; left; simp only [hmap₁, windingSum_rotate]

/-! ### 3. Interior Faces and Exact Boundary Matching -/

/-- Radius bound for all vertices of a list `cyc : List T.V`. -/
noncomputable def PeriodicTriangulation.cycRadius (T : PeriodicTriangulation) (cyc : List T.V) : ℝ :=
  cyc.foldr (fun v acc => max ‖T.pos v‖ acc) 0

lemma PeriodicTriangulation.cycRadius_nonneg (T : PeriodicTriangulation) (cyc : List T.V) :
    0 ≤ T.cycRadius cyc := by
  induction cyc with
  | nil => exact le_refl 0
  | cons v vs ih => exact le_trans ih (le_max_right _ _)

lemma PeriodicTriangulation.norm_pos_le_cycRadius (T : PeriodicTriangulation) (cyc : List T.V)
    {v : T.V} (hv : v ∈ cyc) :
    ‖T.pos v‖ ≤ T.cycRadius cyc := by
  induction cyc with
  | nil => simp at hv
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact le_max_left _ _
    · exact le_trans (ih hv') (le_max_right _ _)

/-- Finite set of interior triangles of a simple primal cycle `cyc` in `T`. -/
noncomputable def PeriodicTriangulation.interiorFaces (T : PeriodicTriangulation) (cyc : List T.V) :
    Finset T.F :=
  (T.ballFacesFinset 0 (T.cycRadius cyc + 2 * T.dMax + 1)).filter
    (fun t => windingSum (cyc.map T.pos) (T.barycenter t) = 2 * Real.pi)

lemma PeriodicTriangulation.mem_interiorFaces_iff (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (t : T.F) :
    t ∈ T.interiorFaces cyc ↔ windingSum (cyc.map T.pos) (T.barycenter t) = 2 * Real.pi := by
  unfold PeriodicTriangulation.interiorFaces
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hw => ⟨?_, hw⟩⟩
  refine T.mem_ballFacesFinset_of_verts_le 0 (T.cycRadius cyc + 2 * T.dMax + 1) fun j => ?_
  by_contra hgt
  push_neg at hgt
  have hbt_open : T.barycenter t ∈ closedTriangle (T.triPos t) :=
    ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
  have hdist : ‖T.pos (T.triVerts t j) - T.barycenter t‖ ≤ T.dMax :=
    T.dist_vert_le_dMax_of_mem_closedTriangle t hbt_open j
  have hbnorm : T.cycRadius cyc + 1 ≤ ‖T.barycenter t - 0‖ := by
    simp only [sub_zero] at hgt ⊢
    have htri : ‖T.pos (T.triVerts t j)‖ ≤ ‖T.pos (T.triVerts t j) - T.barycenter t‖ + ‖T.barycenter t‖ := by
      simpa using norm_add_le (T.pos (T.triVerts t j) - T.barycenter t) (T.barycenter t)
    linarith [T.dMax_pos]
  have hPin : ∀ p ∈ cyc.map T.pos, ‖p - 0‖ < T.cycRadius cyc + 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    simp only [sub_zero]
    linarith [T.norm_pos_le_cycRadius cyc hv]
  have hzero := windingSum_eq_zero_of_outside_disk (cyc.map T.pos)
    (by simp; have := hcyc.1; omega) hPin hbnorm
  linarith [Real.pi_pos]

/-- `windingSum (cyc.map T.pos)` is constant on every open triangle `openTriangle (T.triPos t)`. -/
lemma PeriodicTriangulation.windingSum_eq_barycenter_of_mem_openTriangle (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (t : T.F)
    {z : ℂ} (hz : z ∈ openTriangle (T.triPos t)) :
    windingSum (cyc.map T.pos) z = windingSum (cyc.map T.pos) (T.barycenter t) := by
  rcases hz with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  let γ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * T.barycenter t +
    (s : ℂ) * ((a : ℂ) * T.triPos t 0 + (b : ℂ) * T.triPos t 1 + (c : ℂ) * T.triPos t 2)
  have hγ_open : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ openTriangle (T.triPos t) := by
    intro s ⟨hs0, hs1⟩
    refine ⟨(1 - s) / 3 + s * a, (1 - s) / 3 + s * b, (1 - s) / 3 + s * c,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    simp only [γ, PeriodicTriangulation.barycenter, triBarycenter]
    push_cast; ring
  have havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (cyc.map T.pos).length,
      γ s ∉ closedSeg (cyc.map T.pos)[i.val]
        ((cyc.map T.pos)[(i.val + 1) % (cyc.map T.pos).length]'(Nat.mod_lt _ (by simp; have := hcyc.1; omega))) := by
    intro s hs i
    simp only [List.length_map, List.getElem_map]
    exact Set.disjoint_left.mp
      (T.openTriangle_disjoint_closedSeg t (hcyc.2.2 ⟨i.val, by simpa using i.isLt⟩))
      (hγ_open s hs)
  have hconst := windingSum_const_on_path (cyc.map T.pos) (by simp; have := hcyc.1; omega)
    (by fun_prop : ContinuousOn γ (Set.Icc 0 1)) havoid
  simpa [γ] using hconst.symm

lemma PeriodicTriangulation.barycenter_not_mem_polyTrace (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (t : T.F) :
    T.barycenter t ∉ polyTrace (cyc.map T.pos) := by
  intro ⟨i, hi⟩
  simp only [List.length_map, List.getElem_map] at hi
  have hb : T.barycenter t ∈ openTriangle (T.triPos t) :=
    ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
  exact Set.disjoint_left.mp
    (T.openTriangle_disjoint_closedSeg t (hcyc.2.2 ⟨i.val, by simpa using i.isLt⟩)) hb hi

/-- Winding number jump between adjacent faces `t` and `(T.oppFace (t, j)).1`! -/
lemma PeriodicTriangulation.windingSum_barycenter_oppFace (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (t : T.F) (j : Fin 3) :
    let u := T.triVerts t (j + 1)
    let v := T.triVerts t (j + 2)
    let t' := (T.oppFace (t, j)).1
    (∃ i : Fin cyc.length, cyc[i.val] = u ∧
        cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by have := hcyc.1; omega)) = v) →
      windingSum (cyc.map T.pos) (T.barycenter t) -
        windingSum (cyc.map T.pos) (T.barycenter t') = 2 * Real.pi := by
  intro u v t' ⟨i, hiu, hiv⟩
  have hk : 3 ≤ cyc.length := hcyc.1
  have hP := T.isSimplePolygon_of_isSimplePrimalCycle hcyc
  set j' := (T.oppFace (t, j)).2
  have ht'v : T.triVerts t' (j' + 1) = v := T.oppFace_verts_1 t j
  have ht'u : T.triVerts t' (j' + 2) = u := T.oppFace_verts_2 t j
  have hne_uv : T.pos v - T.pos u ≠ 0 :=
    sub_ne_zero.mpr (fun h => (T.tri_adj t (j + 2) (j + 1) (fin3_add2_ne_add1 j)).ne (T.pos_injective h))
  have hnorm_pos : 0 < ‖T.pos v - T.pos u‖ := norm_pos_iff.mpr hne_uv
  let m := (T.pos u + T.pos v) / 2
  let n_L := Complex.I * (T.pos v - T.pos u) / ((‖T.pos v - T.pos u‖ : ℝ) : ℂ)
  -- `windingSum_jump_across_edge` gives `δ₁ > 0` for edge `i`.
  have hjmp := windingSum_jump_across_edge hP ⟨i.val, by simpa using i.isLt⟩
  have hgi1 : (cyc.map T.pos)[i.val]'(by simpa using i.isLt) = T.pos u := by simp [hiu]
  have hgi2 : (cyc.map T.pos)[(i.val + 1) % (cyc.map T.pos).length]'(Nat.mod_lt _ (by simp; omega)) = T.pos v := by
    simp only [List.length_map, List.getElem_map, hiv]
  simp only [hgi1, hgi2] at hjmp
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hjmp
  -- For small `ε > 0`, `m + ε n_L ∈ openTriangle t` and `m - ε n_L ∈ openTriangle t'`.
  have hbt := baryCoords_on_edge (v := T.triPos t) (T.tri_pos_area t) j (1 / 2 : ℝ)
  have hbt' := baryCoords_on_edge (v := T.triPos t') (T.tri_pos_area t') j' (1 / 2 : ℝ)
  have hm_eq1 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * T.triPos t (j + 1) + ((1 / 2 : ℝ) : ℂ) * T.triPos t (j + 2) = m := by
    simp only [PeriodicTriangulation.triPos, m]; push_cast; ring
  have hm_eq2 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * T.triPos t' (j' + 1) + ((1 / 2 : ℝ) : ℂ) * T.triPos t' (j' + 2) = m := by
    simp only [PeriodicTriangulation.triPos, ht'v, ht'u, m]; push_cast; ring
  rw [hm_eq1] at hbt
  rw [hm_eq2] at hbt'
  let U : Set ℂ :=
    {z | 0 < baryCoords (T.triPos t) z (j + 1) ∧ 0 < baryCoords (T.triPos t) z (j + 2) ∧
         0 < baryCoords (T.triPos t') z (j' + 1) ∧ 0 < baryCoords (T.triPos t') z (j' + 2)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (baryCoords_continuous _ _)).inter
      ((isOpen_lt continuous_const (baryCoords_continuous _ _)).inter
        ((isOpen_lt continuous_const (baryCoords_continuous _ _)).inter
          (isOpen_lt continuous_const (baryCoords_continuous _ _))))
  have hmU : m ∈ U := ⟨by linarith [hbt.2.1], by linarith [hbt.2.2],
    by linarith [hbt'.2.1], by linarith [hbt'.2.2]⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hU_open m hmU
  let ε := min (δ₁ / 2) (δ₂ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hnorm_nL : ‖n_L‖ = 1 := by
    simp only [n_L, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hnorm_pos, div_self (ne_of_gt hnorm_pos)]
  have hdist_plus : dist (m + (ε : ℂ) * n_L) m < δ₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε_pos, hnorm_nL, mul_one]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdist_minus : dist (m - (ε : ℂ) * n_L) m < δ₂ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε_pos, hnorm_nL, mul_one]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hU_plus := hδ₂ hdist_plus
  have hU_minus := hδ₂ hdist_minus
  -- Compute `cross2 (u - (m ± ε n_L)) (v - (m ± ε n_L)) = ± ε ‖v - u‖`!
  have hcross_plus : cross2 (T.pos u - (m + (ε : ℂ) * n_L)) (T.pos v - (m + (ε : ℂ) * n_L)) =
      ε * ‖T.pos v - T.pos u‖ := by
    have hsq : ((T.pos v).re - (T.pos u).re) ^ 2 + ((T.pos v).im - (T.pos u).im) ^ 2 = ‖T.pos v - T.pos u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
    have hnorm_ne : ‖T.pos v - T.pos u‖ ≠ 0 := ne_of_gt hnorm_pos
    have h1 : cross2 (T.pos u - (m + (ε : ℂ) * n_L)) (T.pos v - (m + (ε : ℂ) * n_L)) =
        ε * (((T.pos v).re - (T.pos u).re) ^ 2 + ((T.pos v).im - (T.pos u).im) ^ 2) / ‖T.pos v - T.pos u‖ := by
      simp only [m, n_L, cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_sub, add_zero, sub_zero]
      field_simp [hnorm_ne]; ring
    rw [h1, hsq]; field_simp [hnorm_ne]
  have hcross_minus : cross2 (T.pos v - (m - (ε : ℂ) * n_L)) (T.pos u - (m - (ε : ℂ) * n_L)) =
      ε * ‖T.pos v - T.pos u‖ := by
    have hsq : ((T.pos v).re - (T.pos u).re) ^ 2 + ((T.pos v).im - (T.pos u).im) ^ 2 = ‖T.pos v - T.pos u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
    have hnorm_ne : ‖T.pos v - T.pos u‖ ≠ 0 := ne_of_gt hnorm_pos
    have h1 : cross2 (T.pos v - (m - (ε : ℂ) * n_L)) (T.pos u - (m - (ε : ℂ) * n_L)) =
        ε * (((T.pos v).re - (T.pos u).re) ^ 2 + ((T.pos v).im - (T.pos u).im) ^ 2) / ‖T.pos v - T.pos u‖ := by
      simp only [m, n_L, cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_sub, add_zero, sub_zero]
      field_simp [hnorm_ne]; ring
    rw [h1, hsq]; field_simp [hnorm_ne]
  have hmem_plus : m + (ε : ℂ) * n_L ∈ openTriangle (T.triPos t) := by
    refine mem_openTriangle_of_baryCoords_pos (T.tri_pos_area t) fun k => ?_
    rcases fin3_tri_cases j k with rfl | rfl | rfl
    · simp only [baryCoords, PeriodicTriangulation.triPos]
      rw [hcross_plus]
      exact div_pos (mul_pos hε_pos hnorm_pos) (by linarith [T.tri_pos_area t])
    · exact hU_plus.1
    · exact hU_plus.2.1
  have hmem_minus : m - (ε : ℂ) * n_L ∈ openTriangle (T.triPos t') := by
    refine mem_openTriangle_of_baryCoords_pos (T.tri_pos_area t') fun k => ?_
    rcases fin3_tri_cases j' k with rfl | rfl | rfl
    · simp only [baryCoords, PeriodicTriangulation.triPos, ht'v, ht'u]
      rw [hcross_minus]
      exact div_pos (mul_pos hε_pos hnorm_pos) (by linarith [T.tri_pos_area t'])
    · exact hU_minus.2.2.1
    · exact hU_minus.2.2.2
  have hw_plus := T.windingSum_eq_barycenter_of_mem_openTriangle hcyc t hmem_plus
  have hw_minus := T.windingSum_eq_barycenter_of_mem_openTriangle hcyc t' hmem_minus
  have hjmp' := (hδ₁ ε hε_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2.2
  linarith

/-- Across a non-cycle edge of `T`, adjacent face barycenters have the SAME winding number! -/
lemma PeriodicTriangulation.windingSum_barycenter_oppFace_eq (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (t : T.F) (j : Fin 3)
    (hnot : ∀ i : Fin cyc.length,
      s(cyc[i.val], cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by have := hcyc.1; omega))) ≠
      s(T.triVerts t (j + 1), T.triVerts t (j + 2))) :
    windingSum (cyc.map T.pos) (T.barycenter t) =
      windingSum (cyc.map T.pos) (T.barycenter (T.oppFace (t, j)).1) := by
  have hk : 3 ≤ cyc.length := hcyc.1
  set u := T.triVerts t (j + 1)
  set v := T.triVerts t (j + 2)
  set t' := (T.oppFace (t, j)).1
  set j' := (T.oppFace (t, j)).2
  have ht'v : T.triVerts t' (j' + 1) = v := T.oppFace_verts_1 t j
  have ht'u : T.triVerts t' (j' + 2) = u := T.oppFace_verts_2 t j
  let m := (T.pos u + T.pos v) / 2
  have hm_open : m ∈ openSeg (T.pos u) (T.pos v) :=
    ⟨1 / 2, by norm_num, by norm_num, by simp only [m]; push_cast; ring⟩
  have hm_not : m ∉ polyTrace (cyc.map T.pos) := by
    intro ⟨i, hi⟩
    simp only [List.length_map, List.getElem_map] at hi
    rcases hi with ⟨s, hs0, hs1, hms⟩
    have hadj_i := hcyc.2.2 ⟨i.val, by simpa using i.isLt⟩
    have hadj_t := T.tri_adj t (j + 1) (j + 2) (fin3_add1_ne_add2 j)
    by_cases hs0' : s = 0
    · rw [hs0'] at hms; simp at hms
      let p := (T.edge_two_faces hadj_i).choose
      exact T.not_vertex_in_openSeg hadj_t (k_w := p.2 + 1) (T.edge_two_faces hadj_i).choose_spec.1.1
        (hms ▸ hm_open)
    · by_cases hs1' : s = 1
      · rw [hs1'] at hms; simp at hms
        let p := (T.edge_two_faces hadj_i).choose
        exact T.not_vertex_in_openSeg hadj_t (k_w := p.2 + 2) (T.edge_two_faces hadj_i).choose_spec.1.2
          (hms ▸ hm_open)
      · have hm_open_i : m ∈ openSeg (T.pos cyc[i.val])
            (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))) :=
          ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hms⟩
        exact Set.disjoint_left.mp
          (T.edges_planar hadj_i hadj_t (hnot ⟨i.val, by simpa using i.isLt⟩)) hm_open_i hm_open
  -- Path `[barycenter t, m]` stays in `openTriangle t` for `s < 1`, and equals `m ∉ polyTrace` at `s = 1`.
  have hseg_eq : ∀ (f : T.F) (jf : Fin 3),
      (T.triVerts f (jf + 1) = u ∧ T.triVerts f (jf + 2) = v) ∨
      (T.triVerts f (jf + 1) = v ∧ T.triVerts f (jf + 2) = u) →
      windingSum (cyc.map T.pos) (T.barycenter f) = windingSum (cyc.map T.pos) m := by
    intro f jf hfv
    let γ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * T.barycenter f + (s : ℂ) * m
    have havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (cyc.map T.pos).length,
        γ s ∉ closedSeg (cyc.map T.pos)[i.val]
          ((cyc.map T.pos)[(i.val + 1) % (cyc.map T.pos).length]'(Nat.mod_lt _ (by simp; omega))) := by
      intro s ⟨hs0, hs1⟩ i
      by_cases hs1' : s = 1
      · subst hs1'; simp only [γ, sub_self, Complex.ofReal_zero, zero_mul, zero_add,
          Complex.ofReal_one, one_mul]
        exact fun h => hm_not ⟨i, h⟩
      · have hs_lt : s < 1 := lt_of_le_of_ne hs1 hs1'
        have hopen : γ s ∈ openTriangle (T.triPos f) := by
          have hm_half : m = ((1 / 2 : ℝ) : ℂ) * T.triPos f (jf + 1) +
              ((1 / 2 : ℝ) : ℂ) * T.triPos f (jf + 2) := by
            simp only [PeriodicTriangulation.triPos, m]
            rcases hfv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast <;> ring
          have hcomb : γ s = (((1 - s) / 3 : ℝ) : ℂ) * T.triPos f jf +
              (((1 - s) / 3 + s / 2 : ℝ) : ℂ) * T.triPos f (jf + 1) +
              (((1 - s) / 3 + s / 2 : ℝ) : ℂ) * T.triPos f (jf + 2) := by
            simp only [γ, PeriodicTriangulation.barycenter, triBarycenter, hm_half]
            rcases fin3_cases jf with rfl | rfl | rfl <;>
              simp only [Fin.reduceAdd, Fin.isValue] <;> push_cast <;> ring
          rcases fin3_cases jf with rfl | rfl | rfl
          · exact ⟨(1 - s) / 3, (1 - s) / 3 + s / 2, (1 - s) / 3 + s / 2,
              by linarith, by linarith, by linarith, by linarith, by simpa only [Fin.reduceAdd] using hcomb⟩
          · exact ⟨(1 - s) / 3 + s / 2, (1 - s) / 3, (1 - s) / 3 + s / 2,
              by linarith, by linarith, by linarith, by linarith, by simp only [Fin.reduceAdd] at hcomb; linear_combination hcomb⟩
          · exact ⟨(1 - s) / 3 + s / 2, (1 - s) / 3 + s / 2, (1 - s) / 3,
              by linarith, by linarith, by linarith, by linarith, by simp only [Fin.reduceAdd] at hcomb; linear_combination hcomb⟩
        simp only [List.length_map, List.getElem_map]
        exact Set.disjoint_left.mp
          (T.openTriangle_disjoint_closedSeg f (hcyc.2.2 ⟨i.val, by simpa using i.isLt⟩)) hopen
    have hconst := windingSum_const_on_path (cyc.map T.pos) (by simp; omega)
      (by fun_prop : ContinuousOn γ (Set.Icc 0 1)) havoid
    simpa [γ] using hconst
  rw [hseg_eq t j (Or.inl ⟨rfl, rfl⟩), ← hseg_eq t' j' (Or.inr ⟨ht'v, ht'u⟩)]

/-- **Exact boundary matching** for `T.interiorFaces cyc` when `IsLexMaxCCW (cyc.map T.pos)`:
1. Every directed edge of `cyc` has its left face inside `T.interiorFaces cyc` and its right face outside.
2. A spoke `(t, j)` of `t ∈ T.interiorFaces cyc` exits `T.interiorFaces cyc` iff `(triVerts t (j+1), triVerts t (j+2))`
   is a forward directed edge of `cyc`! -/
theorem PeriodicTriangulation.exact_boundary_interiorFaces (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (hccw : IsLexMaxCCW (cyc.map T.pos)) :
    (∀ i : Fin cyc.length,
      let p := (T.edge_two_faces (hcyc.2.2 i)).choose
      p.1 ∈ T.interiorFaces cyc ∧ (T.oppFace p).1 ∉ T.interiorFaces cyc) ∧
    (∀ t ∈ T.interiorFaces cyc, ∀ j : Fin 3,
      (T.oppFace (t, j)).1 ∉ T.interiorFaces cyc ↔
        ∃ i : Fin cyc.length, cyc[i.val] = T.triVerts t (j + 1) ∧
          cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by have := hcyc.1; omega)) =
            T.triVerts t (j + 2)) := by
  have hk : 3 ≤ cyc.length := hcyc.1
  have hmem_iff := T.mem_interiorFaces_iff hcyc
  have hdich : ∀ f : T.F, windingSum (cyc.map T.pos) (T.barycenter f) = 0 ∨
      windingSum (cyc.map T.pos) (T.barycenter f) = 2 * Real.pi :=
    fun f => windingSum_eq_zero_or_two_pi hccw (T.barycenter_not_mem_polyTrace hcyc f)
  constructor
  · intro i
    set p := (T.edge_two_faces (hcyc.2.2 i)).choose
    have hp1 : T.triVerts p.1 (p.2 + 1) = cyc[i.val] := (T.edge_two_faces (hcyc.2.2 i)).choose_spec.1.1
    have hp2 : T.triVerts p.1 (p.2 + 2) = cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) :=
      (T.edge_two_faces (hcyc.2.2 i)).choose_spec.1.2
    have hjmp := T.windingSum_barycenter_oppFace hcyc p.1 p.2 ⟨i, hp1.symm, hp2.symm⟩
    rcases hdich p.1 with h1 | h1 <;> rcases hdich (T.oppFace p).1 with h2 | h2 <;>
      try linarith [Real.pi_pos]
    dsimp only
    rw [hmem_iff, hmem_iff]
    exact ⟨h1, by linarith [Real.pi_pos]⟩
  · intro t ht j
    have hwt : windingSum (cyc.map T.pos) (T.barycenter t) = 2 * Real.pi := (hmem_iff t).mp ht
    constructor
    · intro hout
      by_contra hnone
      -- Check if it's a reverse edge of `cyc`: impossible since `t` is inside!
      by_cases hrev : ∃ i : Fin cyc.length, cyc[i.val] = T.triVerts t (j + 2) ∧
          cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = T.triVerts t (j + 1)
      · rcases hrev with ⟨i, h1, h2⟩
        set p' := T.oppFace (t, j)
        have hinv : (T.oppFace p').1 = t := congrArg Prod.fst (T.oppFace_invol (t, j))
        have hjmp := T.windingSum_barycenter_oppFace hcyc p'.1 p'.2
          ⟨i, by rw [T.oppFace_verts_1 t j]; exact h1, by rw [T.oppFace_verts_2 t j]; exact h2⟩
        rw [hinv, hwt] at hjmp
        rcases hdich p'.1 with h0 | h2pi <;> linarith [Real.pi_pos]
      · have hnot_sym : ∀ i : Fin cyc.length,
            s(cyc[i.val], cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) ≠
            s(T.triVerts t (j + 1), T.triVerts t (j + 2)) := by
          intro i heq
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hnone ⟨i, ha, hb⟩
          · exact hrev ⟨i, ha, hb⟩
        have heq := T.windingSum_barycenter_oppFace_eq hcyc t j hnot_sym
        exact hout ((hmem_iff _).mpr (by linarith))
    · intro hex
      have hjmp := T.windingSum_barycenter_oppFace hcyc t j hex
      rw [hmem_iff]
      linarith [Real.pi_pos]

/-! ### 4. Disk Dual-Connectivity and Disk Euler Formula (`|V_in| + |F_in| = |E_in| + 1`) -/

/-- Vertices of a finite set of triangles `F_in` in `T`. -/
def PeriodicTriangulation.vertsOfFaces (T : PeriodicTriangulation) (F_in : Finset T.F) :
    Finset T.V :=
  F_in.biUnion fun t => {T.triVerts t 0, T.triVerts t 1, T.triVerts t 2}

/-- Undirected primal edges of a finite set of triangles `F_in` in `T`. -/
def PeriodicTriangulation.edgesOfFaces (T : PeriodicTriangulation) (F_in : Finset T.F) :
    Finset (Sym2 T.V) :=
  F_in.biUnion fun t =>
    {s(T.triVerts t 0, T.triVerts t 1),
     s(T.triVerts t 1, T.triVerts t 2),
     s(T.triVerts t 2, T.triVerts t 0)}

/-- Induced dual graph on a finite set of triangles `F_in` in `T`. -/
def PeriodicTriangulation.dualGraphOn (T : PeriodicTriangulation) (F_in : Finset T.F) :
    SimpleGraph {t : T.F // t ∈ F_in} :=
  SimpleGraph.fromRel fun a b => ∃ j : Fin 3, (T.oppFace (a.1, j)).1 = b.1

lemma PeriodicTriangulation.mem_vertsOfFaces_iff (T : PeriodicTriangulation) (F_in : Finset T.F)
    (v : T.V) :
    v ∈ T.vertsOfFaces F_in ↔ ∃ t ∈ F_in, ∃ j : Fin 3, T.triVerts t j = v := by
  simp only [PeriodicTriangulation.vertsOfFaces, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, h | h | h⟩
    · exact ⟨t, ht, 0, h.symm⟩
    · exact ⟨t, ht, 1, h.symm⟩
    · exact ⟨t, ht, 2, h.symm⟩
  · rintro ⟨t, ht, j, rfl⟩
    refine ⟨t, ht, ?_⟩
    fin_cases j <;> simp

lemma PeriodicTriangulation.mem_edgesOfFaces_iff (T : PeriodicTriangulation) (F_in : Finset T.F)
    (e : Sym2 T.V) :
    e ∈ T.edgesOfFaces F_in ↔
      ∃ t ∈ F_in, ∃ j : Fin 3, s(T.triVerts t (j + 1), T.triVerts t (j + 2)) = e := by
  simp only [PeriodicTriangulation.edgesOfFaces, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, h | h | h⟩
    · exact ⟨t, ht, 2, by simpa using h.symm⟩
    · exact ⟨t, ht, 0, by simpa using h.symm⟩
    · exact ⟨t, ht, 1, by simpa using h.symm⟩
  · rintro ⟨t, ht, j, rfl⟩
    refine ⟨t, ht, ?_⟩
    fin_cases j <;> simp

lemma PeriodicTriangulation.cyc_subset_vertsOfFaces (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (hccw : IsLexMaxCCW (cyc.map T.pos)) :
    ∀ v ∈ cyc, v ∈ T.vertsOfFaces (T.interiorFaces cyc) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hbd := (T.exact_boundary_interiorFaces hcyc hccw).1 ⟨i, hi⟩
  set p := (T.edge_two_faces (hcyc.2.2 ⟨i, hi⟩)).choose
  exact (T.mem_vertsOfFaces_iff _ _).mpr
    ⟨p.1, hbd.1, p.2 + 1, (T.edge_two_faces (hcyc.2.2 ⟨i, hi⟩)).choose_spec.1.1⟩

/-- Helper: splitting `windingSum (u :: w :: tail)` vs `windingSum (u :: tail)` by peeling triangle `[u, v, w]`! -/
private lemma windingSum_detour_add_tri {P : List ℂ} (hP : 3 ≤ P.length) {w z : ℂ}
    (hz_uw : z ∉ closedSeg (P[0]'(by omega)) w)
    (hz_wv : z ∉ closedSeg w (P[1]'(by omega))) :
    windingSum (P[0]'(by omega) :: w :: P.tail) z +
      windingSum [P[0]'(by omega), P[1]'(by omega), w] z = windingSum P z := by
  let k := P.length
  let Q := P[0]'(by omega) :: w :: P.tail
  have hQ_len : Q.length = k + 1 := by simp [Q, k]; omega
  let fP : Fin k → ℝ := fun i =>
    Complex.arg ((P[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z))
  let fQ : Fin (k + 1) → ℝ := fun i =>
    Complex.arg ((Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)) - z) / (Q[i.val]'(by omega) - z))
  have hP_split : windingSum P z = fP ⟨0, by omega⟩ +
      ∑ j : Fin (k - 1), fP ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    change ∑ i : Fin k, fP i = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
    congr 1; symm
    refine Finset.sum_nbij (fun j : Fin (k - 1) => (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_erase] at hi
      have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
      exact ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩
    · intro j _; rfl
  have hQ_split : windingSum Q z = fQ ⟨0, by omega⟩ + fQ ⟨1, by omega⟩ +
      ∑ j : Fin (k - 1), fQ ⟨j.val + 2, by have := j.isLt; omega⟩ := by
    have hsumQ : windingSum Q z = ∑ i : Fin (k + 1), fQ i := by
      unfold windingSum
      refine Finset.sum_nbij (fun i : Fin Q.length => (⟨i.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _; exact ⟨⟨i.val, by have := i.isLt; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _; rfl
    rw [hsumQ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (k + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ (⟨1, by omega⟩ : Fin (k + 1))⟩),
      ← add_assoc]
    congr 1; symm
    refine Finset.sum_nbij (fun j : Fin (k - 1) => (⟨j.val + 2, by have := j.isLt; omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hi
      have hi1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      exact ⟨⟨i.val - 2, by have := i.isLt; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩
    · intro j _; rfl
  have hQ_tail : ∀ j : Fin (k - 1), fQ ⟨j.val + 2, by have := j.isLt; omega⟩ =
      fP ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    intro j
    have hj := j.isLt
    simp only [fQ, fP]
    have hg1 : Q[j.val + 2]'(by omega) = P[j.val + 1]'(by omega) := by
      simp only [Q, List.getElem_cons_succ, List.getElem_tail]
    have hg2 : Q[(j.val + 2 + 1) % Q.length]'(Nat.mod_lt _ (by omega)) =
        P[(j.val + 1 + 1) % k]'(Nat.mod_lt _ (by omega)) := by
      by_cases hlast : j.val + 2 = k
      · have hmQ : (j.val + 2 + 1) % Q.length = 0 := by rw [hQ_len, hlast, Nat.mod_self]
        have hmP : (j.val + 1 + 1) % k = 0 := by rw [show j.val + 1 + 1 = k by omega, Nat.mod_self]
        simp only [hmQ, hmP, Q, List.getElem_cons_zero]
      · have hmQ : (j.val + 2 + 1) % Q.length = j.val + 3 := Nat.mod_eq_of_lt (by omega)
        have hmP : (j.val + 1 + 1) % k = j.val + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hmQ, hmP, Q, List.getElem_cons_succ, List.getElem_tail]
    rw [hg1, hg2]
  have hfQ0 : fQ ⟨0, by omega⟩ = Complex.arg ((w - z) / (P[0]'(by omega) - z)) := by
    simp only [fQ, show (0 + 1) % Q.length = 1 by rw [Nat.mod_eq_of_lt (by omega)], Q,
      List.getElem_cons_zero, List.getElem_cons_succ]
  have hfQ1 : fQ ⟨1, by omega⟩ = Complex.arg ((P[1]'(by omega) - z) / (w - z)) := by
    simp only [fQ, show (1 + 1) % Q.length = 2 by rw [Nat.mod_eq_of_lt (by omega)], Q,
      List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_tail]
  have hfP0 : fP ⟨0, by omega⟩ = Complex.arg ((P[1]'(by omega) - z) / (P[0]'(by omega) - z)) := by
    simp only [fP, show (0 + 1) % k = 1 by rw [Nat.mod_eq_of_lt (by omega)]]
  have htri : windingSum [P[0]'(by omega), P[1]'(by omega), w] z =
      Complex.arg ((P[1]'(by omega) - z) / (P[0]'(by omega) - z)) +
      Complex.arg ((w - z) / (P[1]'(by omega) - z)) +
      Complex.arg ((P[0]'(by omega) - z) / (w - z)) := by
    unfold windingSum
    change ∑ i : Fin 3, _ = _
    rw [Fin.sum_univ_three]
    simp [List.getElem_cons_zero, List.getElem_cons_succ]
  have harg_inv : ∀ {a b : ℂ}, z ∉ closedSeg a b →
      Complex.arg ((b - z) / (a - z)) + Complex.arg ((a - z) / (b - z)) = 0 := by
    intro a b hab
    have hslit := div_sub_mem_slitPlane_of_not_mem_closedSeg hab
    have him : Complex.arg ((b - z) / (a - z)) ≠ Real.pi := by
      intro hpi
      rw [Complex.arg_eq_pi_iff] at hpi
      rcases Complex.mem_slitPlane_iff.mp hslit with hre | him'
      · linarith [hpi.1]
      · exact him' hpi.2
    have hinv : (a - z) / (b - z) = ((b - z) / (a - z))⁻¹ := by rw [inv_div]
    rw [hinv, Complex.arg_inv, if_neg him]; ring
  have hc1 := harg_inv hz_uw
  have hc2 := harg_inv hz_wv
  rw [hQ_split, hP_split, hfQ0, hfQ1, hfP0, htri]
  simp_rw [hQ_tail]
  linarith

set_option maxHeartbeats 800000 in
/-- **Disk properties of `T.interiorFaces cyc`** (strong induction on `(T.interiorFaces cyc).card`):
for every lex-max-CCW simple primal cycle `cyc` in `T`, its interior triangle set `F_in` satisfies:
1. Disk Euler formula: `|V_in| + |F_in| = |E_in| + 1`.
2. Dual connectivity: `(T.dualGraphOn F_in).Connected`. -/
theorem PeriodicTriangulation.interiorFaces_disk_properties (T : PeriodicTriangulation) :
    ∀ (n : ℕ) (cyc : List T.V),
      (T.interiorFaces cyc).card = n →
      T.IsSimplePrimalCycle cyc →
      IsLexMaxCCW (cyc.map T.pos) →
      (T.vertsOfFaces (T.interiorFaces cyc)).card + (T.interiorFaces cyc).card =
        (T.edgesOfFaces (T.interiorFaces cyc)).card + 1 ∧
      (T.dualGraphOn (T.interiorFaces cyc)).Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cyc hcard hcyc hccw
    have hk : 3 ≤ cyc.length := hcyc.1
    set F_in := T.interiorFaces cyc
    set V_in := T.vertsOfFaces F_in
    set E_in := T.edgesOfFaces F_in
    have hbd := T.exact_boundary_interiorFaces hcyc hccw
    have hlex : ∀ j : Fin (cyc.map T.pos).length, j.val ≠ 0 →
        lexLt (cyc.map T.pos)[j.val] ((cyc.map T.pos)[0]'(by simp; omega)) := hccw.2.choose_spec.1
    -- Peel the left triangle `t₁` on edge `0` (`cyc[0] → cyc[1]`)!
    have hadj0 := hcyc.2.2 ⟨0, by omega⟩
    set p₁ := (T.edge_two_faces hadj0).choose
    set t₁ := p₁.1
    set j₁ := p₁.2
    have ht₁_in : t₁ ∈ F_in := (hbd.1 ⟨0, by omega⟩).1
    haveI : Nonempty {t : T.F // t ∈ F_in} := ⟨⟨t₁, ht₁_in⟩⟩
    have ht₁_opp_out : (T.oppFace (t₁, j₁)).1 ∉ F_in := (hbd.1 ⟨0, by omega⟩).2
    have ht₁_v1 : T.triVerts t₁ (j₁ + 1) = cyc[0]'(by omega) := (T.edge_two_faces hadj0).choose_spec.1.1
    have ht₁_v2 : T.triVerts t₁ (j₁ + 2) = cyc[1]'(by omega) := by
      have h : T.triVerts t₁ (j₁ + 2) = cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) :=
        (T.edge_two_faces hadj0).choose_spec.1.2
      simpa only [show (0 + 1) % cyc.length = 1 by rw [Nat.mod_eq_of_lt (by omega)]] using h
    set w := T.triVerts t₁ j₁
    have hw_ne0 : w ≠ cyc[0]'(by omega) := by
      rw [← ht₁_v1]; exact fun h => (fin3_add1_ne_self j₁).symm (T.triVerts_injective t₁ h)
    have hw_ne1 : w ≠ cyc[1]'(by omega) := by
      rw [← ht₁_v2]; exact fun h => (fin3_add2_ne_self j₁).symm (T.triVerts_injective t₁ h)
    -- Claim 0: `lexLt (T.pos w) (T.pos cyc[0])`!
    have hw_lex : lexLt (T.pos w) (T.pos (cyc[0]'(by omega))) := by
      rcases lexLt_trichotomy (T.pos w) (T.pos (cyc[0]'(by omega))) with hlt | heq | hgt
      · exact hlt
      · exact absurd (T.pos_injective heq) hw_ne0
      · -- Contradict `lexLt (T.pos cyc[0]) (T.pos w)`!
        rcases hgt with hre | ⟨hre, him⟩
        · -- Pick `ε > 0` small so `(1-2ε) pos w + ε pos cyc[0] + ε pos cyc[1]` has `re > (pos cyc[0]).re`.
          let diff := (T.pos w).re - (T.pos (cyc[0]'(by omega))).re
          have hdiff : 0 < diff := by linarith
          let M := max (|(T.pos (cyc[0]'(by omega))).re - (T.pos w).re|)
                       (|(T.pos (cyc[1]'(by omega))).re - (T.pos w).re|) + 1
          have hM : 0 < M := by positivity
          let ε := min (1 / 4 : ℝ) (diff / (4 * M))
          have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hdiff (by linarith))
          have hε_le : ε ≤ 1 / 4 := min_le_left _ _
          have hε_M : ε ≤ diff / (4 * M) := min_le_right _ _
          let z := ((1 - 2 * ε : ℝ) : ℂ) * T.pos w + (ε : ℂ) * T.pos (cyc[0]'(by omega)) +
              (ε : ℂ) * T.pos (cyc[1]'(by omega))
          have hz_open : z ∈ openTriangle (T.triPos t₁) := by
            have hcomb : z = ((1 - 2 * ε : ℝ) : ℂ) * T.triPos t₁ j₁ +
                (ε : ℂ) * T.triPos t₁ (j₁ + 1) + (ε : ℂ) * T.triPos t₁ (j₁ + 2) := by
              simp only [z, PeriodicTriangulation.triPos, ht₁_v1, ht₁_v2]; rfl
            rcases fin3_cases j₁ with hj₁ | hj₁ | hj₁ <;> rw [hj₁] at hcomb
            · exact ⟨1 - 2 * ε, ε, ε, by linarith, hε0, hε0, by linarith, by simpa only [Fin.reduceAdd] using hcomb⟩
            · exact ⟨ε, 1 - 2 * ε, ε, hε0, by linarith, hε0, by linarith, by simp only [Fin.reduceAdd] at hcomb; linear_combination hcomb⟩
            · exact ⟨ε, ε, 1 - 2 * ε, hε0, hε0, by linarith, by linarith, by simp only [Fin.reduceAdd] at hcomb; linear_combination hcomb⟩
          have hz_re : (T.pos (cyc[0]'(by omega))).re < z.re := by
            have hzeq : z.re - (T.pos (cyc[0]'(by omega))).re =
                diff + ε * ((T.pos (cyc[0]'(by omega))).re - (T.pos w).re) +
                ε * ((T.pos (cyc[1]'(by omega))).re - (T.pos w).re) := by
              simp only [z, diff, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]; ring
            have hb1 : -M ≤ (T.pos (cyc[0]'(by omega))).re - (T.pos w).re := by
              have := neg_abs_le ((T.pos (cyc[0]'(by omega))).re - (T.pos w).re)
              have := le_max_left (|(T.pos (cyc[0]'(by omega))).re - (T.pos w).re|)
                (|(T.pos (cyc[1]'(by omega))).re - (T.pos w).re|)
              linarith
            have hb2 : -M ≤ (T.pos (cyc[1]'(by omega))).re - (T.pos w).re := by
              have := neg_abs_le ((T.pos (cyc[1]'(by omega))).re - (T.pos w).re)
              have := le_max_right (|(T.pos (cyc[0]'(by omega))).re - (T.pos w).re|)
                (|(T.pos (cyc[1]'(by omega))).re - (T.pos w).re|)
              linarith
            have hεM : ε * M ≤ diff / 4 := (le_div_iff₀ (by linarith)).mp hε_M |> fun h => by linarith
            nlinarith
          have hw0 : windingSum (cyc.map T.pos) z = 0 :=
            (windingSum_eq_zero_of_lexLt_lexMax (P := cyc.map T.pos) (by simp; omega) hlex
              (Or.inl (by simpa using hz_re))).2
          have hw2 := T.windingSum_eq_barycenter_of_mem_openTriangle hcyc t₁ hz_open
          have hwt1 := (T.mem_interiorFaces_iff hcyc t₁).mp ht₁_in
          linarith [Real.pi_pos]
        · -- `(pos w).re = (pos cyc[0]).re` and `(pos cyc[0]).im < (pos w).im`:
          -- contradicts `tri_pos_area t₁ > 0` since `(pos cyc[1]).re ≤ (pos cyc[0]).re`!
          have hc1_re : (T.pos (cyc[1]'(by omega))).re ≤ (T.pos (cyc[0]'(by omega))).re := by
            have := hlex ⟨1, by simp; omega⟩ (by norm_num)
            simp only [List.getElem_map, lexLt] at this
            rcases this with h | ⟨h, _⟩ <;> linarith
          have harea : (0 : ℝ) < triSignedArea (T.triPos t₁) := T.tri_pos_area t₁
          rw [triSignedArea_cyclic' (T.triPos t₁) j₁] at harea
          simp only [PeriodicTriangulation.triPos, ht₁_v1, ht₁_v2, cross2,
            Complex.sub_re, Complex.sub_im] at harea
          have hw_re_eq : (T.pos (T.triVerts t₁ j₁)).re = (T.pos (cyc[0]'(by omega))).re := hre.symm
          have hw_im_gt : (T.pos (cyc[0]'(by omega))).im < (T.pos (T.triVerts t₁ j₁)).im := him
          rw [hw_re_eq] at harea
          nlinarith
    -- Helper: `windingSum [c0, c1, w] (barycenter t)` is `0` for `t ≠ t₁` and `2π` for `t = t₁`!
    have htri_pos : (0 : ℝ) < triSignedArea ![T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)), T.pos w] := by
      have harea : (0 : ℝ) < triSignedArea (T.triPos t₁) := T.tri_pos_area t₁
      rw [triSignedArea_cyclic' (T.triPos t₁) j₁] at harea
      rw [triSignedArea_eq_half_cross2]
      simp only [PeriodicTriangulation.triPos, ht₁_v1, ht₁_v2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cross2,
        Complex.sub_re, Complex.sub_im] at harea ⊢
      linarith
    have htri_bary : ∀ t : T.F,
        windingSum [T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)), T.pos w] (T.barycenter t) =
          if t = t₁ then 2 * Real.pi else 0 := by
      intro t
      have hvec_eq : ∀ z, z ∈ closedTriangle ![T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)), T.pos w] ↔
          z ∈ closedTriangle (T.triPos t₁) := by
        intro z
        constructor
        · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
          have hcomb : (a : ℂ) * T.pos (cyc[0]'(by omega)) + (b : ℂ) * T.pos (cyc[1]'(by omega)) + (c : ℂ) * T.pos w =
              (c : ℂ) * T.triPos t₁ j₁ + (a : ℂ) * T.triPos t₁ (j₁ + 1) + (b : ℂ) * T.triPos t₁ (j₁ + 2) := by
            simp only [PeriodicTriangulation.triPos, ht₁_v1, ht₁_v2]; ring
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rcases fin3_cases j₁ with hj₁ | hj₁ | hj₁ <;> rw [hj₁] at hcomb
          · exact ⟨c, a, b, hc, ha, hb, by linarith, by simpa only [Fin.reduceAdd] using hcomb⟩
          · exact ⟨b, c, a, hb, hc, ha, by linarith, by simp only [Fin.reduceAdd] at hcomb; linear_combination hcomb⟩
          · exact ⟨a, b, c, ha, hb, hc, by linarith, by simp only [Fin.reduceAdd] at hcomb; linear_combination hcomb⟩
        · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
          simp only [closedTriangle, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rcases fin3_cases j₁ with hj₁ | hj₁ | hj₁
          · refine ⟨b, c, a, hb, hc, ha, by linarith, ?_⟩
            have hv1' : T.pos (cyc[0]'(by omega)) = T.triPos t₁ 1 := by rw [← ht₁_v1, hj₁]; rfl
            have hv2' : T.pos (cyc[1]'(by omega)) = T.triPos t₁ 2 := by rw [← ht₁_v2, hj₁]; rfl
            have hw' : T.pos w = T.triPos t₁ 0 := by change T.pos (T.triVerts t₁ j₁) = _; rw [hj₁]; rfl
            rw [hv1', hv2', hw']; ring
          · refine ⟨c, a, b, hc, ha, hb, by linarith, ?_⟩
            have hv1' : T.pos (cyc[0]'(by omega)) = T.triPos t₁ 2 := by rw [← ht₁_v1, hj₁]; rfl
            have hv2' : T.pos (cyc[1]'(by omega)) = T.triPos t₁ 0 := by rw [← ht₁_v2, hj₁]; rfl
            have hw' : T.pos w = T.triPos t₁ 1 := by change T.pos (T.triVerts t₁ j₁) = _; rw [hj₁]; rfl
            rw [hv1', hv2', hw']; ring
          · refine ⟨a, b, c, ha, hb, hc, by linarith, ?_⟩
            have hv1' : T.pos (cyc[0]'(by omega)) = T.triPos t₁ 0 := by rw [← ht₁_v1, hj₁]; rfl
            have hv2' : T.pos (cyc[1]'(by omega)) = T.triPos t₁ 1 := by rw [← ht₁_v2, hj₁]; rfl
            have hw' : T.pos w = T.triPos t₁ 2 := by change T.pos (T.triVerts t₁ j₁) = _; rw [hj₁]; rfl
            rw [hv1', hv2', hw']
      split_ifs with hteq
      · subst hteq
        have hopen : T.barycenter t₁ ∈ openTriangle ![T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)), T.pos w] := by
          refine ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          simp only [PeriodicTriangulation.barycenter, triBarycenter, PeriodicTriangulation.triPos,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          rcases fin3_cases j₁ with hj₁ | hj₁ | hj₁
          · have hv1' : T.pos (cyc[0]'(by omega)) = T.pos (T.triVerts t₁ 1) := by rw [← ht₁_v1, hj₁]; rfl
            have hv2' : T.pos (cyc[1]'(by omega)) = T.pos (T.triVerts t₁ 2) := by rw [← ht₁_v2, hj₁]; rfl
            have hw' : T.pos w = T.pos (T.triVerts t₁ 0) := by change T.pos (T.triVerts t₁ j₁) = _; rw [hj₁]
            rw [hv1', hv2', hw']; push_cast; ring
          · have hv1' : T.pos (cyc[0]'(by omega)) = T.pos (T.triVerts t₁ 2) := by rw [← ht₁_v1, hj₁]; rfl
            have hv2' : T.pos (cyc[1]'(by omega)) = T.pos (T.triVerts t₁ 0) := by rw [← ht₁_v2, hj₁]; rfl
            have hw' : T.pos w = T.pos (T.triVerts t₁ 1) := by change T.pos (T.triVerts t₁ j₁) = _; rw [hj₁]
            rw [hv1', hv2', hw']; push_cast; ring
          · have hv1' : T.pos (cyc[0]'(by omega)) = T.pos (T.triVerts t₁ 0) := by rw [← ht₁_v1, hj₁]; rfl
            have hv2' : T.pos (cyc[1]'(by omega)) = T.pos (T.triVerts t₁ 1) := by rw [← ht₁_v2, hj₁]; rfl
            have hw' : T.pos w = T.pos (T.triVerts t₁ 2) := by change T.pos (T.triVerts t₁ j₁) = _; rw [hj₁]
            rw [hv1', hv2', hw']; push_cast; ring
        exact windingSum_tri_open htri_pos hopen
      · have hnot : T.barycenter t ∉ closedTriangle ![T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)), T.pos w] := by
          rw [hvec_eq]
          intro hmem
          have hb_open : T.barycenter t ∈ openTriangle (T.triPos t) :=
            ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
              by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
          exact hteq (T.eq_of_mem_openTriangle_mem_closedTriangle hb_open hmem)
        exact windingSum_tri_outside htri_pos hnot
    -- Now split into 3 cases on whether `w ∈ cyc`!
    by_cases hw_mem : w ∈ cyc
    · obtain ⟨m, hm_lt, hwm⟩ := List.getElem_of_mem hw_mem
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl
        · exact hw_ne0 hwm.symm
        · exact hw_ne1 hwm.symm
      by_cases hm_last : m = cyc.length - 1
      · -- === CASE 1: `w = cyc[k - 1]` (ear triangle!) ===
        by_cases hk3 : cyc.length = 3
        · -- Subcase 1a: `k = 3`, so `F_in = {t₁}`!
          have hP_eq : cyc.map T.pos = [T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)), T.pos w] := by
            have hcyc_eq : cyc = [cyc[0]'(by omega), cyc[1]'(by omega), w] := by
              refine List.ext_getElem (by simp [hk3]) fun i hi1 hi2 => ?_
              have hi3 : i < 3 := by omega
              interval_cases i
              · rfl
              · rfl
              · simp [← hwm, hm_last, hk3]
            conv_lhs => rw [hcyc_eq]
            simp
          have hFin_eq : F_in = {t₁} := by
            ext t
            rw [Finset.mem_singleton, T.mem_interiorFaces_iff hcyc, hP_eq, htri_bary t]
            split_ifs with h
            · simp [h]
            · simp [h, ne_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
          have hV_card : V_in.card = 3 := by
            have hne01 : T.triVerts t₁ 0 ≠ T.triVerts t₁ 1 := fun h => absurd (T.triVerts_injective t₁ h) (by decide)
            have hne02 : T.triVerts t₁ 0 ≠ T.triVerts t₁ 2 := fun h => absurd (T.triVerts_injective t₁ h) (by decide)
            have hne12 : T.triVerts t₁ 1 ≠ T.triVerts t₁ 2 := fun h => absurd (T.triVerts_injective t₁ h) (by decide)
            simp only [V_in, hFin_eq, PeriodicTriangulation.vertsOfFaces, Finset.singleton_biUnion]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · exact Finset.notMem_singleton.mpr hne12
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩
          have hE_card : E_in.card = 3 := by
            simp only [E_in, hFin_eq, PeriodicTriangulation.edgesOfFaces, Finset.singleton_biUnion]
            have hne01 : T.triVerts t₁ 0 ≠ T.triVerts t₁ 1 := fun h => absurd (T.triVerts_injective t₁ h) (by decide)
            have hne02 : T.triVerts t₁ 0 ≠ T.triVerts t₁ 2 := fun h => absurd (T.triVerts_injective t₁ h) (by decide)
            have hne12 : T.triVerts t₁ 1 ≠ T.triVerts t₁ 2 := fun h => absurd (T.triVerts_injective t₁ h) (by decide)
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton, Sym2.eq_iff, not_or]
              exact ⟨fun h => hne12 h.1, fun h => hne01 h.1.symm⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
              exact ⟨⟨fun h => hne01 h.1, fun h => hne02 h.1⟩, ⟨fun h => hne02 h.1, fun h => hne12 h.2⟩⟩
          refine ⟨by rw [hV_card, hE_card, hFin_eq, Finset.card_singleton], ?_⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          have ha : a = ⟨t₁, ht₁_in⟩ := Subtype.ext (Finset.mem_singleton.mp (hFin_eq ▸ a.2))
          have hb : b = ⟨t₁, ht₁_in⟩ := Subtype.ext (Finset.mem_singleton.mp (hFin_eq ▸ b.2))
          rw [ha, hb]
        · -- Subcase 1b: `k ≥ 4`, peel ear `t₁`, apply IH to `cyc.tail` rotated to lex-max!
          have hk4 : 4 ≤ cyc.length := by omega
          have hw_last : cyc[cyc.length - 1]'(by omega) = w := by
            have hget : cyc[cyc.length - 1]'(by omega) = cyc[m]'hm_lt := by congr 1; omega
            rw [hget, hwm]
          set t_opp := (T.oppFace (t₁, j₁ + 1)).1
          have ht_opp_ne : t_opp ≠ t₁ := T.oppFace_ne_face t₁ (j₁ + 1)
          have ht_opp_in : t_opp ∈ F_in := by
            by_contra hout
            obtain ⟨i, hi1, hi2⟩ := (hbd.2 t₁ ht₁_in (j₁ + 1)).mp hout
            have hv1 : T.triVerts t₁ (j₁ + 1 + 1) = cyc[1]'(by omega) := by
              rw [fin3_add1_add1]; exact ht₁_v2
            have hv2 : T.triVerts t₁ (j₁ + 1 + 2) = cyc[cyc.length - 1]'(by omega) := by
              rw [fin3_add1_add2]; exact hw_last.symm
            rw [hv1] at hi1; rw [hv2] at hi2
            have hi_eq : i.val = 1 := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hi1
            have hi2_eq : (i.val + 1) % cyc.length = cyc.length - 1 :=
              (List.Nodup.getElem_inj_iff hcyc.2.1).mp hi2
            rw [hi_eq, Nat.mod_eq_of_lt (by omega)] at hi2_eq
            omega
          -- `cyc.tail` is a simple primal cycle!
          have htail_cyc : T.IsSimplePrimalCycle cyc.tail := by
            refine ⟨by simp; omega, hcyc.2.1.tail, fun i => ?_⟩
            have hi : i.val < cyc.length - 1 := by simpa using i.isLt
            simp only [List.length_tail]
            by_cases hlast : i.val + 1 = cyc.length - 1
            · have hmod : (i.val + 1) % (cyc.length - 1) = 0 := by rw [hlast, Nat.mod_self]
              simp only [hmod, List.getElem_tail]
              have h1 : cyc[i.val + 1]'(by omega) = w := by
                have hg : cyc[i.val + 1]'(by omega) = cyc[cyc.length - 1]'(by omega) := by congr 1
                rw [hg, hw_last]
              have h2 : cyc[0 + 1]'(by omega) = cyc[1]'(by omega) := rfl
              rw [h1, h2, ← ht₁_v2]
              exact T.tri_adj t₁ j₁ (j₁ + 2) (fin3_add2_ne_self j₁).symm
            · have hmod : (i.val + 1) % (cyc.length - 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod, List.getElem_tail]
              have he := hcyc.2.2 ⟨i.val + 1, by omega⟩
              have hmod2 : (i.val + 1 + 1) % cyc.length = i.val + 1 + 1 := Nat.mod_eq_of_lt (by omega)
              simpa only [hmod2] using he
          -- Rotate `cyc.tail` to lex-max at index 0!
          have hPtail := T.isSimplePolygon_of_isSimplePrimalCycle htail_cyc
          obtain ⟨i₀, hi₀⟩ := exists_lexMax_index (cyc.tail.map T.pos) (by simp; omega) hPtail.2.1
          let cyc' := cyc.tail.rotate i₀.val
          have hcyc' : T.IsSimplePrimalCycle cyc' := T.isSimplePrimalCycle_rotate htail_cyc i₀.val
          have hP' := T.isSimplePolygon_of_isSimplePrimalCycle hcyc'
          have hmap' : cyc'.map T.pos = (cyc.tail.map T.pos).rotate i₀.val := List.map_rotate T.pos cyc.tail i₀.val
          have hlex' : ∀ j : Fin (cyc'.map T.pos).length, j.val ≠ 0 →
              lexLt (cyc'.map T.pos)[j.val] ((cyc'.map T.pos)[0]'(by simp [cyc']; omega)) := by
            intro j hj0
            have hj_lt : j.val < (cyc.tail.map T.pos).length := by simpa [cyc'] using j.isLt
            simp only [hmap', List.getElem_rotate, zero_add, Nat.mod_eq_of_lt i₀.isLt]
            refine hi₀ ⟨(j.val + i₀.val) % (cyc.tail.map T.pos).length, Nat.mod_lt _ (by simp; omega)⟩ ?_
            intro heq
            have hv := congrArg Fin.val heq
            dsimp at hv
            have hi0lt := i₀.isLt
            by_cases hlt : j.val + i₀.val < (cyc.tail.map T.pos).length
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          -- Exact winding formula: `windingSum (cyc'.map T.pos) (barycenter t) = windingSum P - windingSum tri`!
          have hwind' : ∀ t : T.F,
              windingSum (cyc'.map T.pos) (T.barycenter t) =
                windingSum (cyc.map T.pos) (T.barycenter t) -
                  (if t = t₁ then 2 * Real.pi else 0) := by
            intro t
            have hb_open : T.barycenter t ∈ openTriangle (T.triPos t) :=
              ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
                by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
            have hdiag : T.barycenter t ∉ closedSeg (T.pos (cyc[cyc.length - 1]'(by omega)))
                (T.pos (cyc[1]'(by omega))) := by
              rw [hw_last, ← ht₁_v2]
              exact Set.disjoint_left.mp
                (T.openTriangle_disjoint_closedSeg t (T.tri_adj t₁ j₁ (j₁ + 2) (fin3_add2_ne_self j₁).symm)) hb_open
            have hsplit := windingSum_eq_tail_add_ear (P := cyc.map T.pos) (by simp; omega)
              (T.barycenter_not_mem_polyTrace hcyc t) (by simpa using hdiag)
            simp only [List.length_map, List.getElem_map] at hsplit
            have htri_eq : windingSum [T.pos (cyc[0]'(by omega)), T.pos (cyc[1]'(by omega)),
                T.pos (cyc[cyc.length - 1]'(by omega))] (T.barycenter t) =
                if t = t₁ then 2 * Real.pi else 0 := by
              rw [hw_last]; exact htri_bary t
            rw [hmap', windingSum_rotate, List.map_tail]
            linarith [hsplit, htri_eq]
          have hccw' : IsLexMaxCCW (cyc'.map T.pos) := by
            refine isLexMaxCCW_of_lexMax_of_winding_two_pi hP' hlex'
              (T.barycenter_not_mem_polyTrace hcyc' t_opp) ?_
            rw [hwind' t_opp, if_neg ht_opp_ne, (T.mem_interiorFaces_iff hcyc t_opp).mp ht_opp_in, sub_zero]
          set F_in' := T.interiorFaces cyc'
          have hFin'_eq : F_in' = F_in.erase t₁ := by
            ext t
            rw [Finset.mem_erase, T.mem_interiorFaces_iff hcyc', T.mem_interiorFaces_iff hcyc, hwind' t]
            split_ifs with h
            · subst h
              have := (T.mem_interiorFaces_iff hcyc t₁).mp ht₁_in
              simp [this, ne_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
            · simp [h]
          have hcard' : F_in'.card < n := by
            rw [hFin'_eq, Finset.card_erase_of_mem ht₁_in, hcard]
            have hpos : 0 < F_in.card := Finset.card_pos.mpr ⟨t₁, ht₁_in⟩
            omega
          obtain ⟨heuler', hconn'⟩ := ih F_in'.card hcard' cyc' rfl hcyc' hccw'
          -- Show `cyc[0] ∉ T.vertsOfFaces F_in'` using `exists_boundary_edge_at_shared_vertex`!
          have hc0_not : cyc[0]'(by omega) ∉ T.vertsOfFaces F_in' := by
            intro hmem
            obtain ⟨t₂, ht₂, j₂, hj₂⟩ := (T.mem_vertsOfFaces_iff F_in' _).mp hmem
            set p_R := T.oppFace (t₁, j₁)
            have htR_not' : p_R.1 ∉ F_in' := fun h => ht₁_opp_out (Finset.mem_of_mem_erase (hFin'_eq ▸ h))
            have htR_v : T.triVerts p_R.1 (p_R.2 + 2) = cyc[0]'(by omega) := by
              rw [T.oppFace_verts_2 t₁ j₁, ht₁_v1]
            obtain ⟨t_a, j_a, hta_in, hta_v, hta_opp_out⟩ :=
              T.exists_boundary_edge_at_shared_vertex F_in' ht₂ htR_not' hj₂ htR_v
            have hbd' := (T.exact_boundary_interiorFaces hcyc' hccw').2 t_a hta_in j_a
            obtain ⟨i, hi1, hi2⟩ := hbd'.mp hta_opp_out
            have hc0_in' : cyc[0]'(by omega) ∈ cyc' := by
              rcases hta_v with h1 | h2
              · rw [← h1, ← hi1]; exact List.getElem_mem _
              · rw [← h2, ← hi2]; exact List.getElem_mem _
            have hc0_tail : cyc[0]'(by omega) ∈ cyc.tail := by
              simpa [cyc', List.mem_rotate] using hc0_in'
            have hcons : cyc = cyc[0]'(by omega) :: cyc.tail := by
              rw [← List.head_eq_getElem_zero (List.ne_nil_of_length_pos (by omega))]
              exact (List.cons_head_tail (List.ne_nil_of_length_pos (by omega))).symm
            have hnd := hcyc.2.1
            rw [hcons, List.nodup_cons] at hnd
            exact hnd.1 hc0_tail
          -- Update `V_in`, `F_in`, `E_in`!
          have hc1_in' : cyc[1]'(by omega) ∈ T.vertsOfFaces F_in' :=
            T.cyc_subset_vertsOfFaces hcyc' hccw' _ (by
              simp only [cyc', List.mem_rotate]
              have : cyc.tail[0]'(by simp; omega) = cyc[1]'(by omega) := List.getElem_tail _
              rw [← this]; exact List.getElem_mem _)
          have hw_in' : w ∈ T.vertsOfFaces F_in' :=
            T.cyc_subset_vertsOfFaces hcyc' hccw' _ (by
              simp only [cyc', List.mem_rotate]
              have htail_len : cyc.tail.length = cyc.length - 1 := List.length_tail
              have hlt_tail : cyc.tail.length - 1 + 1 < cyc.length := by omega
              have hget : cyc.tail[cyc.tail.length - 1]'(by omega) = w := by
                rw [List.getElem_tail]
                have hg : cyc[cyc.tail.length - 1 + 1]'hlt_tail = cyc[cyc.length - 1]'(by omega) := by
                  congr 1; omega
                rw [hg, hw_last]
              rw [← hget]; exact List.getElem_mem _)
          have hFin_ins : F_in = insert t₁ F_in' := by rw [hFin'_eq, Finset.insert_erase ht₁_in]
          have ht₁_not' : t₁ ∉ F_in' := by rw [hFin'_eq]; exact Finset.notMem_erase _ _
          have hVin_ins : V_in = insert (cyc[0]'(by omega)) (T.vertsOfFaces F_in') := by
            ext v
            rw [Finset.mem_insert, T.mem_vertsOfFaces_iff, T.mem_vertsOfFaces_iff, hFin_ins]
            constructor
            · rintro ⟨t, ht, j, rfl⟩
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · rcases fin3_tri_cases j₁ j with rfl | rfl | rfl
                · exact Or.inr ((T.mem_vertsOfFaces_iff F_in' _).mp hw_in')
                · exact Or.inl ht₁_v1
                · exact Or.inr ((T.mem_vertsOfFaces_iff F_in' _).mp (ht₁_v2 ▸ hc1_in'))
              · exact Or.inr ⟨t, ht', j, rfl⟩
            · rintro (rfl | ⟨t, ht', j, rfl⟩)
              · exact ⟨t₁, Finset.mem_insert_self _ _, j₁ + 1, ht₁_v1⟩
              · exact ⟨t, Finset.mem_insert_of_mem ht', j, rfl⟩
          have he_w1_in' : s(cyc[1]'(by omega), w) ∈ T.edgesOfFaces F_in' := by
            refine (T.mem_edgesOfFaces_iff F_in' _).mpr ⟨t_opp, ?_, (T.oppFace (t₁, j₁ + 1)).2, ?_⟩
            · rw [hFin'_eq]; exact Finset.mem_erase.mpr ⟨ht_opp_ne, ht_opp_in⟩
            · rw [T.oppFace_verts_1 t₁ (j₁ + 1), T.oppFace_verts_2 t₁ (j₁ + 1),
                fin3_add1_add2, fin3_add1_add1, ht₁_v2, Sym2.eq_swap]
          have hEin_ins : E_in = insert s(cyc[0]'(by omega), cyc[1]'(by omega))
              (insert s(cyc[0]'(by omega), w) (T.edgesOfFaces F_in')) := by
            ext e
            rw [Finset.mem_insert, Finset.mem_insert, T.mem_edgesOfFaces_iff, T.mem_edgesOfFaces_iff, hFin_ins]
            constructor
            · rintro ⟨t, ht, j, rfl⟩
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · rcases fin3_tri_cases j₁ j with rfl | rfl | rfl
                · left; rw [ht₁_v1, ht₁_v2]
                · right; right
                  rw [fin3_add1_add1, fin3_add1_add2, ht₁_v2]
                  exact (T.mem_edgesOfFaces_iff F_in' _).mp he_w1_in'
                · right; left
                  rw [fin3_add2_add1, fin3_add2_add2, ht₁_v1, Sym2.eq_swap]
              · exact Or.inr (Or.inr ⟨t, ht', j, rfl⟩)
            · rintro (rfl | rfl | ⟨t, ht', j, rfl⟩)
              · exact ⟨t₁, Finset.mem_insert_self _ _, j₁, by rw [ht₁_v1, ht₁_v2]⟩
              · exact ⟨t₁, Finset.mem_insert_self _ _, j₁ + 2, by
                  rw [fin3_add2_add1, fin3_add2_add2, ht₁_v1, Sym2.eq_swap]⟩
              · exact ⟨t, Finset.mem_insert_of_mem ht', j, rfl⟩
          have he1_not' : s(cyc[0]'(by omega), w) ∉ T.edgesOfFaces F_in' := by
            intro hmem
            obtain ⟨t, ht, j, hj⟩ := (T.mem_edgesOfFaces_iff F_in' _).mp hmem
            rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hc0_not ((T.mem_vertsOfFaces_iff F_in' _).mpr ⟨t, ht, j + 1, h1⟩)
            · exact hc0_not ((T.mem_vertsOfFaces_iff F_in' _).mpr ⟨t, ht, j + 2, h2⟩)
          have he0_not' : s(cyc[0]'(by omega), cyc[1]'(by omega)) ∉
              insert s(cyc[0]'(by omega), w) (T.edgesOfFaces F_in') := by
            rw [Finset.mem_insert, not_or]
            refine ⟨?_, ?_⟩
            · intro hsym
              rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hw_ne1 h2.symm
              · exact hw_ne0 h1.symm
            · intro hmem
              obtain ⟨t, ht, j, hj⟩ := (T.mem_edgesOfFaces_iff F_in' _).mp hmem
              rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hc0_not ((T.mem_vertsOfFaces_iff F_in' _).mpr ⟨t, ht, j + 1, h1⟩)
              · exact hc0_not ((T.mem_vertsOfFaces_iff F_in' _).mpr ⟨t, ht, j + 2, h2⟩)
          have hV_c : V_in.card = (T.vertsOfFaces F_in').card + 1 := by
            rw [hVin_ins, Finset.card_insert_of_notMem hc0_not]
          have hF_c : F_in.card = F_in'.card + 1 := by
            rw [hFin_ins, Finset.card_insert_of_notMem ht₁_not']
          have hE_c : E_in.card = (T.edgesOfFaces F_in').card + 2 := by
            rw [hEin_ins, Finset.card_insert_of_notMem he0_not', Finset.card_insert_of_notMem he1_not']
          have heuler_eq : (T.vertsOfFaces F_in').card + F_in'.card = (T.edgesOfFaces F_in').card + 1 := heuler'
          refine ⟨by change V_in.card + F_in.card = E_in.card + 1; omega, ?_⟩
          -- Dual connectivity: every face in `F_in'` connects to `t_opp`, and `t_opp` is dual-adjacent to `t₁`!
          have ht_opp_in' : t_opp ∈ F_in' := hFin'_eq ▸ Finset.mem_erase.mpr ⟨ht_opp_ne, ht_opp_in⟩
          have hadj_topp : (T.dualGraphOn F_in).Adj ⟨t₁, ht₁_in⟩ ⟨t_opp, ht_opp_in⟩ :=
            ⟨fun h => ht_opp_ne (congrArg Subtype.val h).symm, Or.inl ⟨j₁ + 1, rfl⟩⟩
          have hlift : ∀ a b : {t : T.F // t ∈ F_in'},
              (T.dualGraphOn F_in').Reachable a b →
              (T.dualGraphOn F_in).Reachable ⟨a.1, hFin_ins ▸ Finset.mem_insert_of_mem a.2⟩
                ⟨b.1, hFin_ins ▸ Finset.mem_insert_of_mem b.2⟩ := by
            intro a b hr
            obtain ⟨p⟩ := hr
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons hstep _ ih_r =>
              refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih_r
              exact ⟨fun h => hstep.1 (Subtype.ext (by simpa using congrArg Subtype.val h)), hstep.2⟩
          have hto_t1 : ∀ x : {t : T.F // t ∈ F_in}, (T.dualGraphOn F_in).Reachable x ⟨t₁, ht₁_in⟩ := by
            intro x
            by_cases hx : x.1 = t₁
            · have hx_eq : x = ⟨t₁, ht₁_in⟩ := Subtype.ext hx
              rw [hx_eq]
            · have hx' : x.1 ∈ F_in' := hFin'_eq ▸ Finset.mem_erase.mpr ⟨hx, x.2⟩
              exact (hlift ⟨x.1, hx'⟩ ⟨t_opp, ht_opp_in'⟩ (hconn'.preconnected ⟨x.1, hx'⟩ ⟨t_opp, ht_opp_in'⟩)).trans
                hadj_topp.symm.reachable
          exact SimpleGraph.Connected.mk fun a b => (hto_t1 a).trans (hto_t1 b).symm
      · -- === CASE 3: `w = cyc[m]` with `2 ≤ m ≤ k - 2` (chord split!) ===
        have hmk : m + 2 ≤ cyc.length := by omega
        let cyc₁ := cyc.take (m + 1)
        let cyc₂ := cyc[0]'(by omega) :: cyc.drop m
        have hlen1 : cyc₁.length = m + 1 := by simp [cyc₁]; omega
        have hlen2 : cyc₂.length = cyc.length - m + 1 := by simp [cyc₂]
        have hcyc₁ : T.IsSimplePrimalCycle cyc₁ := by
          refine ⟨by omega, hcyc.2.1.take, fun i => ?_⟩
          have hi : i.val < m + 1 := by omega
          by_cases hlast : i.val = m
          · have hmod : (i.val + 1) % cyc₁.length = 0 := by rw [hlast, hlen1, Nat.mod_self]
            have hg1 : cyc₁[i.val]'(by omega) = w := by
              simp only [cyc₁, List.getElem_take]
              have : cyc[i.val]'(by omega) = cyc[m]'hm_lt := by congr 1
              rw [this, hwm]
            have hg2 : cyc₁[(i.val + 1) % cyc₁.length]'(Nat.mod_lt _ (by omega)) = cyc[0]'(by omega) := by
              simp only [hmod, cyc₁, List.getElem_take]
            rw [hg1, hg2, ← ht₁_v1]
            exact T.tri_adj t₁ j₁ (j₁ + 1) (fin3_add1_ne_self j₁).symm
          · have hmod : (i.val + 1) % cyc₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [cyc₁, hmod, List.getElem_take]
            have he := hcyc.2.2 ⟨i.val, by omega⟩
            have hmod2 : (i.val + 1) % cyc.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            simpa only [hmod2] using he
        have hcyc₂ : T.IsSimplePrimalCycle cyc₂ := by
          refine ⟨by omega, ?_, fun i => ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hcyc.2.1.drop⟩
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
            rw [List.getElem_drop] at hj_eq
            have := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hj_eq
            omega
          · have hi : i.val < cyc.length - m + 1 := by omega
            by_cases hi0 : i.val = 0
            · have hmod : (i.val + 1) % cyc₂.length = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)]
              have hg1 : cyc₂[i.val]'(by omega) = cyc[0]'(by omega) := by
                have : cyc₂[i.val]'(by omega) = cyc₂[0]'(by omega) := by congr 1
                rw [this]; rfl
              have hg2 : cyc₂[(i.val + 1) % cyc₂.length]'(Nat.mod_lt _ (by omega)) = w := by
                simp only [hmod, cyc₂, List.getElem_cons_succ, List.getElem_drop, add_zero, hwm]
              rw [hg1, hg2, ← ht₁_v1]
              exact T.tri_adj t₁ (j₁ + 1) j₁ (fin3_add1_ne_self j₁)
            · by_cases hlast : i.val = cyc.length - m
              · have hmod : (i.val + 1) % cyc₂.length = 0 := by rw [hlast, hlen2, Nat.mod_self]
                have hget1 : cyc₂[i.val]'(by omega) = cyc[cyc.length - 1]'(by omega) := by
                  have hsuc : i.val = (cyc.length - m - 1) + 1 := by omega
                  have hg : cyc₂[i.val]'(by omega) = cyc₂[(cyc.length - m - 1) + 1]'(by omega) := by congr 1
                  rw [hg]; simp only [cyc₂, List.getElem_cons_succ, List.getElem_drop]
                  congr 1; omega
                have hget2 : cyc₂[(i.val + 1) % cyc₂.length]'(Nat.mod_lt _ (by omega)) = cyc[0]'(by omega) := by
                  simp only [hmod, cyc₂, List.getElem_cons_zero]
                rw [hget1, hget2]
                have he := hcyc.2.2 ⟨cyc.length - 1, by omega⟩
                have hmod2 : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
                simpa only [hmod2] using he
              · have hmod : (i.val + 1) % cyc₂.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hget1 : cyc₂[i.val]'(by omega) = cyc[m + (i.val - 1)]'(by omega) := by
                  have hsuc : i.val = (i.val - 1) + 1 := by omega
                  have hg : cyc₂[i.val]'(by omega) = cyc₂[(i.val - 1) + 1]'(by omega) := by congr 1
                  rw [hg]; simp only [cyc₂, List.getElem_cons_succ, List.getElem_drop]
                have hget2 : cyc₂[(i.val + 1) % cyc₂.length]'(Nat.mod_lt _ (by omega)) =
                    cyc[m + i.val]'(by omega) := by
                  simp only [hmod, cyc₂, List.getElem_cons_succ, List.getElem_drop]
                rw [hget1, hget2]
                have he := hcyc.2.2 ⟨m + (i.val - 1), by omega⟩
                have hmod2 : (m + (i.val - 1) + 1) % cyc.length = m + i.val := by
                  rw [show m + (i.val - 1) + 1 = m + i.val by omega, Nat.mod_eq_of_lt (by omega)]
                simpa only [hmod2] using he
        have hP₁ := T.isSimplePolygon_of_isSimplePrimalCycle hcyc₁
        have hP₂ := T.isSimplePolygon_of_isSimplePrimalCycle hcyc₂
        have hlex₁ : ∀ j : Fin (cyc₁.map T.pos).length, j.val ≠ 0 →
            lexLt (cyc₁.map T.pos)[j.val] ((cyc₁.map T.pos)[0]'(by simp [cyc₁]; omega)) := by
          intro j hj0
          simp only [cyc₁, List.getElem_map, List.getElem_take]
          simpa only [List.getElem_map] using
            hlex ⟨j.val, by simp; have := j.isLt; simp [cyc₁] at this; omega⟩ hj0
        have hlex₂ : ∀ j : Fin (cyc₂.map T.pos).length, j.val ≠ 0 →
            lexLt (cyc₂.map T.pos)[j.val] ((cyc₂.map T.pos)[0]'(by simp [cyc₂])) := by
          intro j hj0
          have hjlt : j.val < cyc.length - m + 1 := by simpa [cyc₂] using j.isLt
          have hget : (cyc₂.map T.pos)[j.val] = T.pos (cyc[m + (j.val - 1)]'(by omega)) := by
            simp only [List.getElem_map]
            have hsuc : j.val = (j.val - 1) + 1 := by omega
            have hg : cyc₂[j.val]'(by omega) = cyc₂[(j.val - 1) + 1]'(by omega) := by congr 1
            rw [hg]; simp only [cyc₂, List.getElem_cons_succ, List.getElem_drop]
          rw [hget]
          simp only [cyc₂, List.getElem_map, List.getElem_cons_zero]
          simpa only [List.getElem_map] using hlex ⟨m + (j.val - 1), by simp; omega⟩ (by dsimp; omega)
        -- `cyc₁` is `IsLexMaxCCW` IMMEDIATELY from `htri_pos`!
        have hccw₁ : IsLexMaxCCW (cyc₁.map T.pos) := by
          refine ⟨hP₁, by simp [cyc₁]; omega, hlex₁, ?_⟩
          have hg0 : (cyc₁.map T.pos)[0]'(by simp [cyc₁]; omega) = T.pos (cyc[0]'(by omega)) := by
            simp [cyc₁]
          have hg1 : (cyc₁.map T.pos)[1]'(by simp [cyc₁]; omega) = T.pos (cyc[1]'(by omega)) := by
            simp [cyc₁]
          have hgL : (cyc₁.map T.pos)[(cyc₁.map T.pos).length - 1]'(by simp [cyc₁]; omega) = T.pos w := by
            simp only [List.length_map, List.getElem_map, hlen1, Nat.add_sub_cancel, cyc₁, List.getElem_take, hwm]
          rw [hg0, hg1, hgL]; exact htri_pos
        -- Across edge `(w, cyc[0])` (spoke `j₁ + 2` of `t₁`!) lies `t_opp ∈ F_in`!
        set t_opp := (T.oppFace (t₁, j₁ + 2)).1
        have ht_opp_in : t_opp ∈ F_in := by
          by_contra hout
          obtain ⟨i, hi1, hi2⟩ := (hbd.2 t₁ ht₁_in (j₁ + 2)).mp hout
          have hv1 : T.triVerts t₁ (j₁ + 2 + 1) = cyc[m]'(by omega) := by
            rw [fin3_add2_add1]; exact hwm.symm
          have hv2 : T.triVerts t₁ (j₁ + 2 + 2) = cyc[0]'(by omega) := by
            rw [fin3_add2_add2]; exact ht₁_v1
          rw [hv1] at hi1; rw [hv2] at hi2
          have hi_eq : i.val = m := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hi1
          have hi2_eq : (i.val + 1) % cyc.length = 0 := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hi2
          rw [hi_eq, Nat.mod_eq_of_lt (by omega)] at hi2_eq
          omega
        -- By `exact_boundary_interiorFaces` for `cyc₁`, `t₁ ∈ F₁` and `t_opp ∉ F₁`!
        have hbd₁ := T.exact_boundary_interiorFaces hcyc₁ hccw₁
        have ht1_in1 : t₁ ∈ T.interiorFaces cyc₁ := by
          have hb0 := (hbd₁.1 ⟨0, by omega⟩).1
          have hchoose : (T.edge_two_faces (hcyc₁.2.2 ⟨0, by omega⟩)).choose = (t₁, j₁) := by
            refine ((T.edge_two_faces (hcyc₁.2.2 ⟨0, by omega⟩)).choose_spec.2 (t₁, j₁) ⟨?_, ?_⟩).symm
            · simp [cyc₁, ht₁_v1]
            · simp only [show (0 + 1) % cyc₁.length = 1 by rw [Nat.mod_eq_of_lt (by omega)],
                cyc₁, List.getElem_take, ht₁_v2]
          rwa [hchoose] at hb0
        have htopp_out1 : t_opp ∉ T.interiorFaces cyc₁ := by
          refine (hbd₁.2 t₁ ht1_in1 (j₁ + 2)).mpr ⟨⟨m, by omega⟩, ?_, ?_⟩
          · simp only [cyc₁, List.getElem_take, hwm, fin3_add2_add1]; rfl
          · simp only [show (m + 1) % cyc₁.length = 0 by rw [hlen1, Nat.mod_self],
              cyc₁, List.getElem_take, fin3_add2_add2, ht₁_v1]
        -- Exact chord-splitting identity on all face barycenters!
        have hsplit_all : ∀ t : T.F,
            windingSum (cyc.map T.pos) (T.barycenter t) =
              windingSum (cyc₁.map T.pos) (T.barycenter t) +
                windingSum (cyc₂.map T.pos) (T.barycenter t) := by
          intro t
          have hb_open : T.barycenter t ∈ openTriangle (T.triPos t) :=
            ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
              by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
          have hchord : T.barycenter t ∉ closedSeg (T.pos (cyc[0]'(by omega))) (T.pos (cyc[m]'(by omega))) := by
            rw [hwm, ← ht₁_v1]
            exact Set.disjoint_left.mp
              (T.openTriangle_disjoint_closedSeg t (T.tri_adj t₁ (j₁ + 1) j₁ (fin3_add1_ne_self j₁))) hb_open
          have hsp := windingSum_eq_split_chord (P := cyc.map T.pos) (m := m) hm_ge2 (by simp; omega)
            (by simpa using hchord)
          simpa only [cyc₁, cyc₂, List.map_take, List.map_cons, List.map_drop, List.getElem_map] using hsp
        -- Therefore `windingSum P₂ (barycenter t_opp) = 2π`, proving `IsLexMaxCCW (cyc₂.map T.pos)`!
        have hccw₂ : IsLexMaxCCW (cyc₂.map T.pos) := by
          have hw1_opp : windingSum (cyc₁.map T.pos) (T.barycenter t_opp) = 0 := by
            rcases windingSum_eq_zero_or_two_pi hccw₁ (T.barycenter_not_mem_polyTrace hcyc₁ t_opp) with h0 | h2
            · exact h0
            · exact absurd ((T.mem_interiorFaces_iff hcyc₁ t_opp).mpr h2) htopp_out1
          have hw_opp := (T.mem_interiorFaces_iff hcyc t_opp).mp ht_opp_in
          have hw2_opp : windingSum (cyc₂.map T.pos) (T.barycenter t_opp) = 2 * Real.pi := by
            linarith [hsplit_all t_opp]
          exact isLexMaxCCW_of_lexMax_of_winding_two_pi hP₂ hlex₂
            (T.barycenter_not_mem_polyTrace hcyc₂ t_opp) hw2_opp
        set F₁ := T.interiorFaces cyc₁
        set F₂ := T.interiorFaces cyc₂
        have htopp_in2 : t_opp ∈ F₂ := by
          have hw1_opp : windingSum (cyc₁.map T.pos) (T.barycenter t_opp) = 0 := by
            rcases windingSum_eq_zero_or_two_pi hccw₁ (T.barycenter_not_mem_polyTrace hcyc₁ t_opp) with h0 | h2
            · exact h0
            · exact absurd ((T.mem_interiorFaces_iff hcyc₁ t_opp).mpr h2) htopp_out1
          rw [T.mem_interiorFaces_iff hcyc₂]
          linarith [hsplit_all t_opp, (T.mem_interiorFaces_iff hcyc t_opp).mp ht_opp_in]
        -- `F_in = F₁ ∪ F₂` and `Disjoint F₁ F₂`!
        have hdisj : Disjoint F₁ F₂ := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (T.mem_interiorFaces_iff hcyc₁ t).mp ht1
          have h2 := (T.mem_interiorFaces_iff hcyc₂ t).mp ht2
          rcases windingSum_eq_zero_or_two_pi hccw (T.barycenter_not_mem_polyTrace hcyc t) with h0 | h2p <;>
            linarith [hsplit_all t, Real.pi_pos]
        have hunion : F_in = F₁ ∪ F₂ := by
          ext t
          rw [Finset.mem_union, T.mem_interiorFaces_iff hcyc, T.mem_interiorFaces_iff hcyc₁,
            T.mem_interiorFaces_iff hcyc₂, hsplit_all t]
          rcases windingSum_eq_zero_or_two_pi hccw₁ (T.barycenter_not_mem_polyTrace hcyc₁ t) with h1 | h1 <;>
            rcases windingSum_eq_zero_or_two_pi hccw₂ (T.barycenter_not_mem_polyTrace hcyc₂ t) with h2 | h2
          · simp [h1, h2, ne_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
          · simp [h1, h2]
          · simp [h1, h2]
          · have hsum4 : 2 * Real.pi + 2 * Real.pi ≠ 2 * Real.pi := by linarith [Real.pi_pos]
            rcases windingSum_eq_zero_or_two_pi hccw (T.barycenter_not_mem_polyTrace hcyc t) with h0 | h2p <;>
              linarith [hsplit_all t, Real.pi_pos]
        have hF_card : F_in.card = F₁.card + F₂.card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hF1_pos : 0 < F₁.card := Finset.card_pos.mpr ⟨t₁, ht1_in1⟩
        have hF2_pos : 0 < F₂.card := Finset.card_pos.mpr ⟨t_opp, htopp_in2⟩
        have hF1_lt : F₁.card < n := by
          have h1 : F₁.card + F₂.card = n := hF_card.symm.trans hcard
          omega
        have hF2_lt : F₂.card < n := by
          have h1 : F₁.card + F₂.card = n := hF_card.symm.trans hcard
          omega
        obtain ⟨heuler₁, hconn₁⟩ := ih F₁.card hF1_lt cyc₁ rfl hcyc₁ hccw₁
        obtain ⟨heuler₂, hconn₂⟩ := ih F₂.card hF2_lt cyc₂ rfl hcyc₂ hccw₂
        -- Compute `V₁ ∩ V₂ = {cyc[0], w}` and `E₁ ∩ E₂ = {s(cyc[0], w)}`!
        have hV_union : V_in = T.vertsOfFaces F₁ ∪ T.vertsOfFaces F₂ := by
          simp only [V_in, hunion, PeriodicTriangulation.vertsOfFaces, Finset.union_biUnion]
        have hE_union : E_in = T.edgesOfFaces F₁ ∪ T.edgesOfFaces F₂ := by
          simp only [E_in, hunion, PeriodicTriangulation.edgesOfFaces, Finset.union_biUnion]
        have hV_inter : T.vertsOfFaces F₁ ∩ T.vertsOfFaces F₂ = {cyc[0]'(by omega), w} := by
          ext v
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hv1, hv2⟩
            obtain ⟨a, ha1, ja, hja⟩ := (T.mem_vertsOfFaces_iff F₁ v).mp hv1
            obtain ⟨b, hb2, jb, hjb⟩ := (T.mem_vertsOfFaces_iff F₂ v).mp hv2
            have hb_not1 : b ∉ F₁ := Finset.disjoint_right.mp hdisj hb2
            have ha_not2 : a ∉ F₂ := Finset.disjoint_left.mp hdisj ha1
            obtain ⟨t_a, j_a, hta1, hta_v, hta_out⟩ :=
              T.exists_boundary_edge_at_shared_vertex F₁ ha1 hb_not1 hja hjb
            obtain ⟨i₁, hi1a, hi1b⟩ := (hbd₁.2 t_a hta1 j_a).mp hta_out
            have hv_cyc1 : v ∈ cyc₁ := by
              rcases hta_v with h | h
              · rw [← h, ← hi1a]; exact List.getElem_mem _
              · rw [← h, ← hi1b]; exact List.getElem_mem _
            have hbd₂ := T.exact_boundary_interiorFaces hcyc₂ hccw₂
            obtain ⟨t_b, j_b, htb2, htb_v, htb_out⟩ :=
              T.exists_boundary_edge_at_shared_vertex F₂ hb2 ha_not2 hjb hja
            obtain ⟨i₂, hi2a, hi2b⟩ := (hbd₂.2 t_b htb2 j_b).mp htb_out
            have hv_cyc2 : v ∈ cyc₂ := by
              rcases htb_v with h | h
              · rw [← h, ← hi2a]; exact List.getElem_mem _
              · rw [← h, ← hi2b]; exact List.getElem_mem _
            -- `v ∈ cyc₁ ∧ v ∈ cyc₂` forces `v = cyc[0] ∨ v = w`!
            obtain ⟨r₁, hr₁, hr₁_eq⟩ := List.getElem_of_mem hv_cyc1
            simp only [cyc₁, List.getElem_take] at hr₁_eq
            rcases List.mem_cons.mp hv_cyc2 with rfl | hv_drop
            · exact Or.inl rfl
            · obtain ⟨r₂, hr₂, hr₂_eq⟩ := List.getElem_of_mem hv_drop
              rw [List.getElem_drop] at hr₂_eq
              have heq_idx : r₁ = m + r₂ :=
                (List.Nodup.getElem_inj_iff hcyc.2.1).mp (hr₁_eq.trans hr₂_eq.symm)
              have hr1_le : r₁ ≤ m := by simp [cyc₁] at hr₁; omega
              have hr2_0 : r₂ = 0 := by omega
              right
              have hgetm : cyc[m + r₂]'(by simp at hr₂; omega) = cyc[m]'hm_lt := by congr 1; omega
              rw [← hr₂_eq, hgetm, hwm]
          · rintro (rfl | rfl)
            · exact ⟨T.cyc_subset_vertsOfFaces hcyc₁ hccw₁ _ (by
                have : cyc₁[0]'(by omega) = cyc[0]'(by omega) := by simp [cyc₁]
                rw [← this]; exact List.getElem_mem _),
                T.cyc_subset_vertsOfFaces hcyc₂ hccw₂ _ (List.mem_cons_self ..)⟩
            · exact ⟨T.cyc_subset_vertsOfFaces hcyc₁ hccw₁ _ (by
                have : cyc₁[m]'(by omega) = w := by simp [cyc₁, hwm]
                rw [← this]; exact List.getElem_mem _),
                T.cyc_subset_vertsOfFaces hcyc₂ hccw₂ _ (List.mem_cons_of_mem _ (by
                  have : (cyc.drop m)[0]'(by simp; omega) = w := by simp [hwm]
                  rw [← this]; exact List.getElem_mem _))⟩
        have hE_inter : T.edgesOfFaces F₁ ∩ T.edgesOfFaces F₂ = {s(cyc[0]'(by omega), w)} := by
          ext e
          rw [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨he1, he2⟩
            obtain ⟨a, ha1, ja, rfl⟩ := (T.mem_edgesOfFaces_iff F₁ e).mp he1
            obtain ⟨b, hb2, jb, hjb⟩ := (T.mem_edgesOfFaces_iff F₂ _).mp he2
            have hv1 : T.triVerts a (ja + 1) ∈ T.vertsOfFaces F₁ ∩ T.vertsOfFaces F₂ := by
              rw [Finset.mem_inter]
              refine ⟨(T.mem_vertsOfFaces_iff F₁ _).mpr ⟨a, ha1, ja + 1, rfl⟩, ?_⟩
              rcases Sym2.eq_iff.mp hjb with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (T.mem_vertsOfFaces_iff F₂ _).mpr ⟨b, hb2, jb + 1, h1⟩
              · exact (T.mem_vertsOfFaces_iff F₂ _).mpr ⟨b, hb2, jb + 2, h2⟩
            have hv2 : T.triVerts a (ja + 2) ∈ T.vertsOfFaces F₁ ∩ T.vertsOfFaces F₂ := by
              rw [Finset.mem_inter]
              refine ⟨(T.mem_vertsOfFaces_iff F₁ _).mpr ⟨a, ha1, ja + 2, rfl⟩, ?_⟩
              rcases Sym2.eq_iff.mp hjb with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (T.mem_vertsOfFaces_iff F₂ _).mpr ⟨b, hb2, jb + 2, h2⟩
              · exact (T.mem_vertsOfFaces_iff F₂ _).mpr ⟨b, hb2, jb + 1, h1⟩
            rw [hV_inter, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
            have hne := (T.tri_adj a (ja + 1) (ja + 2) (fin3_add1_ne_add2 ja)).ne
            rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hne
            · rw [h1, h2]
            · rw [h1, h2, Sym2.eq_swap]
            · exact absurd (h1.trans h2.symm) hne
          · rintro rfl
            refine ⟨(T.mem_edgesOfFaces_iff F₁ _).mpr ⟨t₁, ht1_in1, j₁ + 2, ?_⟩,
              (T.mem_edgesOfFaces_iff F₂ _).mpr ⟨t_opp, htopp_in2, (T.oppFace (t₁, j₁ + 2)).2, ?_⟩⟩
            · rw [fin3_add2_add1, fin3_add2_add2, ht₁_v1, Sym2.eq_swap]
            · rw [T.oppFace_verts_1 t₁ (j₁ + 2), T.oppFace_verts_2 t₁ (j₁ + 2),
                fin3_add2_add2, fin3_add2_add1, ht₁_v1]
        have hV_c : V_in.card + 2 = (T.vertsOfFaces F₁).card + (T.vertsOfFaces F₂).card := by
          have h := Finset.card_union_add_card_inter (T.vertsOfFaces F₁) (T.vertsOfFaces F₂)
          rw [← hV_union, hV_inter, Finset.card_pair hw_ne0.symm] at h; exact h
        have hE_c : E_in.card + 1 = (T.edgesOfFaces F₁).card + (T.edgesOfFaces F₂).card := by
          have h := Finset.card_union_add_card_inter (T.edgesOfFaces F₁) (T.edgesOfFaces F₂)
          rw [← hE_union, hE_inter, Finset.card_singleton] at h; exact h
        have he1 : (T.vertsOfFaces F₁).card + F₁.card = (T.edgesOfFaces F₁).card + 1 := heuler₁
        have he2 : (T.vertsOfFaces F₂).card + F₂.card = (T.edgesOfFaces F₂).card + 1 := heuler₂
        refine ⟨by change V_in.card + F_in.card = E_in.card + 1; omega, ?_⟩
        -- Dual connectivity: `F₁` connected, `F₂` connected, and `t₁ ∈ F₁` adjacent to `t_opp ∈ F₂`!
        have hadj_bridge : (T.dualGraphOn F_in).Adj ⟨t₁, ht₁_in⟩ ⟨t_opp, ht_opp_in⟩ :=
          ⟨fun h => (T.oppFace_ne_face t₁ (j₁ + 2)) (congrArg Subtype.val h).symm, Or.inl ⟨j₁ + 2, rfl⟩⟩
        have hlift1 : ∀ a b : {t : T.F // t ∈ F₁}, (T.dualGraphOn F₁).Reachable a b →
            (T.dualGraphOn F_in).Reachable ⟨a.1, hunion ▸ Finset.mem_union_left F₂ a.2⟩
              ⟨b.1, hunion ▸ Finset.mem_union_left F₂ b.2⟩ := by
          intro a b hr
          obtain ⟨p⟩ := hr
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hstep _ ih_r =>
            refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih_r
            exact ⟨fun h => hstep.1 (Subtype.ext (by simpa using congrArg Subtype.val h)), hstep.2⟩
        have hlift2 : ∀ a b : {t : T.F // t ∈ F₂}, (T.dualGraphOn F₂).Reachable a b →
            (T.dualGraphOn F_in).Reachable ⟨a.1, hunion ▸ Finset.mem_union_right F₁ a.2⟩
              ⟨b.1, hunion ▸ Finset.mem_union_right F₁ b.2⟩ := by
          intro a b hr
          obtain ⟨p⟩ := hr
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hstep _ ih_r =>
            refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih_r
            exact ⟨fun h => hstep.1 (Subtype.ext (by simpa using congrArg Subtype.val h)), hstep.2⟩
        have hto_t1 : ∀ x : {t : T.F // t ∈ F_in}, (T.dualGraphOn F_in).Reachable x ⟨t₁, ht₁_in⟩ := by
          intro x
          have hx_u : x.1 ∈ F₁ ∪ F₂ := hunion ▸ x.2
          rcases Finset.mem_union.mp hx_u with hx1 | hx2
          · exact hlift1 ⟨x.1, hx1⟩ ⟨t₁, ht1_in1⟩ (hconn₁.preconnected ⟨x.1, hx1⟩ ⟨t₁, ht1_in1⟩)
          · exact (hlift2 ⟨x.1, hx2⟩ ⟨t_opp, htopp_in2⟩ (hconn₂.preconnected ⟨x.1, hx2⟩ ⟨t_opp, htopp_in2⟩)).trans
              hadj_bridge.symm.reachable
        exact SimpleGraph.Connected.mk fun a b => (hto_t1 a).trans (hto_t1 b).symm
    · -- === CASE 2: `w ∉ cyc` (detour around `t₁`: `cyc' = cyc[0] :: w :: cyc.tail`) ===
      let cyc' := cyc[0]'(by omega) :: w :: cyc.tail
      have hlen' : cyc'.length = cyc.length + 1 := by simp [cyc']; omega
      have hcyc_cons : cyc = cyc[0]'(by omega) :: cyc.tail := by
        rw [← List.head_eq_getElem_zero (List.ne_nil_of_length_pos (by omega))]
        exact (List.cons_head_tail (List.ne_nil_of_length_pos (by omega))).symm
      have hcyc' : T.IsSimplePrimalCycle cyc' := by
        refine ⟨by omega, ?_, fun i => ?_⟩
        · have hnd := hcyc.2.1
          rw [hcyc_cons, List.nodup_cons] at hnd
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨fun h => ?_, fun h => hw_mem (hcyc_cons ▸ List.mem_cons_of_mem _ h), hnd.2⟩
          rcases List.mem_cons.mp h with heq | htail
          · exact hw_ne0 heq.symm
          · exact hnd.1 htail
        · have hi : i.val < cyc.length + 1 := by omega
          by_cases hi0 : i.val = 0
          · have hmod : (i.val + 1) % cyc'.length = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)]
            have hg1 : cyc'[i.val]'(by omega) = cyc[0]'(by omega) := by
              have : cyc'[i.val]'(by omega) = cyc'[0]'(by omega) := by congr 1
              rw [this]; rfl
            have hg2 : cyc'[(i.val + 1) % cyc'.length]'(Nat.mod_lt _ (by omega)) = w := by
              simp only [hmod, cyc', List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hg1, hg2, ← ht₁_v1]
            exact T.tri_adj t₁ (j₁ + 1) j₁ (fin3_add1_ne_self j₁)
          · by_cases hi1 : i.val = 1
            · have hmod : (i.val + 1) % cyc'.length = 2 := by rw [hi1, Nat.mod_eq_of_lt (by omega)]
              have hg1 : cyc'[i.val]'(by omega) = w := by
                have : cyc'[i.val]'(by omega) = cyc'[1]'(by omega) := by congr 1
                rw [this]; rfl
              have hg2 : cyc'[(i.val + 1) % cyc'.length]'(Nat.mod_lt _ (by omega)) = cyc[1]'(by omega) := by
                simp only [hmod, cyc', List.getElem_cons_succ, List.getElem_tail]
              rw [hg1, hg2, ← ht₁_v2]
              exact T.tri_adj t₁ j₁ (j₁ + 2) (fin3_add2_ne_self j₁).symm
            · by_cases hlast : i.val = cyc.length
              · have hmod : (i.val + 1) % cyc'.length = 0 := by rw [hlast, hlen', Nat.mod_self]
                have hget1 : cyc'[i.val]'(by omega) = cyc[cyc.length - 1]'(by omega) := by
                  have hsuc : i.val = (cyc.length - 2) + 2 := by omega
                  have hg : cyc'[i.val]'(by omega) = cyc'[(cyc.length - 2) + 2]'(by omega) := by congr 1
                  rw [hg]; simp only [cyc', List.getElem_cons_succ, List.getElem_tail]
                  congr 1; omega
                have hget2 : cyc'[(i.val + 1) % cyc'.length]'(Nat.mod_lt _ (by omega)) = cyc[0]'(by omega) := by
                  simp only [hmod, cyc', List.getElem_cons_zero]
                rw [hget1, hget2]
                have he := hcyc.2.2 ⟨cyc.length - 1, by omega⟩
                have hmod2 : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
                simpa only [hmod2] using he
              · have hmod : (i.val + 1) % cyc'.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hget1 : cyc'[i.val]'(by omega) = cyc[i.val - 1]'(by omega) := by
                  have hsuc : i.val = (i.val - 2) + 2 := by omega
                  have hg : cyc'[i.val]'(by omega) = cyc'[(i.val - 2) + 2]'(by omega) := by congr 1
                  rw [hg]; simp only [cyc', List.getElem_cons_succ, List.getElem_tail]
                  congr 1; omega
                have hget2 : cyc'[(i.val + 1) % cyc'.length]'(Nat.mod_lt _ (by omega)) = cyc[i.val]'(by omega) := by
                  have hsuc : (i.val + 1) % cyc'.length = (i.val - 1) + 2 := by rw [hmod]; omega
                  have hg : cyc'[(i.val + 1) % cyc'.length]'(Nat.mod_lt _ (by omega)) = cyc'[(i.val - 1) + 2]'(by omega) := by
                    congr 1
                  rw [hg]; simp only [cyc', List.getElem_cons_succ, List.getElem_tail]
                  congr 1; omega
                rw [hget1, hget2]
                have he := hcyc.2.2 ⟨i.val - 1, by omega⟩
                have hmod2 : (i.val - 1 + 1) % cyc.length = i.val := by
                  rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]
                simpa only [hmod2] using he
      have hP' := T.isSimplePolygon_of_isSimplePrimalCycle hcyc'
      have hlex' : ∀ j : Fin (cyc'.map T.pos).length, j.val ≠ 0 →
          lexLt (cyc'.map T.pos)[j.val] ((cyc'.map T.pos)[0]'(by simp [cyc'])) := by
        intro j hj0
        have hjlt : j.val < cyc.length + 1 := by simpa [hlen'] using j.isLt
        by_cases hj1 : j.val = 1
        · have hg : (cyc'.map T.pos)[j.val] = T.pos w := by
            have : (cyc'.map T.pos)[j.val] = (cyc'.map T.pos)[1]'(by simp [cyc']) := by congr 1
            rw [this]; rfl
          rw [hg]; exact hw_lex
        · have hget : (cyc'.map T.pos)[j.val] = T.pos (cyc[j.val - 1]'(by omega)) := by
            simp only [List.getElem_map]
            have hsuc : j.val = (j.val - 2) + 2 := by omega
            have hg : cyc'[j.val]'(by omega) = cyc'[(j.val - 2) + 2]'(by omega) := by congr 1
            rw [hg]; simp only [cyc', List.getElem_cons_succ, List.getElem_tail]
            congr 2; omega
          rw [hget]
          simp only [cyc', List.getElem_map, List.getElem_cons_zero]
          simpa only [List.getElem_map] using hlex ⟨j.val - 1, by simp; omega⟩ (by dsimp; omega)
      -- Across `(cyc[1], w)` (`j₁ + 1`) and `(w, cyc[0])` (`j₁ + 2`), BOTH neighbors `t_b, t_a` lie in `F_in \ {t₁}`!
      set t_a := (T.oppFace (t₁, j₁ + 2)).1
      set t_b := (T.oppFace (t₁, j₁ + 1)).1
      have hta_ne : t_a ≠ t₁ := T.oppFace_ne_face t₁ (j₁ + 2)
      have htb_ne : t_b ≠ t₁ := T.oppFace_ne_face t₁ (j₁ + 1)
      have hta_in : t_a ∈ F_in := by
        by_contra hout
        obtain ⟨i, hi1, _⟩ := (hbd.2 t₁ ht₁_in (j₁ + 2)).mp hout
        rw [fin3_add2_add1] at hi1
        exact hw_mem (by change T.triVerts t₁ j₁ ∈ cyc; rw [← hi1]; exact List.getElem_mem _)
      have htb_in : t_b ∈ F_in := by
        by_contra hout
        obtain ⟨i, _, hi2⟩ := (hbd.2 t₁ ht₁_in (j₁ + 1)).mp hout
        rw [fin3_add1_add2] at hi2
        exact hw_mem (by change T.triVerts t₁ j₁ ∈ cyc; rw [← hi2]; exact List.getElem_mem _)
      -- Exact winding identity via `windingSum_detour_add_tri`!
      have hwind' : ∀ t : T.F,
          windingSum (cyc'.map T.pos) (T.barycenter t) =
            windingSum (cyc.map T.pos) (T.barycenter t) - (if t = t₁ then 2 * Real.pi else 0) := by
        intro t
        have hb_open : T.barycenter t ∈ openTriangle (T.triPos t) :=
          ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
            by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
        have h1 : T.barycenter t ∉ closedSeg (T.pos (cyc[0]'(by omega))) (T.pos w) := by
          rw [← ht₁_v1]
          exact Set.disjoint_left.mp
            (T.openTriangle_disjoint_closedSeg t (T.tri_adj t₁ (j₁ + 1) j₁ (fin3_add1_ne_self j₁))) hb_open
        have h2 : T.barycenter t ∉ closedSeg (T.pos w) (T.pos (cyc[1]'(by omega))) := by
          rw [← ht₁_v2]
          exact Set.disjoint_left.mp
            (T.openTriangle_disjoint_closedSeg t (T.tri_adj t₁ j₁ (j₁ + 2) (fin3_add2_ne_self j₁).symm)) hb_open
        have hdet := windingSum_detour_add_tri (P := cyc.map T.pos) (by simp; omega)
          (by simpa using h1) (by simpa using h2)
        simp only [List.map_tail, List.getElem_map] at hdet
        have hmap' : cyc'.map T.pos = T.pos (cyc[0]'(by omega)) :: T.pos w :: (cyc.map T.pos).tail := by
          simp [cyc', List.map_tail]
        rw [hmap', ← htri_bary t]
        linarith
      have hccw' : IsLexMaxCCW (cyc'.map T.pos) := by
        refine isLexMaxCCW_of_lexMax_of_winding_two_pi hP' hlex'
          (T.barycenter_not_mem_polyTrace hcyc' t_a) ?_
        rw [hwind' t_a, if_neg hta_ne, (T.mem_interiorFaces_iff hcyc t_a).mp hta_in, sub_zero]
      set F_in' := T.interiorFaces cyc'
      have hFin'_eq : F_in' = F_in.erase t₁ := by
        ext t
        rw [Finset.mem_erase, T.mem_interiorFaces_iff hcyc', T.mem_interiorFaces_iff hcyc, hwind' t]
        split_ifs with h
        · subst h
          have := (T.mem_interiorFaces_iff hcyc t₁).mp ht₁_in
          simp [this, ne_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
        · simp [h]
      have hcard' : F_in'.card < n := by
        rw [hFin'_eq, Finset.card_erase_of_mem ht₁_in, hcard]
        have hpos : 0 < F_in.card := Finset.card_pos.mpr ⟨t₁, ht₁_in⟩
        omega
      obtain ⟨heuler', hconn'⟩ := ih F_in'.card hcard' cyc' rfl hcyc' hccw'
      have hFin_ins : F_in = insert t₁ F_in' := by rw [hFin'_eq, Finset.insert_erase ht₁_in]
      have ht₁_not' : t₁ ∉ F_in' := by rw [hFin'_eq]; exact Finset.notMem_erase _ _
      -- `V_in = V_in'` (`cyc[0], cyc[1], w` all belong to `cyc'`!)
      have hVin_eq : V_in = T.vertsOfFaces F_in' := by
        ext v
        rw [T.mem_vertsOfFaces_iff, T.mem_vertsOfFaces_iff, hFin_ins]
        constructor
        · rintro ⟨t, ht, j, rfl⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases fin3_tri_cases j₁ j with rfl | rfl | rfl
            · exact (T.mem_vertsOfFaces_iff F_in' _).mp
                (T.cyc_subset_vertsOfFaces hcyc' hccw' w (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            · exact (T.mem_vertsOfFaces_iff F_in' _).mp
                (T.cyc_subset_vertsOfFaces hcyc' hccw' _ (ht₁_v1 ▸ List.mem_cons_self ..))
            · exact (T.mem_vertsOfFaces_iff F_in' _).mp
                (T.cyc_subset_vertsOfFaces hcyc' hccw' _ (by
                  rw [ht₁_v2]
                  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                  have : cyc.tail[0]'(by simp; omega) = cyc[1]'(by omega) := List.getElem_tail _
                  rw [← this]; exact List.getElem_mem _))
          · exact ⟨t, ht', j, rfl⟩
        · rintro ⟨t, ht', j, rfl⟩
          exact ⟨t, Finset.mem_insert_of_mem ht', j, rfl⟩
      -- `E_in = insert s(cyc[0], cyc[1]) E_in'`, and `s(cyc[0], cyc[1]) ∉ E_in'`!
      have he_not' : s(cyc[0]'(by omega), cyc[1]'(by omega)) ∉ T.edgesOfFaces F_in' := by
        intro hmem
        obtain ⟨t, ht', j, hj⟩ := (T.mem_edgesOfFaces_iff F_in' _).mp hmem
        rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq := (T.edge_two_faces hadj0).choose_spec.2 (t, j)
            ⟨h1, by simpa only [show (0 + 1) % cyc.length = 1 by rw [Nat.mod_eq_of_lt (by omega)]] using h2⟩
          have ht_eq : t = t₁ := congrArg Prod.fst heq
          exact ht₁_not' (ht_eq ▸ ht')
        · have huniq := (T.edge_two_faces (T.tri_adj t₁ (j₁ + 2) (j₁ + 1) (fin3_add2_ne_add1 j₁))).choose_spec.2
            (t, j) ⟨by rw [ht₁_v2]; exact h1, by rw [ht₁_v1]; exact h2⟩
          have ht_eq : t = (T.oppFace (t₁, j₁)).1 := congrArg Prod.fst huniq
          rw [hFin'_eq, Finset.mem_erase] at ht'
          exact ht₁_opp_out (ht_eq ▸ ht'.2)
      have hta_in' : t_a ∈ F_in' := hFin'_eq ▸ Finset.mem_erase.mpr ⟨hta_ne, hta_in⟩
      have htb_in' : t_b ∈ F_in' := hFin'_eq ▸ Finset.mem_erase.mpr ⟨htb_ne, htb_in⟩
      have hEin_ins : E_in = insert s(cyc[0]'(by omega), cyc[1]'(by omega)) (T.edgesOfFaces F_in') := by
        ext e
        rw [Finset.mem_insert, T.mem_edgesOfFaces_iff, T.mem_edgesOfFaces_iff, hFin_ins]
        constructor
        · rintro ⟨t, ht, j, rfl⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases fin3_tri_cases j₁ j with rfl | rfl | rfl
            · left; rw [ht₁_v1, ht₁_v2]
            · right
              refine ⟨t_b, htb_in', (T.oppFace (t₁, j₁ + 1)).2, ?_⟩
              rw [T.oppFace_verts_1 t₁ (j₁ + 1), T.oppFace_verts_2 t₁ (j₁ + 1), Sym2.eq_swap]
            · right
              refine ⟨t_a, hta_in', (T.oppFace (t₁, j₁ + 2)).2, ?_⟩
              rw [T.oppFace_verts_1 t₁ (j₁ + 2), T.oppFace_verts_2 t₁ (j₁ + 2), Sym2.eq_swap]
          · exact Or.inr ⟨t, ht', j, rfl⟩
        · rintro (rfl | ⟨t, ht', j, rfl⟩)
          · exact ⟨t₁, Finset.mem_insert_self _ _, j₁, by rw [ht₁_v1, ht₁_v2]⟩
          · exact ⟨t, Finset.mem_insert_of_mem ht', j, rfl⟩
      have hF_c : F_in.card = F_in'.card + 1 := by rw [hFin_ins, Finset.card_insert_of_notMem ht₁_not']
      have hE_c : E_in.card = (T.edgesOfFaces F_in').card + 1 := by rw [hEin_ins, Finset.card_insert_of_notMem he_not']
      have heuler_eq : (T.vertsOfFaces F_in').card + F_in'.card = (T.edgesOfFaces F_in').card + 1 := heuler'
      refine ⟨by change V_in.card + F_in.card = E_in.card + 1; rw [hVin_eq]; omega, ?_⟩
      have hadj_ta : (T.dualGraphOn F_in).Adj ⟨t₁, ht₁_in⟩ ⟨t_a, hta_in⟩ :=
        ⟨fun h => hta_ne (congrArg Subtype.val h).symm, Or.inl ⟨j₁ + 2, rfl⟩⟩
      have hlift : ∀ a b : {t : T.F // t ∈ F_in'}, (T.dualGraphOn F_in').Reachable a b →
          (T.dualGraphOn F_in).Reachable ⟨a.1, hFin_ins ▸ Finset.mem_insert_of_mem a.2⟩
            ⟨b.1, hFin_ins ▸ Finset.mem_insert_of_mem b.2⟩ := by
        intro a b hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hstep _ ih_r =>
          refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih_r
          exact ⟨fun h => hstep.1 (Subtype.ext (by simpa using congrArg Subtype.val h)), hstep.2⟩
      have hto_t1 : ∀ x : {t : T.F // t ∈ F_in}, (T.dualGraphOn F_in).Reachable x ⟨t₁, ht₁_in⟩ := by
        intro x
        by_cases hx : x.1 = t₁
        · have hx_eq : x = ⟨t₁, ht₁_in⟩ := Subtype.ext hx
          rw [hx_eq]
        · have hx' : x.1 ∈ F_in' := hFin'_eq ▸ Finset.mem_erase.mpr ⟨hx, x.2⟩
          exact (hlift ⟨x.1, hx'⟩ ⟨t_a, hta_in'⟩ (hconn'.preconnected ⟨x.1, hx'⟩ ⟨t_a, hta_in'⟩)).trans
            hadj_ta.symm.reachable
      exact SimpleGraph.Connected.mk fun a b => (hto_t1 a).trans (hto_t1 b).symm

/-! ### 5. Deterministic Annulus Cycle & Coning to `v_∞` (Lemma 2.10) -/

private lemma walk_arg_telescope' {e x : ℂ} (he : e ≠ 0) {pts : List ℂ} (hpts : 1 ≤ pts.length)
    (hpos : ∀ p ∈ pts, 0 < (e * (p - x)).re) :
    ∑ k : Fin (pts.length - 1),
      Complex.arg ((pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x)) =
    Complex.arg (e * (pts[pts.length - 1]'(by omega) - x)) -
    Complex.arg (e * (pts[0]'(by omega) - x)) := by
  have hterm : ∀ k : Fin (pts.length - 1),
      Complex.arg ((pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x)) =
      Complex.arg (e * (pts[k.val + 1]'(by omega) - x)) -
      Complex.arg (e * (pts[k.val]'(by omega) - x)) := by
    intro k
    have hdiv : (pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x) =
        (e * (pts[k.val + 1]'(by omega) - x)) / (e * (pts[k.val]'(by omega) - x)) := by
      field_simp [he]
    rw [hdiv]
    exact arg_div_eq_sub_of_pos_re (hpos _ (List.getElem_mem _)) (hpos _ (List.getElem_mem _))
  simp_rw [hterm]
  have htel : ∀ n (hn : n < pts.length),
      ∑ k : Fin n,
        (Complex.arg (e * (pts[k.val + 1]'(by omega) - x)) -
         Complex.arg (e * (pts[k.val]'(by omega) - x))) =
      Complex.arg (e * (pts[n]'hn - x)) -
      Complex.arg (e * (pts[0]'(by omega) - x)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihm (by omega)]
      ring
  exact htel (pts.length - 1) (by omega)

/-- Deterministic simple lex-max-CCW primal cycle in `B(x, R + dMax) \ B(x, R - dMax)` winding
around `x` with `windingSum = 2π` for any `R > 4 * T.dMax`. -/
lemma PeriodicTriangulation.exists_annulus_ccw_cycle (T : PeriodicTriangulation)
    (x : ℂ) {R : ℝ} (hR : 4 * T.dMax < R) :
    ∃ cyc : List T.V,
      T.IsSimplePrimalCycle cyc ∧ IsLexMaxCCW (cyc.map T.pos) ∧
      (∀ v ∈ cyc, R - T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ R + T.dMax) ∧
      windingSum (cyc.map T.pos) x = 2 * Real.pi := by
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have hR_pos : 0 < R := by linarith
  -- Quarter-circle curves `γ q` for `q = 0, 1, 2, 3`.
  let γ : Fin 4 → ℝ → ℂ := fun q s =>
    x + (R : ℂ) * Complex.exp (Complex.I * (((q.val : ℝ) * (Real.pi / 2) + s * (Real.pi / 2) : ℝ) : ℂ))
  have hγ_cont : ∀ q : Fin 4, ContinuousOn (γ q) (Set.Icc 0 1) := fun q => by
    unfold γ; fun_prop
  have hγ_norm : ∀ q s, ‖γ q s - x‖ = R := fun q s => by
    simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR_pos, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Endpoints match cyclically: `γ q 1 = γ (q + 1) 0`!
  have hγ_end : ∀ q : Fin 4, γ q 1 = γ (q + 1) 0 := by
    intro q
    simp only [γ]
    congr 2
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · congr 1; simp only [Fin.val_zero, Fin.reduceAdd, Fin.val_one]; push_cast; ring
    · congr 1; simp only [Fin.val_one, Fin.reduceAdd, Fin.val_two]; push_cast; ring
    · congr 1; simp only [Fin.val_two, Fin.reduceAdd]; push_cast; norm_num; ring
    · have h1 : (((3 : Fin 4).val : ℝ) * (Real.pi / 2) + 1 * (Real.pi / 2)) = 2 * Real.pi := by norm_num; ring
      have h2 : (((0 : Fin 4).val : ℝ) * (Real.pi / 2) + 0 * (Real.pi / 2)) = 0 := by simp
      change Complex.exp (Complex.I * (((3 : Fin 4).val : ℝ) * (Real.pi / 2) + 1 * (Real.pi / 2) : ℝ)) =
        Complex.exp (Complex.I * (((0 : Fin 4).val : ℝ) * (Real.pi / 2) + 0 * (Real.pi / 2) : ℝ))
      rw [h1, h2]
      simp [Complex.exp_two_pi_mul_I, mul_comm Complex.I]
  -- Pick covering triangles for the 4 cardinal points `γ q 0`.
  have hcov : ∀ q : Fin 4, ∃ t : T.F, γ q 0 ∈ closedTriangle (T.triPos t) :=
    fun q => T.closedTri_cover (γ q 0)
  choose t_c ht_c using hcov
  -- Get 4 walks `w q` from `triVerts (t_c q) 0` to `triVerts (t_c (q + 1)) 0`!
  have hwalks : ∀ q : Fin 4,
      ∃ (w : List T.V) (hw : 1 ≤ w.length), IsVertexWalk T.G w ∧
        w[0]'(by omega) = T.triVerts (t_c q) 0 ∧
        w[w.length - 1]'(by omega) = T.triVerts (t_c (q + 1)) 0 ∧
        ∀ v ∈ w, ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖T.pos v - γ q s‖ ≤ T.dMax :=
    fun q => T.exists_walk_near_curve (hγ_cont q) (ht_c q) (hγ_end q ▸ ht_c (q + 1))
  choose w hw_len hw_walk hw_start hw_end hw_near using hwalks
  -- Every vertex of `w q` lies in the rotated right half-plane `0 < (e q * (pos v - x)).re`!
  let e : Fin 4 → ℂ := ![1 - Complex.I, -1 - Complex.I, -1 + Complex.I, 1 + Complex.I]
  have he_ne : ∀ q : Fin 4, e q ≠ 0 := by
    intro q; fin_cases q <;> intro h <;> have := congrArg Complex.re h <;> simp [e] at this
  have hw_half : ∀ q : Fin 4, ∀ v ∈ w q, 0 < (e q * (T.pos v - x)).re := by
    intro q v hv
    obtain ⟨s, ⟨hs0, hs1⟩, hdist⟩ := hw_near q v hv
    have hθ_sin : 0 ≤ Real.sin (s * (Real.pi / 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hθ_cos : 0 ≤ Real.cos (s * (Real.pi / 2)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsum_ge : 1 ≤ Real.cos (s * (Real.pi / 2)) + Real.sin (s * (Real.pi / 2)) := by
      have hsq : Real.cos (s * (Real.pi / 2)) ^ 2 + Real.sin (s * (Real.pi / 2)) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      nlinarith [mul_nonneg hθ_cos hθ_sin]
    -- Compute `(e q * (γ q s - x)).re = R * (cos(s π/2) + sin(s π/2)) ≥ R`!
    have hre_γ : (e q * (γ q s - x)).re = R * (Real.cos (s * (Real.pi / 2)) + Real.sin (s * (Real.pi / 2))) := by
      have hexp : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := fun θ => by
        rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [γ, add_sub_cancel_left]
      rw [hexp]
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · simp only [e, Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
        ring
      · have he1 : e 1 = -1 - Complex.I := rfl
        rw [he1]
        simp only [Fin.val_one, Nat.cast_one, one_mul]
        rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
        ring
      · have he2 : e 2 = -1 + Complex.I := rfl
        have h2pi : ((2 : Fin 4).val : ℝ) * (Real.pi / 2) = Real.pi := by norm_num; ring
        rw [he2, h2pi]
        rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
        ring
      · have he3 : e 3 = 1 + Complex.I := rfl
        have h3pi : ((3 : Fin 4).val : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 := by norm_num; ring
        rw [he3, h3pi]
        have hcos3 : Real.cos (Real.pi + Real.pi / 2 + s * (Real.pi / 2)) = Real.sin (s * (Real.pi / 2)) := by
          rw [add_assoc, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
        have hsin3 : Real.sin (Real.pi + Real.pi / 2 + s * (Real.pi / 2)) = -Real.cos (s * (Real.pi / 2)) := by
          rw [add_assoc, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
        rw [hcos3, hsin3]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
        ring
    have he_norm : ‖e q‖ ≤ 2 := by
      have hsq : ‖e q‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        fin_cases q <;> simp [e] <;> norm_num
      nlinarith [norm_nonneg (e q)]
    have hdiff : |(e q * (T.pos v - γ q s)).re| ≤ 2 * T.dMax := by
      calc |(e q * (T.pos v - γ q s)).re| ≤ ‖e q * (T.pos v - γ q s)‖ := Complex.abs_re_le_norm _
        _ = ‖e q‖ * ‖T.pos v - γ q s‖ := norm_mul _ _
        _ ≤ 2 * T.dMax := mul_le_mul he_norm hdist (norm_nonneg _) (by norm_num)
    have hsplit : (e q * (T.pos v - x)).re = (e q * (γ q s - x)).re + (e q * (T.pos v - γ q s)).re := by
      have : e q * (T.pos v - x) = e q * (γ q s - x) + e q * (T.pos v - γ q s) := by ring
      rw [this, Complex.add_re]
    have h1 := (abs_le.mp hdiff).1
    nlinarith
  -- Every vertex of `w q` lies in the annulus `[R - dMax, R + dMax]` around `x`!
  have hw_ann : ∀ q : Fin 4, ∀ v ∈ w q, R - T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ R + T.dMax := by
    intro q v hv
    obtain ⟨s, _, hdist⟩ := hw_near q v hv
    have h1 : ‖γ q s - x‖ ≤ ‖T.pos v - γ q s‖ + ‖T.pos v - x‖ := by
      have : γ q s - x = -(T.pos v - γ q s) + (T.pos v - x) := by ring
      rw [this]; exact le_trans (norm_add_le _ _) (by rw [norm_neg])
    have h2 : ‖T.pos v - x‖ ≤ ‖T.pos v - γ q s‖ + ‖γ q s - x‖ := by
      have : T.pos v - x = (T.pos v - γ q s) + (γ q s - x) := by ring
      rw [this]; exact norm_add_le _ _
    rw [hγ_norm q s] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Consecutive endpoints are distinct, so each of the four walks has at least two vertices.
  have hw_len2 : ∀ q : Fin 4, 2 ≤ (w q).length := by
    intro q
    by_contra hlt
    have h1 : (w q).length = 1 := by have := hw_len q; omega
    have heq : T.triVerts (t_c q) 0 = T.triVerts (t_c (q + 1)) 0 := by
      rw [← hw_start q, ← hw_end q]; congr 1; omega
    have hds1 := T.dist_vert_le_dMax_of_mem_closedTriangle (t_c q) (ht_c q) 0
    have hds2 := T.dist_vert_le_dMax_of_mem_closedTriangle (t_c (q + 1)) (ht_c (q + 1)) 0
    rw [heq] at hds1
    have hdist_c : ‖γ q 0 - γ (q + 1) 0‖ ≤ 2 * T.dMax := by
      have : γ q 0 - γ (q + 1) 0 = -(T.pos (T.triVerts (t_c (q + 1)) 0) - γ q 0) +
          (T.pos (T.triVerts (t_c (q + 1)) 0) - γ (q + 1) 0) := by ring
      rw [this]
      calc ‖_‖ ≤ ‖-(T.pos (T.triVerts (t_c (q + 1)) 0) - γ q 0)‖ +
            ‖T.pos (T.triVerts (t_c (q + 1)) 0) - γ (q + 1) 0‖ := norm_add_le _ _
        _ ≤ 2 * T.dMax := by rw [norm_neg]; linarith
    have hsq_c : ‖γ q 0 - γ (q + 1) 0‖ ^ 2 = 2 * R ^ 2 := by
      have hsub : γ q 0 - γ (q + 1) 0 = (γ q 0 - x) - (γ (q + 1) 0 - x) := by ring
      rw [hsub, Complex.sq_norm, Complex.normSq_apply]
      have hexp : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := fun θ => by
        rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [γ, add_sub_cancel_left, hexp]
      have h0p : ((0 : Fin 4).val : ℝ) * (Real.pi / 2) + 0 * (Real.pi / 2) = 0 := by simp
      have h1p : ((1 : Fin 4).val : ℝ) * (Real.pi / 2) + 0 * (Real.pi / 2) = Real.pi / 2 := by simp
      have h2p : ((2 : Fin 4).val : ℝ) * (Real.pi / 2) + 0 * (Real.pi / 2) = Real.pi := by norm_num; ring
      have h3p : ((3 : Fin 4).val : ℝ) * (Real.pi / 2) + 0 * (Real.pi / 2) = Real.pi + Real.pi / 2 := by norm_num; ring
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · simp only [Fin.reduceAdd, h0p, h1p, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [Complex.mul_re, Complex.mul_im]; ring
      · simp only [Fin.reduceAdd, h1p, h2p, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
        simp [Complex.mul_re, Complex.mul_im]; ring
      · simp only [Fin.reduceAdd, h2p, h3p, Real.cos_pi, Real.sin_pi, Real.cos_add, Real.sin_add,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [Complex.mul_re, Complex.mul_im]; ring
      · simp only [Fin.reduceAdd, h3p, h0p, Real.cos_zero, Real.sin_zero, Real.cos_add, Real.sin_add,
          Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [Complex.mul_re, Complex.mul_im]; ring
    nlinarith [norm_nonneg (γ q 0 - γ (q + 1) 0)]
  let d0 := (w 0).dropLast
  let d1 := (w 1).dropLast
  let d2 := (w 2).dropLast
  let d3 := (w 3).dropLast
  let W := d0 ++ d1 ++ d2 ++ d3
  have hw0l := hw_len2 0
  have hw1l := hw_len2 1
  have hw2l := hw_len2 2
  have hw3l := hw_len2 3
  have hW_len : W.length = ((w 0).length - 1) + ((w 1).length - 1) + ((w 2).length - 1) + ((w 3).length - 1) := by
    simp only [W, d0, d1, d2, d3, List.length_append, List.length_dropLast]
  have hW_pos : 1 ≤ W.length := by omega
  have hW_mem : ∀ v ∈ W, ∃ q : Fin 4, v ∈ w q := by
    intro v hv
    simp only [W, d0, d1, d2, d3, List.mem_append] at hv
    rcases hv with ((h | h) | h) | h
    · exact ⟨0, List.dropLast_subset _ h⟩
    · exact ⟨1, List.dropLast_subset _ h⟩
    · exact ⟨2, List.dropLast_subset _ h⟩
    · exact ⟨3, List.dropLast_subset _ h⟩
  -- Helper: get element of `W` in each of the 4 blocks!
  set n0 := (w 0).length - 1 with hn0_eq
  set n1 := (w 1).length - 1 with hn1_eq
  set n2 := (w 2).length - 1 with hn2_eq
  set n3 := (w 3).length - 1 with hn3_eq
  have hn0 : 1 ≤ n0 := by omega
  have hn1 : 1 ≤ n1 := by omega
  have hn2 : 1 ≤ n2 := by omega
  have hn3 : 1 ≤ n3 := by omega
  have hW_len_n : W.length = n0 + n1 + n2 + n3 := hW_len
  have hW_step : ∀ (i : ℕ) (hi : i < W.length),
      (∀ (h : i < n0), W[i]'hi = (w 0)[i]'(by omega) ∧
        W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = (w 0)[i + 1]'(by omega)) ∧
      (∀ (h1 : n0 ≤ i) (h2 : i < n0 + n1), W[i]'hi = (w 1)[i - n0]'(by omega) ∧
        W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = (w 1)[i - n0 + 1]'(by omega)) ∧
      (∀ (h1 : n0 + n1 ≤ i) (h2 : i < n0 + n1 + n2), W[i]'hi = (w 2)[i - n0 - n1]'(by omega) ∧
        W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = (w 2)[i - n0 - n1 + 1]'(by omega)) ∧
      (∀ (h1 : n0 + n1 + n2 ≤ i), W[i]'hi = (w 3)[i - n0 - n1 - n2]'(by omega) ∧
        W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = (w 3)[i - n0 - n1 - n2 + 1]'(by omega)) := by
    have hd0_len : d0.length = n0 := List.length_dropLast
    have hd1_len : d1.length = n1 := List.length_dropLast
    have hd2_len : d2.length = n2 := List.length_dropLast
    have hd3_len : d3.length = n3 := List.length_dropLast
    have hget : ∀ (j : ℕ) (hj : j < W.length),
        (∀ (h : j < n0), W[j]'hj = (w 0)[j]'(by omega)) ∧
        (∀ (h1 : n0 ≤ j) (h2 : j < n0 + n1), W[j]'hj = (w 1)[j - n0]'(by omega)) ∧
        (∀ (h1 : n0 + n1 ≤ j) (h2 : j < n0 + n1 + n2), W[j]'hj = (w 2)[j - n0 - n1]'(by omega)) ∧
        (∀ (h1 : n0 + n1 + n2 ≤ j), W[j]'hj = (w 3)[j - n0 - n1 - n2]'(by omega)) := by
      intro j hj
      refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
      · simp only [W, List.getElem_append_left (show j < (d0 ++ d1 ++ d2).length by simp [hd0_len, hd1_len, hd2_len]; omega),
          List.getElem_append_left (show j < (d0 ++ d1).length by simp [hd0_len, hd1_len]; omega),
          List.getElem_append_left (show j < d0.length by omega), d0, List.getElem_dropLast]
      · simp only [W, List.getElem_append_left (show j < (d0 ++ d1 ++ d2).length by simp [hd0_len, hd1_len, hd2_len]; omega),
          List.getElem_append_left (show j < (d0 ++ d1).length by simp [hd0_len, hd1_len]; omega),
          List.getElem_append_right (show d0.length ≤ j by omega), hd0_len, d1, List.getElem_dropLast]
      · simp only [W, List.getElem_append_left (show j < (d0 ++ d1 ++ d2).length by simp [hd0_len, hd1_len, hd2_len]; omega),
          List.getElem_append_right (show (d0 ++ d1).length ≤ j by simp [hd0_len, hd1_len]; omega),
          List.length_append, hd0_len, hd1_len, d2, List.getElem_dropLast]
        congr 1; omega
      · simp only [W, List.getElem_append_right (show (d0 ++ d1 ++ d2).length ≤ j by simp [hd0_len, hd1_len, hd2_len]; omega),
          List.length_append, hd0_len, hd1_len, hd2_len, d3, List.getElem_dropLast]
        congr 1; omega
    intro i hi
    refine ⟨fun h => ⟨(hget i hi).1 h, ?_⟩, fun h1 h2 => ⟨(hget i hi).2.1 h1 h2, ?_⟩,
            fun h1 h2 => ⟨(hget i hi).2.2.1 h1 h2, ?_⟩, fun h1 => ⟨(hget i hi).2.2.2 h1, ?_⟩⟩
    · have hmod : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      by_cases hlt : i + 1 < n0
      · exact (hget (i + 1) (by omega)).1 hlt
      · have heq : i + 1 = n0 := by omega
        rw [(hget (i + 1) (by omega)).2.1 (by omega) (by omega)]
        simp only [heq, Nat.sub_self, hw_start 1]
        simpa [n0] using (hw_end 0).symm
    · have hmod : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      by_cases hlt : i + 1 < n0 + n1
      · convert (hget (i + 1) (by omega)).2.1 (by omega) hlt using 2; omega
      · have heq : i + 1 = n0 + n1 := by omega
        rw [(hget (i + 1) (by omega)).2.2.1 (by omega) (by omega)]
        have hz : i + 1 - n0 - n1 = 0 := by omega
        rw [show (w 2)[i + 1 - n0 - n1]'(by omega) = (w 2)[0]'(by omega) by congr 1]
        rw [hw_start 2]
        have hl : i - n0 + 1 = (w 1).length - 1 := by omega
        rw [show (w 1)[i - n0 + 1]'(by omega) = (w 1)[(w 1).length - 1]'(by omega) by congr 1]
        exact (hw_end 1).symm
    · have hmod : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      by_cases hlt : i + 1 < n0 + n1 + n2
      · convert (hget (i + 1) (by omega)).2.2.1 (by omega) hlt using 2; omega
      · have heq : i + 1 = n0 + n1 + n2 := by omega
        rw [(hget (i + 1) (by omega)).2.2.2 (by omega)]
        have hz : i + 1 - n0 - n1 - n2 = 0 := by omega
        rw [show (w 3)[i + 1 - n0 - n1 - n2]'(by omega) = (w 3)[0]'(by omega) by congr 1]
        rw [hw_start 3]
        have hl : i - n0 - n1 + 1 = (w 2).length - 1 := by omega
        rw [show (w 2)[i - n0 - n1 + 1]'(by omega) = (w 2)[(w 2).length - 1]'(by omega) by congr 1]
        exact (hw_end 2).symm
    · by_cases hlt : i + 1 < W.length
      · have hmod : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        convert (hget (i + 1) hlt).2.2.2 (by omega) using 2; omega
      · have hlast : i + 1 = W.length := by omega
        have hmod : (i + 1) % W.length = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod]
        rw [(hget 0 (by omega)).1 (by omega), hw_start 0]
        have hl : i - n0 - n1 - n2 + 1 = (w 3).length - 1 := by omega
        rw [show (w 3)[i - n0 - n1 - n2 + 1]'(by omega) = (w 3)[(w 3).length - 1]'(by omega) by congr 1]
        exact (hw_end 3).symm
  -- `W` is a closed vertex walk in `T.G`, avoids `x` on every edge, and has `windingSum = 2π`!
  have hW_adj : ∀ i : Fin W.length,
      T.G.Adj W[i.val] (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    have hs := hW_step i.val i.isLt
    by_cases h0 : i.val < n0
    · rw [(hs.1 h0).1, (hs.1 h0).2]; exact hw_walk 0 i.val (by omega)
    · by_cases h1 : i.val < n0 + n1
      · rw [(hs.2.1 (by omega) h1).1, (hs.2.1 (by omega) h1).2]; exact hw_walk 1 (i.val - n0) (by omega)
      · by_cases h2 : i.val < n0 + n1 + n2
        · rw [(hs.2.2.1 (by omega) h2).1, (hs.2.2.1 (by omega) h2).2]; exact hw_walk 2 (i.val - n0 - n1) (by omega)
        · rw [(hs.2.2.2 (by omega)).1, (hs.2.2.2 (by omega)).2]; exact hw_walk 3 (i.val - n0 - n1 - n2) (by omega)
  have hW_avoid : ∀ i : Fin W.length,
      x ∉ closedSeg (T.pos W[i.val]) (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i ⟨s, hs0, hs1, hxs⟩
    obtain ⟨q, hq⟩ := hW_mem W[i.val] (List.getElem_mem _)
    have hnorm_u := (hw_ann q _ hq).1
    have hedge : ‖T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - T.pos W[i.val]‖ ≤ T.dMax :=
      T.edge_norm_le_dMax (hW_adj i)
    have hsub : T.pos W[i.val] - x = -(s : ℂ) * (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - T.pos W[i.val]) := by
      have hx_eq : x = T.pos W[i.val] + (s : ℂ) * (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - T.pos W[i.val]) := by
        rw [hxs]; push_cast; ring
      linear_combination -hx_eq
    have hle : ‖T.pos W[i.val] - x‖ ≤ T.dMax := by
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [norm_nonneg (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - T.pos W[i.val])]
    linarith
  -- Compute `windingSum (W.map T.pos) x = 2 * Real.pi` by splitting into the 4 quarter-walks!
  have hW_wind : windingSum (W.map T.pos) x = 2 * Real.pi := by
    let g : Fin W.length → ℝ := fun i =>
      Complex.arg ((T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - x) / (T.pos W[i.val] - x))
    have hsum_split : windingSum (W.map T.pos) x =
        (∑ k : Fin n0, Complex.arg ((T.pos ((w 0)[k.val + 1]'(by omega)) - x) / (T.pos ((w 0)[k.val]'(by omega)) - x))) +
        (∑ k : Fin n1, Complex.arg ((T.pos ((w 1)[k.val + 1]'(by omega)) - x) / (T.pos ((w 1)[k.val]'(by omega)) - x))) +
        (∑ k : Fin n2, Complex.arg ((T.pos ((w 2)[k.val + 1]'(by omega)) - x) / (T.pos ((w 2)[k.val]'(by omega)) - x))) +
        (∑ k : Fin n3, Complex.arg ((T.pos ((w 3)[k.val + 1]'(by omega)) - x) / (T.pos ((w 3)[k.val]'(by omega)) - x))) := by
      have h0 : windingSum (W.map T.pos) x = ∑ i : Fin W.length, g i := by
        unfold windingSum
        refine Finset.sum_nbij (fun i : Fin (W.map T.pos).length => (⟨i.val, by simpa using i.isLt⟩ : Fin W.length)) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _; exact ⟨⟨i.val, by simpa using i.isLt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro i _; simp [g]
      rw [h0]
      let f : ℕ → ℝ := fun i => if h : i < W.length then g ⟨i, h⟩ else 0
      have hfin : ∑ i : Fin W.length, g i = ∑ i ∈ Finset.range W.length, f i := by
        have : ∑ i : Fin W.length, g i = ∑ i : Fin W.length, f i.val :=
          Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]
        rw [this, Fin.sum_univ_eq_sum_range]
      rw [hfin, hW_len, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
      have hS0 : ∑ k ∈ Finset.range n0, f k =
          ∑ k : Fin n0, Complex.arg ((T.pos ((w 0)[k.val + 1]'(by omega)) - x) / (T.pos ((w 0)[k.val]'(by omega)) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt := k.isLt
        simp only [f, dif_pos (show k.val < W.length by omega), g]
        rw [(hW_step k.val (by omega)).1 hlt |>.1, (hW_step k.val (by omega)).1 hlt |>.2]
      have hS1 : ∑ k ∈ Finset.range n1, f (n0 + k) =
          ∑ k : Fin n1, Complex.arg ((T.pos ((w 1)[k.val + 1]'(by omega)) - x) / (T.pos ((w 1)[k.val]'(by omega)) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt := k.isLt
        simp only [f, dif_pos (show n0 + k.val < W.length by omega), g]
        have hs := (hW_step (n0 + k.val) (by omega)).2.1 (by omega) (by omega)
        rw [hs.1, hs.2]; simp only [Nat.add_sub_cancel_left]
      have hS2 : ∑ k ∈ Finset.range n2, f (n0 + n1 + k) =
          ∑ k : Fin n2, Complex.arg ((T.pos ((w 2)[k.val + 1]'(by omega)) - x) / (T.pos ((w 2)[k.val]'(by omega)) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt := k.isLt
        simp only [f, dif_pos (show n0 + n1 + k.val < W.length by omega), g]
        have hs := (hW_step (n0 + n1 + k.val) (by omega)).2.2.1 (by omega) (by omega)
        rw [hs.1, hs.2]
        have hsub : n0 + n1 + k.val - n0 - n1 = k.val := by omega
        simp only [hsub]
      have hS3 : ∑ k ∈ Finset.range n3, f (n0 + n1 + n2 + k) =
          ∑ k : Fin n3, Complex.arg ((T.pos ((w 3)[k.val + 1]'(by omega)) - x) / (T.pos ((w 3)[k.val]'(by omega)) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt := k.isLt
        simp only [f, dif_pos (show n0 + n1 + n2 + k.val < W.length by omega), g]
        have hs := (hW_step (n0 + n1 + n2 + k.val) (by omega)).2.2.2 (by omega)
        rw [hs.1, hs.2]
        have hsub : n0 + n1 + n2 + k.val - n0 - n1 - n2 = k.val := by omega
        simp only [hsub]
      rw [hS0, hS1, hS2, hS3]
    have htel : ∀ q : Fin 4,
        ∑ k : Fin ((w q).length - 1),
          Complex.arg ((T.pos ((w q)[k.val + 1]'(by omega)) - x) / (T.pos ((w q)[k.val]'(by omega)) - x)) =
        Complex.arg (e q * (T.pos (T.triVerts (t_c (q + 1)) 0) - x)) -
        Complex.arg (e q * (T.pos (T.triVerts (t_c q) 0) - x)) := by
      intro q
      have h := walk_arg_telescope' (he_ne q) (pts := (w q).map T.pos) (by simp; exact hw_len q)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩; exact hw_half q v hv)
      simp only [List.length_map, List.getElem_map, hw_start q, hw_end q] at h
      rw [← h]
      refine Finset.sum_nbij (fun k : Fin ((w q).length - 1) => (⟨k.val, by simp⟩ : Fin ((List.map T.pos (w q)).length - 1))) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro k _; exact ⟨⟨k.val, by simpa using k.isLt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro k _; rfl
    rw [hsum_split]
    have ht0 := htel 0; have ht1 := htel 1; have ht2 := htel 2; have ht3 := htel 3
    simp only [Fin.reduceAdd] at ht0 ht1 ht2 ht3
    change _ = _ at ht0 ht1 ht2 ht3
    -- At each corner `v_q`, `e (q + 3) * (pos v_q - x) / (e q * (pos v_q - x)) = Complex.I`!
    have hcorner : ∀ q : Fin 4,
        Complex.arg (e (q + 3) * (T.pos (T.triVerts (t_c q) 0) - x)) -
        Complex.arg (e q * (T.pos (T.triVerts (t_c q) 0) - x)) = Real.pi / 2 := by
      intro q
      have hre1 : 0 < (e q * (T.pos (T.triVerts (t_c q) 0) - x)).re :=
        hw_half q _ (hw_start q ▸ List.getElem_mem (by have := hw_len q; omega))
      have hre2 : 0 < (e (q + 3) * (T.pos (T.triVerts (t_c q) 0) - x)).re := by
        have hq3 : (q + 3) + 1 = q := by fin_cases q <;> decide
        have hmem : T.triVerts (t_c q) 0 ∈ w (q + 3) := by
          have := hw_end (q + 3)
          rw [hq3] at this
          exact this ▸ List.getElem_mem (by have := hw_len (q + 3); omega)
        exact hw_half (q + 3) _ hmem
      have hrat : (e (q + 3) * (T.pos (T.triVerts (t_c q) 0) - x)) /
          (e q * (T.pos (T.triVerts (t_c q) 0) - x)) = Complex.I := by
        have hne_v : T.pos (T.triVerts (t_c q) 0) - x ≠ 0 := fun h => by simp [h] at hre1
        rw [mul_div_mul_right _ _ hne_v]
        rw [div_eq_iff (he_ne q)]
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [e, Fin.reduceAdd] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
      rw [← arg_div_eq_sub_of_pos_re hre1 hre2, hrat, Complex.arg_I]
    have h0 := hcorner 0; have h1 := hcorner 1; have h2 := hcorner 2; have h3 := hcorner 3
    simp only [Fin.reduceAdd] at h0 h1 h2 h3
    linarith [ht0, ht1, ht2, ht3]
  -- Extract a simple cycle `cyc₀` from `W` with nonzero winding around `x`!
  obtain ⟨cyc₀, hlen₀, hnodup₀, hsub₀, hadj₀, hwind₀⟩ :=
    extract_simple_cycle_nonzero_winding T x W.length W rfl hW_pos hW_adj hW_avoid
      (by rw [hW_wind]; linarith [Real.pi_pos])
  have hcyc₀ : T.IsSimplePrimalCycle cyc₀ := ⟨hlen₀, hnodup₀, hadj₀⟩
  -- Orient `cyc₀` to `IsLexMaxCCW`!
  obtain ⟨cyc, hcyc, hccw, hmem_eq, htrace_eq, hwind_eq⟩ := T.orient_lexMaxCCW hcyc₀
  have hcyc_ann : ∀ v ∈ cyc, R - T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ R + T.dMax := by
    intro v hv
    obtain ⟨q, hq⟩ := hW_mem v (hsub₀ v ((hmem_eq v).mp hv))
    exact hw_ann q v hq
  have hx_not_trace0 : x ∉ polyTrace (cyc₀.map T.pos) := by
    intro ⟨i, hi⟩
    simp only [List.length_map, List.getElem_map] at hi
    rcases hi with ⟨s, hs0, hs1, hxs⟩
    have hu := (hcyc_ann cyc₀[i.val] ((hmem_eq _).mpr (List.getElem_mem _))).1
    have hadji := hadj₀ ⟨i.val, by simpa using i.isLt⟩
    have hedge : ‖T.pos (cyc₀[(i.val + 1) % cyc₀.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc₀[i.val]‖ ≤ T.dMax :=
      T.edge_norm_le_dMax hadji
    have hsub : T.pos cyc₀[i.val] - x =
        -(s : ℂ) * (T.pos (cyc₀[(i.val + 1) % cyc₀.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc₀[i.val]) := by
      have hx_eq : x = T.pos cyc₀[i.val] + (s : ℂ) * (T.pos (cyc₀[(i.val + 1) % cyc₀.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc₀[i.val]) := by
        rw [hxs]; push_cast; ring
      linear_combination -hx_eq
    have hle : ‖T.pos cyc₀[i.val] - x‖ ≤ T.dMax := by
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [norm_nonneg (T.pos (cyc₀[(i.val + 1) % cyc₀.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc₀[i.val])]
    linarith
  have hx_wind : windingSum (cyc.map T.pos) x = 2 * Real.pi := by
    have hne : windingSum (cyc.map T.pos) x ≠ 0 := by
      rcases hwind_eq x hx_not_trace0 with h | h
      · rwa [h]
      · rw [h]; exact neg_ne_zero.mpr hwind₀
    rcases windingSum_eq_zero_or_two_pi hccw (htrace_eq ▸ hx_not_trace0) with h0 | h2
    · exact absurd h0 hne
    · exact h2
  exact ⟨cyc, hcyc, hccw, hcyc_ann, hx_wind⟩

set_option maxHeartbeats 800000 in
/-- **Coning a lex-max-CCW simple primal cycle `cyc` to an exterior vertex `v_∞`** produces a
`FiniteSphericalTriangulation` `T_sph` and a `PlanarPatch P` agreeing identically with `T` on
all interior faces `T.interiorFaces cyc`! -/
noncomputable def PeriodicTriangulation.coneCycleToSphere (T : PeriodicTriangulation)
    (cyc : List T.V) (hcyc : T.IsSimplePrimalCycle cyc) (hccw : IsLexMaxCCW (cyc.map T.pos)) :
    { data : Σ (T_sph : FiniteSphericalTriangulation), T_sph.PlanarPatch × (T_sph.V → Option T.V) //
      (∀ (v₁ v₂ : data.1.V) (u : T.V), data.2.2 v₁ = some u → data.2.2 v₂ = some u → v₁ = v₂) ∧
      (∀ (v : data.1.V) (u : T.V), data.2.2 v = some u → data.2.1.embed v = T.pos u) ∧
      (∀ t ∈ T.interiorFaces cyc,
        ∃ t' ∈ data.2.1.Fpl, ∀ j : Fin 3, data.2.2 (data.1.verts t' j) = some (T.triVerts t j)) ∧
      (∀ t' ∈ data.2.1.Fpl,
        ∃ t ∈ T.interiorFaces cyc, ∀ j : Fin 3, data.2.2 (data.1.verts t' j) = some (T.triVerts t j)) ∧
      (∃ v_inf : data.1.V,
        (∀ v : data.1.V, data.2.2 v = none ↔ v = v_inf) ∧
        (∀ u : T.V, u ∈ T.vertsOfFaces (T.interiorFaces cyc) ↔ ∃ v : data.1.V, data.2.2 v = some u) ∧
        (∀ (v₁ v₂ : data.1.V) (u₁ u₂ : T.V), data.2.2 v₁ = some u₁ → data.2.2 v₂ = some u₂ →
          (data.1.G.Adj v₁ v₂ ↔ s(u₁, u₂) ∈ T.edgesOfFaces (T.interiorFaces cyc))) ∧
        (∀ (v : data.1.V) (u : T.V), data.2.2 v = some u → (data.1.G.Adj v v_inf ↔ u ∈ cyc)) ∧
        (∀ t' : data.1.F, t' ∉ data.2.1.Fpl → ∃ j : Fin 3, data.1.verts t' j = v_inf)) } := by
  classical
  have hk : 3 ≤ cyc.length := hcyc.1
  set F_in := T.interiorFaces cyc
  set V_in := T.vertsOfFaces F_in
  set E_in := T.edgesOfFaces F_in
  have hbd := T.exact_boundary_interiorFaces hcyc hccw
  have hdisk := T.interiorFaces_disk_properties F_in.card cyc rfl hcyc hccw
  have hcyc_sub : ∀ v ∈ cyc, v ∈ V_in := T.cyc_subset_vertsOfFaces hcyc hccw
  let V_sph := Option {v : T.V // v ∈ V_in}
  let F_sph := {t : T.F // t ∈ F_in} ⊕ Fin cyc.length
  let G_sph : SimpleGraph V_sph :=
    { Adj := fun a b =>
        match a, b with
        | some u, some v => s(u.1, v.1) ∈ E_in
        | none, some v => v.1 ∈ cyc
        | some u, none => u.1 ∈ cyc
        | none, none => False
      symm := ⟨fun a b h => by
        cases a <;> cases b <;> simp_all [Sym2.eq_swap]⟩
      loopless := ⟨fun a h => by
        cases a with
        | none => exact h
        | some u =>
          obtain ⟨t, _, j, hj⟩ := (T.mem_edgesOfFaces_iff F_in _).mp h
          rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (T.tri_adj t (j + 1) (j + 2) (fin3_add1_ne_add2 j)).ne (h1.trans h2.symm)
          · exact (T.tri_adj t (j + 1) (j + 2) (fin3_add1_ne_add2 j)).ne (h1.trans h2.symm)⟩ }
  haveI : DecidableRel G_sph.Adj := fun a b => by
    cases a <;> cases b <;> dsimp [G_sph] <;> infer_instance
  -- Face vertices `verts_sph`
  let verts_sph : F_sph → Fin 3 → V_sph := fun f j =>
    match f with
    | Sum.inl t => some ⟨T.triVerts t.1 j, (T.mem_vertsOfFaces_iff F_in _).mpr ⟨t.1, t.2, j, rfl⟩⟩
    | Sum.inr i =>
      match j with
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some ⟨cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)),
          hcyc_sub _ (List.getElem_mem _)⟩
      | ⟨2, _⟩ => some ⟨cyc[i.val], hcyc_sub _ (List.getElem_mem _)⟩
  -- For each `i : Fin cyc.length`, its interior face-spoke `inSpoke i`!
  let inFace : Fin cyc.length → {t : T.F // t ∈ F_in} × Fin 3 := fun i =>
    let p := (T.edge_two_faces (hcyc.2.2 i)).choose
    (⟨p.1, (hbd.1 i).1⟩, p.2)
  -- Opposite spoke involution `opp_sph`!
  let opp_sph : F_sph × Fin 3 → F_sph × Fin 3 := fun ⟨f, j⟩ =>
    match f with
    | Sum.inl t =>
      if h : (T.oppFace (t.1, j)).1 ∈ F_in then
        (Sum.inl ⟨(T.oppFace (t.1, j)).1, h⟩, (T.oppFace (t.1, j)).2)
      else
        let i := ((hbd.2 t.1 t.2 j).mp h).choose
        (Sum.inr i, 0)
    | Sum.inr i =>
      match j with
      | ⟨0, _⟩ => (Sum.inl (inFace i).1, (inFace i).2)
      | ⟨1, _⟩ => (Sum.inr ⟨(i.val + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by omega)⟩, 2)
      | ⟨2, _⟩ => (Sum.inr ⟨(i.val + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩, 1)
  -- Helper lemmas for `inFace` and `opp_sph`!
  have hinFace_v1 : ∀ i : Fin cyc.length, T.triVerts (inFace i).1.1 ((inFace i).2 + 1) = cyc[i.val] :=
    fun i => (T.edge_two_faces (hcyc.2.2 i)).choose_spec.1.1
  have hinFace_v2 : ∀ i : Fin cyc.length,
      T.triVerts (inFace i).1.1 ((inFace i).2 + 2) = cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) :=
    fun i => (T.edge_two_faces (hcyc.2.2 i)).choose_spec.1.2
  have hinFace_out : ∀ i : Fin cyc.length, (T.oppFace ((inFace i).1.1, (inFace i).2)).1 ∉ F_in :=
    fun i => (hbd.1 i).2
  have hbd_idx_unique : ∀ (t : {t : T.F // t ∈ F_in}) (j : Fin 3)
      (h : (T.oppFace (t.1, j)).1 ∉ F_in) (i : Fin cyc.length),
      cyc[i.val] = T.triVerts t.1 (j + 1) →
      cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = T.triVerts t.1 (j + 2) →
      ((hbd.2 t.1 t.2 j).mp h).choose = i := by
    intro t j h i h1 _
    have hc1 := ((hbd.2 t.1 t.2 j).mp h).choose_spec.1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hcyc.2.1).mp (hc1.trans h1.symm))
  -- 1. `opp_sph_invol`
  have hopp_invol : ∀ d : F_sph × Fin 3, opp_sph (opp_sph d) = d := by
    rintro ⟨f, j⟩
    cases f with
    | inl t =>
      simp only [opp_sph]
      split_ifs with h
      · have hinv : T.oppFace (T.oppFace (t.1, j)) = (t.1, j) := T.oppFace_invol (t.1, j)
        have ht_in : (T.oppFace (T.oppFace (t.1, j))).1 ∈ F_in := by rw [hinv]; exact t.2
        have h1 : (T.oppFace (T.oppFace (t.1, j))).1 = t.1 := congrArg Prod.fst hinv
        have h2 : (T.oppFace (T.oppFace (t.1, j))).2 = j := congrArg Prod.snd hinv
        dsimp only
        simp only [Prod.mk.eta, dif_pos ht_in]
        exact Prod.ext (congrArg Sum.inl (Subtype.ext h1)) h2
      · set i := ((hbd.2 t.1 t.2 j).mp h).choose
        have hi1 : cyc[i.val] = T.triVerts t.1 (j + 1) := ((hbd.2 t.1 t.2 j).mp h).choose_spec.1
        have hi2 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = T.triVerts t.1 (j + 2) :=
          ((hbd.2 t.1 t.2 j).mp h).choose_spec.2
        have huniq := (T.edge_two_faces (hcyc.2.2 i)).choose_spec.2 (t.1, j) ⟨hi1.symm, hi2.symm⟩
        have h1 : (inFace i).1 = t := Subtype.ext (congrArg Prod.fst huniq).symm
        have h2 : (inFace i).2 = j := (congrArg Prod.snd huniq).symm
        exact Prod.ext (congrArg Sum.inl h1) h2
    | inr i =>
      rcases fin3_cases j with rfl | rfl | rfl
      · simp only [opp_sph, dif_neg (hinFace_out i)]
        have hi_eq := hbd_idx_unique (inFace i).1 (inFace i).2 (hinFace_out i) i
          (hinFace_v1 i).symm (hinFace_v2 i).symm
        simp only [hi_eq]
      · simp only [opp_sph]
        have hmod : ((i.val + cyc.length - 1) % cyc.length + 1) % cyc.length = i.val := by
          rw [Nat.mod_add_mod, show i.val + cyc.length - 1 + 1 = i.val + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        exact Prod.ext (congrArg Sum.inr (Fin.ext hmod)) rfl
      · simp only [opp_sph]
        have hmod : ((i.val + 1) % cyc.length + cyc.length - 1) % cyc.length = i.val := by
          have hi := i.isLt
          by_cases hlast : i.val + 1 = cyc.length
          · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have hlt : i.val + 1 < cyc.length := by omega
            rw [Nat.mod_eq_of_lt hlt,
              show i.val + 1 + cyc.length - 1 = i.val + cyc.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        exact Prod.ext (congrArg Sum.inr (Fin.ext hmod)) rfl
  -- 2. `opp_sph_ne_face`
  have hopp_ne : ∀ d : F_sph × Fin 3, (opp_sph d).1 ≠ d.1 := by
    rintro ⟨f, j⟩
    cases f with
    | inl t =>
      simp only [opp_sph]
      split_ifs with h
      · intro heq
        have := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => t.1) heq
        exact T.oppFace_ne_face t.1 j this
      · simp
    | inr i =>
      rcases fin3_cases j with rfl | rfl | rfl
      · simp [opp_sph]
      · intro heq
        have hval : (i.val + cyc.length - 1) % cyc.length = i.val := congrArg Fin.val (Sum.inr.inj heq)
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [show i.val + cyc.length - 1 = cyc.length + (i.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · intro heq
        have hval : (i.val + 1) % cyc.length = i.val := congrArg Fin.val (Sum.inr.inj heq)
        have hi := i.isLt
        by_cases hlast : i.val + 1 = cyc.length
        · rw [hlast, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  -- 3. `opp_sph_verts_1` and `opp_sph_verts_2`
  have hopp_v12 : ∀ (f : F_sph) (j : Fin 3),
      verts_sph (opp_sph (f, j)).1 ((opp_sph (f, j)).2 + 1) = verts_sph f (j + 2) ∧
      verts_sph (opp_sph (f, j)).1 ((opp_sph (f, j)).2 + 2) = verts_sph f (j + 1) := by
    intro f j
    cases f with
    | inl t =>
      simp only [opp_sph]
      split_ifs with h
      · exact ⟨by simp [verts_sph, T.oppFace_verts_1 t.1 j],
               by simp [verts_sph, T.oppFace_verts_2 t.1 j]⟩
      · set i := ((hbd.2 t.1 t.2 j).mp h).choose
        have hi1 : cyc[i.val] = T.triVerts t.1 (j + 1) := ((hbd.2 t.1 t.2 j).mp h).choose_spec.1
        have hi2 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = T.triVerts t.1 (j + 2) :=
          ((hbd.2 t.1 t.2 j).mp h).choose_spec.2
        exact ⟨by simp [verts_sph, hi2], by simp [verts_sph, hi1]⟩
    | inr i =>
      rcases fin3_cases j with rfl | rfl | rfl
      · exact ⟨by simp [verts_sph, opp_sph, hinFace_v1 i],
               by simp [verts_sph, opp_sph, hinFace_v2 i]⟩
      · have hmod : ((i.val + cyc.length - 1) % cyc.length + 1) % cyc.length = i.val := by
          rw [Nat.mod_add_mod, show i.val + cyc.length - 1 + 1 = i.val + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        exact ⟨by simp [verts_sph, opp_sph],
               by simp [verts_sph, opp_sph, hmod]⟩
      · exact ⟨by simp [verts_sph, opp_sph],
               by simp [verts_sph, opp_sph]⟩
  -- 4. `verts_sph_injective` and `verts_sph_adj`
  have hverts_inj : ∀ f : F_sph, Function.Injective (verts_sph f) := by
    intro f a b hab
    cases f with
    | inl t =>
      have hv : T.triVerts t.1 a = T.triVerts t.1 b := by
        simpa [verts_sph] using congrArg (Option.map Subtype.val) hab
      exact T.triVerts_injective t.1 hv
    | inr i =>
      have hopt := congrArg (Option.map Subtype.val) hab
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
      · rfl
      · simp [verts_sph] at hopt
      · simp [verts_sph] at hopt
      · simp [verts_sph] at hopt
      · rfl
      · simp only [verts_sph, Option.map_some, Option.some.injEq] at hopt
        have heq := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hopt
        have hi := i.isLt
        by_cases hlast : i.val + 1 = cyc.length
        · rw [hlast, Nat.mod_self] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
      · simp [verts_sph] at hopt
      · simp only [verts_sph, Option.map_some, Option.some.injEq] at hopt
        have heq := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hopt.symm
        have hi := i.isLt
        by_cases hlast : i.val + 1 = cyc.length
        · rw [hlast, Nat.mod_self] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rfl
  have hverts_adj : ∀ (f : F_sph) (a b : Fin 3), a ≠ b → G_sph.Adj (verts_sph f a) (verts_sph f b) := by
    intro f a b hab
    cases f with
    | inl t =>
      simp only [verts_sph, G_sph]
      refine (T.mem_edgesOfFaces_iff F_in _).mpr ⟨t.1, t.2, ?_⟩
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact ⟨2, by simp [Fin.reduceAdd]⟩
      · exact ⟨1, by simp [Fin.reduceAdd, Sym2.eq_swap]⟩
      · exact ⟨2, by simp [Fin.reduceAdd, Sym2.eq_swap]⟩
      · exact absurd rfl hab
      · exact ⟨0, by simp [Fin.reduceAdd]⟩
      · exact ⟨1, by simp [Fin.reduceAdd]⟩
      · exact ⟨0, by simp [Fin.reduceAdd, Sym2.eq_swap]⟩
      · exact absurd rfl hab
    | inr i =>
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
      · exact absurd rfl hab
      · simp only [verts_sph, G_sph]; exact List.getElem_mem _
      · simp only [verts_sph, G_sph]; exact List.getElem_mem _
      · simp only [verts_sph, G_sph]; exact List.getElem_mem _
      · exact absurd rfl hab
      · simp only [verts_sph, G_sph]
        refine (T.mem_edgesOfFaces_iff F_in _).mpr ⟨(inFace i).1.1, (inFace i).1.2, (inFace i).2, ?_⟩
        rw [hinFace_v1 i, hinFace_v2 i, Sym2.eq_swap]
      · simp only [verts_sph, G_sph]; exact List.getElem_mem _
      · simp only [verts_sph, G_sph]
        refine (T.mem_edgesOfFaces_iff F_in _).mpr ⟨(inFace i).1.1, (inFace i).1.2, (inFace i).2, ?_⟩
        rw [hinFace_v1 i, hinFace_v2 i]
      · exact absurd rfl hab
  -- 5. `spoke_injective`
  have hspoke_inj : ∀ f : F_sph, Function.Injective (fun j : Fin 3 => (opp_sph (f, j)).1) := by
    intro f j₁ j₂ heq
    dsimp only at heq
    cases f with
    | inl t =>
      simp only [opp_sph] at heq
      by_cases h1 : (T.oppFace (t.1, j₁)).1 ∈ F_in <;> by_cases h2 : (T.oppFace (t.1, j₂)).1 ∈ F_in
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hf : (T.oppFace (t.1, j₁)).1 = (T.oppFace (t.1, j₂)).1 :=
          congrArg Subtype.val (Sum.inl.inj heq)
        exact T.oppFace_spoke_injective t.1 hf
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact absurd heq (by simp)
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact absurd heq (by simp)
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hi : ((hbd.2 t.1 t.2 j₁).mp h1).choose = ((hbd.2 t.1 t.2 j₂).mp h2).choose :=
          Sum.inr.inj heq
        have hv1 : T.triVerts t.1 (j₁ + 1) = T.triVerts t.1 (j₂ + 1) := by
          rw [← ((hbd.2 t.1 t.2 j₁).mp h1).choose_spec.1, hi, ((hbd.2 t.1 t.2 j₂).mp h2).choose_spec.1]
        have hj_eq := T.triVerts_injective t.1 hv1
        rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl <;>
          first | rfl | exact absurd hj_eq (by decide)
    | inr i =>
      rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl
      · rfl
      · simp [opp_sph] at heq
      · simp [opp_sph] at heq
      · simp [opp_sph] at heq
      · rfl
      · simp only [opp_sph] at heq
        have hval : (i.val + cyc.length - 1) % cyc.length = (i.val + 1) % cyc.length :=
          congrArg Fin.val (Sum.inr.inj heq)
        have hi := i.isLt
        have h2 : (i.val + 2) % cyc.length = i.val := by
          calc (i.val + 2) % cyc.length = ((i.val + 1) + 1) % cyc.length := by congr 1
            _ = ((i.val + 1) % cyc.length + 1) % cyc.length := (Nat.mod_add_mod _ _ _).symm
            _ = ((i.val + cyc.length - 1) % cyc.length + 1) % cyc.length := by rw [← hval]
            _ = (i.val + cyc.length - 1 + 1) % cyc.length := Nat.mod_add_mod _ _ _
            _ = i.val := by
                rw [show i.val + cyc.length - 1 + 1 = i.val + cyc.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        by_cases hlt : i.val + 2 < cyc.length
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      · simp [opp_sph] at heq
      · simp only [opp_sph] at heq
        have hval : (i.val + 1) % cyc.length = (i.val + cyc.length - 1) % cyc.length :=
          congrArg Fin.val (Sum.inr.inj heq)
        have hi := i.isLt
        have h2 : (i.val + 2) % cyc.length = i.val := by
          calc (i.val + 2) % cyc.length = ((i.val + 1) + 1) % cyc.length := by congr 1
            _ = ((i.val + 1) % cyc.length + 1) % cyc.length := (Nat.mod_add_mod _ _ _).symm
            _ = ((i.val + cyc.length - 1) % cyc.length + 1) % cyc.length := by rw [hval]
            _ = (i.val + cyc.length - 1 + 1) % cyc.length := Nat.mod_add_mod _ _ _
            _ = i.val := by
                rw [show i.val + cyc.length - 1 + 1 = i.val + cyc.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        by_cases hlt : i.val + 2 < cyc.length
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rfl
  -- 6. `edge_covered` and `oriented_edge_unique`
  have hedge_cov : ∀ {u v : V_sph}, G_sph.Adj u v →
      ∃ (f : F_sph) (j : Fin 3), verts_sph f (j + 1) = u ∧ verts_sph f (j + 2) = v := by
    intro u v hadj
    cases u with
    | none =>
      cases v with
      | none => exact False.elim hadj
      | some v =>
        obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hadj
        -- `verts_sph (Sum.inr ⟨(i + k - 1) % k⟩) (2 + 1 = 0) = none`, `(2 + 2 = 1) = cyc[i]`!
        let i' : Fin cyc.length := ⟨(i + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
        refine ⟨Sum.inr i', 2, rfl, ?_⟩
        have hmod : (i'.val + 1) % cyc.length = i := by
          simp only [i']
          rw [Nat.mod_add_mod, show i + cyc.length - 1 + 1 = i + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        simp [verts_sph, hmod, hvi]
    | some u =>
      cases v with
      | none =>
        obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hadj
        refine ⟨Sum.inr ⟨i, hi⟩, 1, ?_, rfl⟩
        simp [verts_sph, hui]
      | some v =>
        obtain ⟨t, ht, j, hj⟩ := (T.mem_edgesOfFaces_iff F_in _).mp hadj
        rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Sum.inl ⟨t, ht⟩, j, by simp [verts_sph, h1], by simp [verts_sph, h2]⟩
        · by_cases hopp : (T.oppFace (t, j)).1 ∈ F_in
          · refine ⟨Sum.inl ⟨(T.oppFace (t, j)).1, hopp⟩, (T.oppFace (t, j)).2, ?_, ?_⟩
            · simp [verts_sph, T.oppFace_verts_1 t j, h2]
            · simp [verts_sph, T.oppFace_verts_2 t j, h1]
          · obtain ⟨i, hi1, hi2⟩ := (hbd.2 t ht j).mp hopp
            refine ⟨Sum.inr i, 0, ?_, ?_⟩
            · simp [verts_sph, hi2, h2]
            · simp [verts_sph, hi1, h1]
  have horient_uniq : ∀ {f₁ f₂ : F_sph} {j₁ j₂ : Fin 3},
      verts_sph f₁ (j₁ + 1) = verts_sph f₂ (j₂ + 1) →
      verts_sph f₁ (j₁ + 2) = verts_sph f₂ (j₂ + 2) →
      f₁ = f₂ ∧ j₁ = j₂ := by
    intro f₁ f₂ j₁ j₂ h1 h2
    have hm1 := congrArg (Option.map Subtype.val) h1
    have hm2 := congrArg (Option.map Subtype.val) h2
    cases f₁ with
    | inl t₁ =>
      cases f₂ with
      | inl t₂ =>
        simp only [verts_sph, Option.map_some, Option.some.injEq] at hm1 hm2
        have hadj := T.tri_adj t₁.1 (j₁ + 1) (j₁ + 2) (fin3_add1_ne_add2 j₁)
        have hu1 := (T.edge_two_faces hadj).choose_spec.2 (t₁.1, j₁) ⟨rfl, rfl⟩
        have hu2 := (T.edge_two_faces hadj).choose_spec.2 (t₂.1, j₂) ⟨hm1.symm, hm2.symm⟩
        have heq := hu1.trans hu2.symm
        exact ⟨congrArg Sum.inl (Subtype.ext (congrArg Prod.fst heq)), congrArg Prod.snd heq⟩
      | inr i₂ =>
        rcases fin3_cases j₂ with rfl | rfl | rfl
        · simp only [verts_sph, Fin.reduceAdd, Option.map_some, Option.some.injEq] at hm1 hm2
          have hchoose : T.oppFace (t₁.1, j₁) = ((inFace i₂).1.1, (inFace i₂).2) := by
            refine ((T.edge_two_faces (T.tri_adj t₁.1 (j₁ + 2) (j₁ + 1) (fin3_add2_ne_add1 j₁))).choose_spec.2
              ((inFace i₂).1.1, (inFace i₂).2) ⟨?_, ?_⟩).symm
            · rw [hinFace_v1 i₂, ← hm2]
            · rw [hinFace_v2 i₂, ← hm1]
          have hinv : T.oppFace ((inFace i₂).1.1, (inFace i₂).2) = (t₁.1, j₁) := by
            rw [← hchoose, T.oppFace_invol]
          exact False.elim (hinFace_out i₂ (by rw [hinv]; exact t₁.2))
        · simp [verts_sph] at hm2
        · simp [verts_sph] at hm1
    | inr i₁ =>
      cases f₂ with
      | inl t₂ =>
        rcases fin3_cases j₁ with rfl | rfl | rfl
        · simp only [verts_sph, Fin.reduceAdd, Option.map_some, Option.some.injEq] at hm1 hm2
          have hchoose : T.oppFace (t₂.1, j₂) = ((inFace i₁).1.1, (inFace i₁).2) := by
            refine ((T.edge_two_faces (T.tri_adj t₂.1 (j₂ + 2) (j₂ + 1) (fin3_add2_ne_add1 j₂))).choose_spec.2
              ((inFace i₁).1.1, (inFace i₁).2) ⟨?_, ?_⟩).symm
            · rw [hinFace_v1 i₁, hm2]
            · rw [hinFace_v2 i₁, hm1]
          have hinv : T.oppFace ((inFace i₁).1.1, (inFace i₁).2) = (t₂.1, j₂) := by
            rw [← hchoose, T.oppFace_invol]
          exact False.elim (hinFace_out i₁ (by rw [hinv]; exact t₂.2))
        · simp [verts_sph] at hm2
        · simp [verts_sph] at hm1
      | inr i₂ =>
        rcases fin3_cases j₁ with rfl | rfl | rfl <;> rcases fin3_cases j₂ with rfl | rfl | rfl
        · simp only [verts_sph, Fin.reduceAdd, Option.map_some, Option.some.injEq] at hm2
          exact ⟨congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hcyc.2.1).mp hm2)), rfl⟩
        · simp [verts_sph] at hm2
        · simp [verts_sph] at hm1
        · simp [verts_sph] at hm2
        · simp only [verts_sph, Fin.reduceAdd, Option.map_some, Option.some.injEq] at hm1
          exact ⟨congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hcyc.2.1).mp hm1)), rfl⟩
        · simp [verts_sph] at hm1
        · simp [verts_sph] at hm1
        · simp [verts_sph] at hm1
        · simp only [verts_sph, Fin.reduceAdd, Option.map_some, Option.some.injEq] at hm2
          have hmod := (List.Nodup.getElem_inj_iff hcyc.2.1).mp hm2
          have hi1 := i₁.isLt; have hi2 := i₂.isLt
          have heq : i₁.val = i₂.val := by
            by_cases h1l : i₁.val + 1 = cyc.length <;> by_cases h2l : i₂.val + 1 = cyc.length
            · omega
            · rw [h1l, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [h2l, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          exact ⟨congrArg Sum.inr (Fin.ext heq), rfl⟩
  -- 7. `dual_connected`
  haveI : Nonempty V_sph := ⟨none⟩
  haveI : Nonempty F_sph := ⟨Sum.inr ⟨0, by omega⟩⟩
  have hdual_conn :
      (SimpleGraph.fromRel (fun t u : F_sph => ∃ j : Fin 3, (opp_sph (t, j)).1 = u)).Connected := by
    let D := SimpleGraph.fromRel (fun t u : F_sph => ∃ j : Fin 3, (opp_sph (t, j)).1 = u)
    have hlift : ∀ a b : {t : T.F // t ∈ F_in}, (T.dualGraphOn F_in).Reachable a b →
        D.Reachable (Sum.inl a) (Sum.inl b) := by
      intro a b hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z hstep _ ih_r =>
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih_r
        refine ⟨by intro h; exact hstep.1 (Sum.inl.inj h), ?_⟩
        rcases hstep.2 with ⟨j, hj⟩ | ⟨j, hj⟩
        · left; refine ⟨j, ?_⟩
          simp only [opp_sph, dif_pos (hj ▸ v.2)]
          exact congrArg Sum.inl (Subtype.ext hj)
        · right; refine ⟨j, ?_⟩
          simp only [opp_sph, dif_pos (hj ▸ u.2)]
          exact congrArg Sum.inl (Subtype.ext hj)
    let f0 : F_sph := Sum.inl (inFace ⟨0, by omega⟩).1
    have hto_f0 : ∀ f : F_sph, D.Reachable f f0 := by
      intro f
      cases f with
      | inl t => exact hlift t (inFace ⟨0, by omega⟩).1 (hdisk.2.preconnected t (inFace ⟨0, by omega⟩).1)
      | inr i =>
        have hstep : D.Adj (Sum.inr i) (Sum.inl (inFace i).1) :=
          ⟨by simp, Or.inl ⟨0, rfl⟩⟩
        exact hstep.reachable.trans (hlift (inFace i).1 (inFace ⟨0, by omega⟩).1
          (hdisk.2.preconnected (inFace i).1 (inFace ⟨0, by omega⟩).1))
    exact SimpleGraph.Connected.mk fun a b => (hto_f0 a).trans (hto_f0 b).symm
  -- 8. `connectedG`
  have hG_conn : G_sph.Connected := by
    have hto_none : ∀ v : V_sph, G_sph.Reachable v none := by
      intro v
      cases v with
      | none => exact SimpleGraph.Reachable.refl none
      | some u =>
        obtain ⟨t, ht, j, hu_val⟩ := (T.mem_vertsOfFaces_iff F_in u.1).mp u.2
        have hu_eq : (some u : V_sph) =
            some ⟨T.triVerts t j, (T.mem_vertsOfFaces_iff F_in _).mpr ⟨t, ht, j, rfl⟩⟩ :=
          congrArg some (Subtype.ext hu_val.symm)
        rw [hu_eq]
        -- Walk along `T.dualGraphOn F_in` from `t` to `(inFace 0).1`, where every step shares a vertex!
        have hface_reach : ∀ a b : {t : T.F // t ∈ F_in}, (T.dualGraphOn F_in).Reachable a b →
            ∀ (ja jb : Fin 3),
              G_sph.Reachable
                (some ⟨T.triVerts a.1 ja, (T.mem_vertsOfFaces_iff F_in _).mpr ⟨a.1, a.2, ja, rfl⟩⟩)
                (some ⟨T.triVerts b.1 jb, (T.mem_vertsOfFaces_iff F_in _).mpr ⟨b.1, b.2, jb, rfl⟩⟩) := by
          intro a b hr
          obtain ⟨p⟩ := hr
          induction p with
          | nil =>
            rename_i x
            intro ja jb
            by_cases h : ja = jb
            · subst h; exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (hverts_adj (Sum.inl x) ja jb h)
          | @cons x y z hstep _ ih_r =>
            intro ja jb
            rcases hstep.2 with ⟨jx, hjx⟩ | ⟨jy, hjy⟩
            · have hshared : T.triVerts x.1 (jx + 2) = T.triVerts y.1 ((T.oppFace (x.1, jx)).2 + 1) := by
                have := (T.oppFace_verts_1 x.1 jx).symm; rwa [hjx] at this
              have h1 : G_sph.Reachable
                  (some ⟨T.triVerts x.1 ja, (T.mem_vertsOfFaces_iff F_in _).mpr ⟨x.1, x.2, ja, rfl⟩⟩)
                  (some ⟨T.triVerts x.1 (jx + 2), (T.mem_vertsOfFaces_iff F_in _).mpr ⟨x.1, x.2, jx + 2, rfl⟩⟩) := by
                by_cases h : ja = jx + 2
                · subst h; exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (hverts_adj (Sum.inl x) ja (jx + 2) h)
              have heqv : (some ⟨T.triVerts x.1 (jx + 2), (T.mem_vertsOfFaces_iff F_in _).mpr ⟨x.1, x.2, jx + 2, rfl⟩⟩ : V_sph) =
                  some ⟨T.triVerts y.1 ((T.oppFace (x.1, jx)).2 + 1),
                    (T.mem_vertsOfFaces_iff F_in _).mpr ⟨y.1, y.2, (T.oppFace (x.1, jx)).2 + 1, rfl⟩⟩ := by
                congr 1; exact Subtype.ext hshared
              exact h1.trans (heqv ▸ ih_r _ jb)
            · have hshared : T.triVerts y.1 (jy + 2) = T.triVerts x.1 ((T.oppFace (y.1, jy)).2 + 1) := by
                have := (T.oppFace_verts_1 y.1 jy).symm; rwa [hjy] at this
              have h1 : G_sph.Reachable
                  (some ⟨T.triVerts x.1 ja, (T.mem_vertsOfFaces_iff F_in _).mpr ⟨x.1, x.2, ja, rfl⟩⟩)
                  (some ⟨T.triVerts x.1 ((T.oppFace (y.1, jy)).2 + 1),
                    (T.mem_vertsOfFaces_iff F_in _).mpr ⟨x.1, x.2, (T.oppFace (y.1, jy)).2 + 1, rfl⟩⟩) := by
                by_cases h : ja = (T.oppFace (y.1, jy)).2 + 1
                · subst h; exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (hverts_adj (Sum.inl x) ja _ h)
              have heqv : (some ⟨T.triVerts x.1 ((T.oppFace (y.1, jy)).2 + 1),
                    (T.mem_vertsOfFaces_iff F_in _).mpr ⟨x.1, x.2, (T.oppFace (y.1, jy)).2 + 1, rfl⟩⟩ : V_sph) =
                  some ⟨T.triVerts y.1 (jy + 2), (T.mem_vertsOfFaces_iff F_in _).mpr ⟨y.1, y.2, jy + 2, rfl⟩⟩ := by
                congr 1; exact Subtype.ext hshared.symm
              exact h1.trans (heqv ▸ ih_r (jy + 2) jb)
        have hstep_in := hface_reach ⟨t, ht⟩ (inFace ⟨0, by omega⟩).1
          (hdisk.2.preconnected ⟨t, ht⟩ (inFace ⟨0, by omega⟩).1) j ((inFace ⟨0, by omega⟩).2 + 1)
        have hadj_none : G_sph.Adj
            (some ⟨T.triVerts (inFace ⟨0, by omega⟩).1.1 ((inFace ⟨0, by omega⟩).2 + 1),
              (T.mem_vertsOfFaces_iff F_in _).mpr ⟨(inFace ⟨0, by omega⟩).1.1, (inFace ⟨0, by omega⟩).1.2,
                (inFace ⟨0, by omega⟩).2 + 1, rfl⟩⟩) none := by
          simp only [G_sph, hinFace_v1 ⟨0, by omega⟩]
          exact List.getElem_mem _
        exact hstep_in.trans hadj_none.reachable
    exact SimpleGraph.Connected.mk fun a b => (hto_none a).trans (hto_none b).symm
  -- 9. `euler_sphere`: `|V_sph| + |F_sph| = |E_sph| + 2`!
  have hE_card : G_sph.edgeFinset.card = E_in.card + cyc.length := by
    let E_int : Finset (Sym2 V_sph) := G_sph.edgeFinset.filter fun e => none ∉ e
    let E_ext : Finset (Sym2 V_sph) := G_sph.edgeFinset.filter fun e => none ∈ e
    have hsplit : E_ext.card + E_int.card = G_sph.edgeFinset.card :=
      Finset.card_filter_add_card_filter_not (fun e => none ∈ e)
    have hEext_card : E_ext.card = cyc.length := by
      have hbij : E_ext = Finset.univ.image (fun i : Fin cyc.length =>
          s((none : V_sph), some ⟨cyc[i.val], hcyc_sub _ (List.getElem_mem _)⟩)) := by
        ext e
        simp only [E_ext, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image,
          Finset.mem_univ, true_and]
        induction e using Sym2.ind with
        | _ a b =>
          constructor
          · rintro ⟨hab, hnone⟩
            rcases Sym2.mem_iff.mp hnone with rfl | rfl
            · cases b with
              | none => exact False.elim hab
              | some v =>
                obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hab
                exact ⟨⟨i, hi⟩, by simp [hvi]⟩
            · cases a with
              | none => exact False.elim hab
              | some u =>
                obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hab
                exact ⟨⟨i, hi⟩, by simp [hui, Sym2.eq_swap]⟩
          · rintro ⟨i, heq⟩
            rw [← heq]
            exact ⟨by simp [G_sph], by simp⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        rcases Sym2.eq_iff.mp hij with ⟨_, h⟩ | ⟨h, _⟩
        · have hv : cyc[i.val] = cyc[j.val] := by simpa using congrArg (Option.map Subtype.val) h
          exact Fin.ext ((List.Nodup.getElem_inj_iff hcyc.2.1).mp hv)
        · simp at h
    have hEint_card : E_int.card = E_in.card := by
      refine Finset.card_bij (fun e he => Sym2.map (fun x : V_sph => match x with
          | some u => u.1 | none => cyc[0]'(by omega)) e) ?_ ?_ ?_
      · intro e he
        simp only [E_int, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          cases a with
          | none => exact absurd (Sym2.mem_mk_left _ _) he.2
          | some u =>
            cases b with
            | none => exact absurd (Sym2.mem_mk_right _ _) he.2
            | some v => exact he.1
      · intro e₁ he₁ e₂ he₂ hmap
        simp only [E_int, Finset.mem_filter] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            cases a₁ with
            | none => exact absurd (Sym2.mem_mk_left _ _) he₁.2
            | some u₁ =>
              cases b₁ with
              | none => exact absurd (Sym2.mem_mk_right _ _) he₁.2
              | some v₁ =>
                cases a₂ with
                | none => exact absurd (Sym2.mem_mk_left _ _) he₂.2
                | some u₂ =>
                  cases b₂ with
                  | none => exact absurd (Sym2.mem_mk_right _ _) he₂.2
                  | some v₂ =>
                    change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at hmap
                    rw [Sym2.eq_iff] at hmap ⊢
                    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Or.inl ⟨congrArg some (Subtype.ext h1), congrArg some (Subtype.ext h2)⟩
                    · exact Or.inr ⟨congrArg some (Subtype.ext h1), congrArg some (Subtype.ext h2)⟩
      · intro e he
        obtain ⟨t, ht, j, rfl⟩ := (T.mem_edgesOfFaces_iff F_in e).mp he
        let u : {v : T.V // v ∈ V_in} := ⟨T.triVerts t (j + 1), (T.mem_vertsOfFaces_iff F_in _).mpr ⟨t, ht, j + 1, rfl⟩⟩
        let v : {v : T.V // v ∈ V_in} := ⟨T.triVerts t (j + 2), (T.mem_vertsOfFaces_iff F_in _).mpr ⟨t, ht, j + 2, rfl⟩⟩
        refine ⟨s(some u, some v), ?_, by simp [u, v]⟩
        simp only [E_int, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, not_or]
        exact ⟨he, by simp, by simp⟩
    omega
  have heuler : Fintype.card V_sph + Fintype.card F_sph = G_sph.edgeFinset.card + 2 := by
    have hV : Fintype.card V_sph = V_in.card + 1 := by simp [V_sph]
    have hF : Fintype.card F_sph = F_in.card + cyc.length := by simp [F_sph]
    have hd : V_in.card + F_in.card = E_in.card + 1 := hdisk.1
    omega
  haveI : Nonempty V_sph := ⟨none⟩
  haveI : Nonempty F_sph := ⟨Sum.inr ⟨0, by omega⟩⟩
  let T_sph : FiniteSphericalTriangulation :=
    { V := V_sph
      G := G_sph
      connectedG := hG_conn
      F := F_sph
      verts := verts_sph
      verts_injective := hverts_inj
      verts_adj := hverts_adj
      oppSpoke := opp_sph
      oppSpoke_invol := hopp_invol
      oppSpoke_ne_face := hopp_ne
      oppSpoke_verts_1 := fun f j => (hopp_v12 f j).1
      oppSpoke_verts_2 := fun f j => (hopp_v12 f j).2
      spoke_injective := hspoke_inj
      edge_covered := hedge_cov
      oriented_edge_unique := horient_uniq
      dual_connected := hdual_conn
      euler_sphere := heuler }
  let P_patch : T_sph.PlanarPatch :=
    { Fpl := Finset.univ.filter fun (f : F_sph) => f.isLeft
      embed := fun (v : V_sph) => match v with | some u => T.pos u.1 | none => 0
      pos_area := fun f hf => by
        cases f with
        | inl t => exact T.tri_pos_area t.1
        | inr i => simp at hf }
  let ιV : T_sph.V → Option T.V := Option.map Subtype.val
  refine ⟨⟨T_sph, P_patch, ιV⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ u h1 h2
    cases v₁ <;> cases v₂ <;> simp [ιV] at h1 h2
    exact congrArg some (Subtype.ext (h1.trans h2.symm))
  · intro v u hv
    cases v with
    | none => simp [ιV] at hv
    | some w => simp [ιV] at hv; subst hv; rfl
  · intro t ht
    refine ⟨Sum.inl ⟨t, ht⟩, by simp [P_patch], fun j => rfl⟩
  · intro t' ht'
    cases t' with
    | inl t => exact ⟨t.1, t.2, fun _ => rfl⟩
    | inr i => simp [P_patch] at ht'
  · refine ⟨none, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; cases v <;> simp [ιV]
    · intro u
      constructor
      · intro hu; exact ⟨some ⟨u, hu⟩, rfl⟩
      · rintro ⟨v, hv⟩
        cases v with
        | none => simp [ιV] at hv
        | some w => simp [ιV] at hv; exact hv ▸ w.2
    · intro v₁ v₂ u₁ u₂ h1 h2
      cases v₁ <;> cases v₂ <;> simp [ιV] at h1 h2
      subst h1 h2; rfl
    · intro v u hv
      cases v with
      | none => simp [ιV] at hv
      | some w => simp [ιV] at hv; subst hv; rfl
    · intro t' ht'
      cases t' with
      | inl t => simp [P_patch] at ht'
      | inr i => exact ⟨0, rfl⟩

/-- **Lemma 2.10 (`lem:spherical-completion`)**
Unconditional proof of `SphericalCompletionStatement T` for every `PeriodicTriangulation T`! -/
theorem spherical_completion (T : PeriodicTriangulation) :
    ∀ (x : ℂ) (R : ℝ), 4 * T.dMax < R →
      ∃ (cyc : List T.V) (T_sph : FiniteSphericalTriangulation) (P : T_sph.PlanarPatch)
        (ιV : T_sph.V → Option T.V),
        T.IsSimplePrimalCycle cyc ∧
        (∀ v ∈ cyc, R - 2 * T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R + 2 * T.dMax) ∧
        (∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
          γ 0 ∈ openDisk x (R - 2 * T.dMax) → γ 1 ∉ openDisk x (R + 2 * T.dMax) →
          ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin cyc.length,
            γ t ∈ closedSeg (T.pos cyc[i.val])
              (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))) ∧
        (∀ (v₁ v₂ : T_sph.V) (u : T.V), ιV v₁ = some u → ιV v₂ = some u → v₁ = v₂) ∧
        (∀ (v : T_sph.V) (u : T.V), ιV v = some u → P.embed v = T.pos u) ∧
        (∀ (t : T.F), (∀ j : Fin 3, ‖T.pos (T.triVerts t j) - x‖ < R - 2 * T.dMax) →
          ∃ t' ∈ P.Fpl, ∀ j : Fin 3, ιV (T_sph.verts t' j) = some (T.triVerts t j)) := by
  intro x R hR
  have hd_pos : 0 < T.dMax := T.dMax_pos
  obtain ⟨cyc, hcyc, hccw, hcyc_ann, hx_wind⟩ := T.exists_annulus_ccw_cycle x hR
  obtain ⟨⟨T_sph, P, ιV⟩, hinj, hembed, hfaces, _, _⟩ := T.coneCycleToSphere cyc hcyc hccw
  have hk : 3 ≤ cyc.length := hcyc.1
  -- Every point on `polyTrace (cyc.map T.pos)` has distance `≥ R - 2 * T.dMax` from `x`!
  have htrace_lower : ∀ z ∈ polyTrace (cyc.map T.pos), R - 2 * T.dMax ≤ ‖z - x‖ := by
    rintro z ⟨i, s, hs0, hs1, rfl⟩
    simp only [List.length_map, List.getElem_map]
    have hu := (hcyc_ann cyc[i.val] (List.getElem_mem _)).1
    have hadji := hcyc.2.2 ⟨i.val, by simpa using i.isLt⟩
    have hedge : ‖T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc[i.val]‖ ≤ T.dMax :=
      T.edge_norm_le_dMax hadji
    have hsub : T.pos cyc[i.val] - x =
        (((1 - s : ℝ) : ℂ) * T.pos cyc[i.val] +
          (s : ℂ) * T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) - x) -
        (s : ℂ) * (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc[i.val]) := by
      push_cast; ring
    have htri := norm_sub_le
      (((1 - s : ℝ) : ℂ) * T.pos cyc[i.val] +
        (s : ℂ) * T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) - x)
      ((s : ℂ) * (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc[i.val]))
    rw [← hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at htri
    nlinarith [norm_nonneg (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc[i.val])]
  -- Every point in `openDisk x (R - 2 * T.dMax)` has `windingSum (cyc.map T.pos) z = 2π`!
  have hwind_in : ∀ z ∈ openDisk x (R - 2 * T.dMax), windingSum (cyc.map T.pos) z = 2 * Real.pi := by
    intro z hz
    simp only [openDisk, Set.mem_setOf_eq] at hz
    let γ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * x + (s : ℂ) * z
    have hconst := windingSum_const_on_path (cyc.map T.pos) (by simp; omega)
      (by fun_prop : ContinuousOn γ (Set.Icc 0 1)) (fun s ⟨hs0, hs1⟩ i hi => by
        have hge := htrace_lower (γ s) ⟨i, hi⟩
        have hlt : ‖γ s - x‖ < R - 2 * T.dMax := by
          have hsub : γ s - x = (s : ℂ) * (z - x) := by simp only [γ]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
          nlinarith [norm_nonneg (z - x)]
        linarith)
    have h0 : γ 0 = x := by simp [γ]
    have h1 : γ 1 = z := by simp [γ]
    rw [h0, h1, hx_wind] at hconst
    exact hconst.symm
  -- Every point outside `openDisk x (R + 2 * T.dMax)` has `windingSum = 0`!
  have hwind_out : ∀ z, z ∉ openDisk x (R + 2 * T.dMax) → windingSum (cyc.map T.pos) z = 0 := by
    intro z hz
    simp only [openDisk, Set.mem_setOf_eq, not_lt] at hz
    refine windingSum_eq_zero_of_outside_disk (cyc.map T.pos) (by simp; omega) (x := x)
      (R := R + 2 * T.dMax) (fun p hp => ?_) hz
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    linarith [(hcyc_ann v hv).2]
  refine ⟨cyc, T_sph, P, ιV, hcyc, ?_, ?_, hinj, hembed, ?_⟩
  · intro v hv
    exact ⟨by linarith [(hcyc_ann v hv).1], by linarith [(hcyc_ann v hv).2]⟩
  · intro γ hγ h0 h1
    by_contra hnone
    push_neg at hnone
    have hconst := windingSum_const_on_path (cyc.map T.pos) (by simp; omega) hγ (fun s hs i => by
      simp only [List.length_map, List.getElem_map]
      exact hnone s hs ⟨i.val, by simpa using i.isLt⟩)
    rw [hwind_in (γ 0) h0, hwind_out (γ 1) h1] at hconst
    linarith [Real.pi_pos]
  · intro t ht
    have hb_in : T.barycenter t ∈ openDisk x (R - 2 * T.dMax) := by
      simp only [openDisk, Set.mem_setOf_eq, PeriodicTriangulation.barycenter, triBarycenter,
        PeriodicTriangulation.triPos]
      have hsub : (T.pos (T.triVerts t 0) + T.pos (T.triVerts t 1) + T.pos (T.triVerts t 2)) / 3 - x =
          ((T.pos (T.triVerts t 0) - x) + (T.pos (T.triVerts t 1) - x) + (T.pos (T.triVerts t 2) - x)) / 3 := by
        ring
      rw [hsub, norm_div]
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
      have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
      calc ‖(T.pos (T.triVerts t 0) - x) + (T.pos (T.triVerts t 1) - x) + (T.pos (T.triVerts t 2) - x)‖
          ≤ ‖(T.pos (T.triVerts t 0) - x) + (T.pos (T.triVerts t 1) - x)‖ + ‖T.pos (T.triVerts t 2) - x‖ :=
            norm_add_le _ _
        _ ≤ ‖T.pos (T.triVerts t 0) - x‖ + ‖T.pos (T.triVerts t 1) - x‖ + ‖T.pos (T.triVerts t 2) - x‖ := by
            linarith [norm_add_le (T.pos (T.triVerts t 0) - x) (T.pos (T.triVerts t 1) - x)]
        _ < (R - 2 * T.dMax) * 3 := by linarith
    have ht_in : t ∈ T.interiorFaces cyc := (T.mem_interiorFaces_iff hcyc t).mpr (hwind_in _ hb_in)
    exact hfaces t ht_in

end PercolationRSW
