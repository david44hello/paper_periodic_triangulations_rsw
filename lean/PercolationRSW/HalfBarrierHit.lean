-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.HalfBarrier

@[expose] public section

/-!
# Intersection with a half-annulus barrier

Use the radius as the vertical strip coordinate in the open half-plane.
Below the boundary we subtract the depth from the radius, so that the
overhanging ends of the barrier lie outside the open strip of the arm.
-/

namespace PercolationRSW.Annular

private noncomputable def stripHeight (z : ℂ) : ℝ :=
  ‖z‖ + min z.im 0

private noncomputable def stripMap (r : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re / max r (stripHeight z), stripHeight z⟩

private lemma stripMap_continuous {r : ℝ} (hr : 0 < r) : Continuous (stripMap r) := by
  have hh : Continuous stripHeight :=
    continuous_id.norm.add (Complex.continuous_im.min continuous_const)
  have hd : Continuous (fun z => max r (stripHeight z)) := continuous_const.max hh
  have hc := Complex.continuous_re.div hd
    (fun z => (lt_of_lt_of_le hr (le_max_left _ _)).ne')
  have he : stripMap r = fun z => (↑(z.re / max r (stripHeight z)) : ℂ) +
      (stripHeight z : ℂ) * Complex.I := by
    funext z
    exact (Complex.re_add_im (stripMap r z)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp hc).add
    ((Complex.continuous_ofReal.comp hh).mul continuous_const)

private lemma stripHeight_upper {z : ℂ} (hz : 0 < z.im) : stripHeight z = ‖z‖ := by
  rw [stripHeight, min_eq_right hz.le, add_zero]

private lemma stripHeight_lower {z : ℂ} (hz : z.im ≤ 0) : stripHeight z ≤ |z.re| := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonpos hz] at h
  rw [stripHeight, min_eq_left hz]
  linarith

private lemma stripMap_upper {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.im) :
    -1 ≤ (stripMap r z).re ∧ (stripMap r z).re ≤ 1 := by
  apply abs_le.mp
  change |z.re / max r (stripHeight z)| ≤ 1
  have hd : 0 < max r (stripHeight z) := lt_of_lt_of_le hr (le_max_left _ _)
  rw [abs_div, abs_of_pos hd, div_le_one hd, stripHeight_upper hz]
  exact le_max_of_le_right (Complex.abs_re_le_norm _)

private lemma stripMap_inj_upper {r : ℝ} (hr : 0 < r) {z w : ℂ}
    (hw : 0 < w.im) (he : stripMap r z = stripMap r w) : z = w := by
  have hh : stripHeight z = stripHeight w := congrArg Complex.im he
  have hre : z.re = w.re := by
    have hx : z.re / max r (stripHeight z) = w.re / max r (stripHeight w) :=
      congrArg Complex.re he
    rw [hh] at hx
    have hd : 0 < max r (stripHeight w) := lt_of_lt_of_le hr (le_max_left _ _)
    simpa only [div_mul_cancel₀ _ hd.ne'] using congrArg (· * max r (stripHeight w)) hx
  rw [stripHeight_upper hw] at hh
  have hz : 0 < z.im := by
    by_contra! hn
    have h := stripHeight_lower hn
    rw [hh, hre] at h
    exact (Complex.abs_re_lt_norm.mpr hw.ne').not_ge h
  rw [stripHeight_upper hz] at hh
  refine Complex.ext hre ((sq_eq_sq₀ hz.le hw.le).mp ?_)
  rw [← Complex.sq_norm_sub_sq_re, ← Complex.sq_norm_sub_sq_re, hh, hre]

private lemma frame_norm (φ : ℝ) (x z : ℂ) : ‖frame φ x z‖ = ‖z - x‖ := by
  have he : -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [frame, norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma frame_upper {φ : ℝ} {x z : ℂ}
    (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0) (hz : z ∈ rotHalfPlane φ) :
    0 < (frame φ x z).im := by
  rw [frame, mul_sub, Complex.sub_im, hx, sub_zero]
  exact hz

private lemma stripHeight_near {p q : ℂ} {r d : ℝ} (hd : 0 ≤ d) (hr : 100 * d ≤ r)
    (hp : 0 < p.im) (hin : 104/100 * r ≤ ‖p‖) (hout : ‖p‖ ≤ 196/100 * r)
    (hpq : ‖p - q‖ ≤ d) :
    r + d ≤ stripHeight q ∧ stripHeight q ≤ 2 * r - d := by
  have hi := (Complex.im_le_norm (p - q)).trans hpq
  rw [Complex.sub_im] at hi
  have hmin : -d ≤ min q.im 0 := le_min (by linarith) (by linarith)
  have hlarge := norm_sub_norm_le p q
  have hsmall := norm_sub_norm_le q p
  rw [norm_sub_rev] at hsmall
  unfold stripHeight
  constructor <;> linarith [min_le_right q.im (0 : ℝ)]

private lemma strip_cross {γ δ : ℝ → ℂ} {r a b : ℝ} (hr : 0 < r) (ha : r ≤ a)
    (hcγ : ContinuousOn γ (Set.Icc 0 1)) (hcδ : ContinuousOn δ (Set.Icc 0 1))
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, a ≤ stripHeight (γ s) ∧ stripHeight (γ s) ≤ b)
    (hl : (γ 0).re < 0) (hl' : (γ 0).im ≤ 0) (hr' : 0 < (γ 1).re) (hr'' : (γ 1).im ≤ 0)
    (hδ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (δ t).im)
    (hi : ‖δ 0‖ ≤ a) (ho : b ≤ ‖δ 1‖) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ s = δ t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc := stripMap_continuous hr
  obtain ⟨s, hs, t, ht, he⟩ := continuous_crossings_intersect
    (x₁ := -1) (x₂ := 1) (y₁ := a) (y₂ := b)
    (hc.comp_continuousOn hcγ) (hc.comp_continuousOn hcδ) hγ
    (by
      have hd := ha.trans (hγ 0 h0).1
      have h := stripHeight_lower hl'
      rw [abs_of_neg hl] at h
      change (γ 0).re / max r (stripHeight (γ 0)) ≤ -1
      rw [max_eq_right hd, div_le_iff₀ (hr.trans_le hd)]
      linarith)
    (by
      have hd := ha.trans (hγ 1 h1).1
      have h := stripHeight_lower hr''
      rw [abs_of_pos hr'] at h
      change 1 ≤ (γ 1).re / max r (stripHeight (γ 1))
      rwa [max_eq_right hd, one_le_div (hr.trans_le hd)])
    (fun t ht => stripMap_upper hr (hδ t ht))
    ((stripHeight_upper (hδ 0 h0)).trans_le hi) (ho.trans_eq (stripHeight_upper (hδ 1 h1)).symm)
  exact ⟨s, hs, t, ht, stripMap_inj_upper hr (hδ t ht) he⟩

private lemma walk_edge {T : PeriodicTriangulation} {l : List T.V} (hl : 2 ≤ l.length)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (i : ℕ) (hi : i + 1 < l.length),
      plCurve (l.map T.pos) t ∈ closedSeg (T.pos l[i]) (T.pos l[i + 1]) := by
  simpa only [List.length_map, List.getElem_map] using
    plCurve_mem_seg (l.map T.pos) (by simpa using hl) ht

private lemma edge_near {T : PeriodicTriangulation} {u v : T.V} {z : ℂ}
    (huv : T.G.Adj u v) (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    ‖T.pos u - z‖ ≤ T.dMax ∧ ‖T.pos v - z‖ ≤ T.dMax := by
  rcases hz with ⟨t, ht, ht', hz⟩
  have he := T.edge_dist_le_dMax huv
  constructor
  · have h : T.pos u - z = (t : ℂ) * (T.pos u - T.pos v) := by rw [hz]; push_cast; ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans he
  · have h : T.pos v - z = ((1 - t : ℝ) : ℂ) * (T.pos v - T.pos u) := by
      rw [hz]; push_cast; ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht'), norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht)).trans he

/-- Every barrier edge has an internal endpoint, even on the two overhangs. -/
private lemma barrier_height {T : PeriodicTriangulation} {φ r : ℝ} {x : ℂ}
    {c : Bool} {ω : T.V → Bool} {l : List T.V} (h : Barrier T φ x c r ω l)
    (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0) (hr : 100 * T.dMax ≤ r)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    r + T.dMax ≤ stripHeight (frame φ x (plCurve (l.map T.pos) s)) ∧
    stripHeight (frame φ x (plCurve (l.map T.pos) s)) ≤ 2 * r - T.dMax := by
  obtain ⟨hl, hw, hv, hint, -⟩ := h
  obtain ⟨i, hi, hseg⟩ := walk_edge (T := T) (l := l) (by omega) hs
  let z := plCurve (l.map T.pos) s
  have hnear : ∃ u ∈ l, T.pos u ∈ rotHalfPlane φ ∧ ‖T.pos u - z‖ ≤ T.dMax := by
    obtain ⟨hu, hv⟩ := edge_near (T := T) (hw i hi) hseg
    by_cases h0 : i = 0
    · exact ⟨l[i + 1], List.getElem_mem _, hint (i + 1) (by omega) (by omega), hv⟩
    · exact ⟨l[i], List.getElem_mem _, hint i (by omega) hi, hu⟩
  obtain ⟨u, hu, htop, hdist⟩ := hnear
  obtain ⟨-, hin, hout⟩ := hv u hu
  refine stripHeight_near T.dMax_nonneg hr (frame_upper hx htop) ?_ ?_ ?_
  · rwa [frame_norm]
  · rwa [frame_norm]
  · rw [frame, frame, ← mul_sub, sub_sub_sub_cancel_right]
    exact (frame_norm φ z (T.pos u)).trans_le hdist

private lemma walk_upper {T : PeriodicTriangulation} {φ : ℝ} {x : ℂ} {k : List T.V}
    (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hk : 2 ≤ k.length) (hu : ∀ z ∈ k, T.pos z ∈ rotHalfPlane φ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (frame φ x (plCurve (k.map T.pos) t)).im := by
  apply frame_upper hx
  obtain ⟨i, hi, u, hu0, hu1, he⟩ := walk_edge (T := T) hk ht
  have hi₁ := hu k[i] (List.getElem_mem _)
  have hi₂ := hu k[i + 1] (List.getElem_mem _)
  simp only [rotHalfPlane, Set.mem_ofPred_eq] at hi₁ hi₂ ⊢
  rw [he, mul_add, mul_left_comm _ (↑(1 - u : ℝ) : ℂ), mul_left_comm _ (u : ℂ),
    Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  rcases hu1.eq_or_lt with rfl | hu1
  · simpa using hi₂
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu1) hi₁) (mul_nonneg hu0 hi₂.le)

private lemma walk_intersection {T : PeriodicTriangulation} {l k : List T.V} {s t : ℝ}
    (hl : 2 ≤ l.length) (hwl : IsVertexWalk T.G l)
    (hk : 2 ≤ k.length) (hwk : IsVertexWalk T.G k)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : plCurve (l.map T.pos) s = plCurve (k.map T.pos) t) :
    ∃ z ∈ k, z ∈ l := by
  obtain ⟨i, hi, hseg₁⟩ := walk_edge (T := T) hl hs
  obtain ⟨j, hj, hseg₂⟩ := walk_edge (T := T) hk ht
  rw [he] at hseg₁
  by_contra! h
  have hne : ∀ u ∈ k, ∀ v ∈ l, u ≠ v := by
    rintro u hu _ hv rfl
    exact h u hu hv
  apply Set.disjoint_left.mp
    (T.disjoint_closedSeg_of_disjoint_endpoints (hwk j hj) (hwl i hi) ?_ ?_ ?_ ?_)
    hseg₂ hseg₁
  all_goals exact hne _ (List.getElem_mem _) _ (List.getElem_mem _)

/-- A barrier meets any upper-half-plane walk spanning the half-annulus.
The margin allows either endpoint to fall short of its circle by one edge. -/
theorem Barrier.hit_of_endpoint_bounds {T : PeriodicTriangulation} {φ r : ℝ} {x : ℂ}
    {c : Bool} {ω : T.V → Bool} {l k : List T.V}
    (h : Barrier T φ x c r ω l) (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hr : 100 * T.dMax ≤ r) (hk : 2 ≤ k.length) (hw : IsVertexWalk T.G k)
    (hu : ∀ z ∈ k, T.pos z ∈ rotHalfPlane φ)
    (hi : ‖T.pos k[0] - x‖ ≤ r + T.dMax)
    (ho : 2 * r - T.dMax ≤ ‖T.pos k[k.length - 1] - x‖) :
    ∃ z ∈ k, z ∈ l := by
  have hstrip := fun s hs => barrier_height h hx hr (s := s) hs
  obtain ⟨hl, hwl, -, -, hL, hLi, hR, hRi⟩ := h
  have hrpos : 0 < r := by linarith [T.dMax_pos]
  have hl' : 2 ≤ (l.map T.pos).length := by rw [List.length_map]; omega
  have hk' : 2 ≤ (k.map T.pos).length := by simpa using hk
  let γ := frame φ x ∘ plCurve (l.map T.pos)
  let δ := frame φ x ∘ plCurve (k.map T.pos)
  have hcf : Continuous (frame φ x) := continuous_const.mul (continuous_id.sub continuous_const)
  have hcγ : ContinuousOn γ (Set.Icc 0 1) :=
    hcf.comp_continuousOn (plCurve_continuousOn _ hl')
  have hcδ : ContinuousOn δ (Set.Icc 0 1) :=
    hcf.comp_continuousOn (plCurve_continuousOn _ hk')
  have hγ₀ : γ 0 = frame φ x (T.pos l[0]) := by
    simp only [γ, Function.comp_apply, plCurve_zero _ hl', List.getElem_map]
  have hγ₁ : γ 1 = frame φ x (T.pos l[l.length - 1]) := by
    simp only [γ, Function.comp_apply, plCurve_one _ hl', List.getElem_map, List.length_map]
  obtain ⟨s, hs, t, ht, he⟩ := strip_cross hrpos (le_add_of_nonneg_right T.dMax_nonneg)
    hcγ hcδ hstrip (by rwa [hγ₀]) (by rwa [hγ₀]) (by rwa [hγ₁]) (by rwa [hγ₁])
    (fun _ ht => walk_upper (T := T) hx hk hu ht)
    (by simpa only [δ, Function.comp_apply, frame_norm, plCurve_zero _ hk', List.getElem_map]
          using hi)
    (by simpa only [δ, Function.comp_apply, frame_norm, plCurve_one _ hk', List.getElem_map,
          List.length_map] using ho)
  apply walk_intersection (T := T) (by omega) hwl hk hw hs ht
  change Complex.exp (-(φ * Complex.I)) * (plCurve (l.map T.pos) s - x) =
    Complex.exp (-(φ * Complex.I)) * (plCurve (k.map T.pos) t - x) at he
  simpa using congrArg (· + x) (mul_left_cancel₀ (Complex.exp_ne_zero _) he)

/-- An arm crossing the half-annulus shares a vertex with the transverse barrier. -/
theorem Barrier.hit {T : PeriodicTriangulation} {φ r : ℝ} {x : ℂ}
    {c : Bool} {ω : T.V → Bool} {l k : List T.V}
    (h : Barrier T φ x c r ω l) (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hr : 100 * T.dMax ≤ r) (hk : 2 ≤ k.length) (hw : IsVertexWalk T.G k)
    (hu : ∀ z ∈ k, T.pos z ∈ rotHalfPlane φ)
    (hi : ‖T.pos k[0] - x‖ < r) (ho : 2 * r ≤ ‖T.pos k[k.length - 1] - x‖) :
    ∃ z ∈ k, z ∈ l :=
  h.hit_of_endpoint_bounds hx hr hk hw hu
    (hi.le.trans (le_add_of_nonneg_right T.dMax_nonneg)) ((sub_le_self _ T.dMax_nonneg).trans ho)

/-- The endpoint witnesses in `IsArmIn` may be neighbors of the actual endpoints.
They need not themselves lie in the half-plane. -/
theorem Barrier.hit_of_isArmIn {T : PeriodicTriangulation} {φ r ρ R : ℝ} {x : ℂ}
    {c c' : Bool} {ω ω' : T.V → Bool} {l k : List T.V}
    (h : Barrier T φ x c r ω l) (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hr : 100 * T.dMax ≤ r) (hi : ρ ≤ r) (ho : 2 * r ≤ R)
    (hk : IsArmIn T (rotHalfPlane φ) c' x ρ R ω' k) : ∃ z ∈ k, z ∈ l := by
  obtain ⟨hlen, -, hw, hu, -, ⟨u, hu₀, hu₁⟩, ⟨v, hv₀, hv₁⟩⟩ := hk
  have hdist : ∀ a b : T.V, a = b ∨ T.G.Adj a b →
      |‖T.pos a - x‖ - ‖T.pos b - x‖| ≤ T.dMax := by
    intro a b hab
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_cancel_right]
    rcases hab with rfl | hadj
    · simpa using T.dMax_nonneg
    · exact T.edge_dist_le_dMax hadj
  refine h.hit_of_endpoint_bounds hx hr hlen hw (fun z hz => (hu z hz).2) ?_ ?_
  · linarith [(abs_le.mp (hdist _ _ hu₀)).1]
  · linarith [(abs_le.mp (hdist _ _ hv₀)).2]

end PercolationRSW.Annular
