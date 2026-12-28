-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PercolationRSW.PortSpec
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public section

/-! # A port conflict gives three unordered arms in one translated half-plane -/

namespace PercolationRSW.Garban.Grid.Ports

open PeriodicTriangulation SimpleGraph

noncomputable section

variable {T : PeriodicTriangulation} {x : ℂ} {r R s : ℝ} {c : Bool} {ω : T.V → Bool}

private theorem triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- Move the tangent outwards, then round its base point to a period. The
open half-plane still contains the disk padded by one edge. -/
private theorem tangent (T : PeriodicTriangulation) (x : ℂ) (R a : ℝ)
    (hs : 100 * (T.dMax + T.dLambda) ≤ s) :
    ∃ z : Side, z.base = 0 ∧ ‖z.anchor T - point x R a‖ ≤ s ∧
      ∀ y : ℂ, ‖y - x‖ < R / 8 + T.dMax → y - z.anchor T ∈ rotHalfPlane z.φ := by
  let φ := a + Real.pi / 2
  let u := Complex.exp (a * Complex.I)
  let D := 2 * T.dMax + 2 * T.dLambda
  let p := point x R a + u * (D : ℂ)
  obtain ⟨m, hm⟩ := ArmRecoding.exists_period_near T 0 p
  let z : Side := ⟨m, φ, 0⟩
  have hb : z.base = 0 := by simp [z, Side.base]
  have hmp : ‖z.anchor T - p‖ ≤ T.dLambda := by
    rw [Side.anchor, hb, add_assoc]
    exact hm
  have hd := T.dMax_pos
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  refine ⟨z, hb, ?_, ?_⟩
  · have hD : ‖p - point x R a‖ = D := by
      rw [show p - point x R a = u * (D : ℂ) by unfold p; abel, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ D by unfold D; positivity)]
    linarith [triangle (z.anchor T) p (point x R a), show D = 2 * T.dMax + 2 * T.dLambda from rfl]
  · intro y hy
    have hφ : Complex.exp (-(φ * Complex.I)) * u = -Complex.I := by
      unfold u
      rw [← Complex.exp_add, show -(φ * Complex.I) + a * Complex.I =
        -Real.pi / 2 * Complex.I by unfold φ; push_cast; ring]
      exact Complex.exp_neg_pi_div_two_mul_I
    let w := (y - x) - (z.anchor T - p)
    have hw : ‖w‖ < R / 8 + D := by
      have hw' := norm_sub_le (y - x) (z.anchor T - p)
      unfold w D
      linarith
    have hlow := (abs_le.mp (Complex.abs_im_le_norm (RadialArm.coord φ w))).1
    rw [RadialArm.norm_coord] at hlow
    have he : y - z.anchor T = w - u * ((R / 8 + D : ℝ) : ℂ) := by
      unfold w p point u
      push_cast
      ring
    change 0 < (Complex.exp (-(φ * Complex.I)) * (y - z.anchor T)).im
    have him : (-Complex.I * ((R / 8 + D : ℝ) : ℂ)).im = -(R / 8 + D) := by
      simp [Complex.mul_im]
    rw [he, mul_sub, ← mul_assoc, hφ, Complex.sub_im, him]
    unfold RadialArm.coord at hlow
    linarith

/-- Keep the visiting vertex on the reversed prefix. The other piece
starts at its successor, so even the two initial sites are disjoint. -/
private theorem split_visit {u v q : T.V} (w : T.G.Walk u v) (hn : w.support.Nodup)
    (hq : q ∈ w.support) (hne : q ≠ v) :
    ∃ (b : T.V) (p : T.G.Walk q u) (t : T.G.Walk b v),
      T.G.Adj q b ∧ p.support ⊆ w.support ∧ t.support ⊆ w.support ∧
      ∀ y ∈ p.support, y ∉ t.support := by
  obtain ⟨p, t, rfl⟩ := Walk.mem_support_iff_exists_append.mp hq
  cases t with
  | nil => exact (hne rfl).elim
  | cons h t =>
    refine ⟨_, p.reverse, t, h, ?_, ?_, ?_⟩
    · rw [Walk.support_reverse]
      exact fun _ hy => Walk.support_subset_support_append_left _ _ (List.mem_reverse.mp hy)
    · rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      exact fun _ hy => List.mem_append.mpr (Or.inr hy)
    · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hn
      rw [Walk.support_reverse]
      exact fun _ hy ht => hn.disjoint (List.mem_reverse.mp hy) ht

/-- Pull a walk back by the inverse lattice translation before trimming.
The support clause puts every selected vertex back on the given walk. -/
private theorem pull_arm (z : Side) (hb : z.base = 0) {u v : T.V} (w : T.G.Walk u v)
    (hw : ∀ y ∈ w.support, ω y = c ∧ T.pos y - z.anchor T ∈ rotHalfPlane z.φ)
    (hrR : r ≤ R) (hu : ‖T.pos u - z.anchor T‖ < r) (hv : R ≤ ‖T.pos v - z.anchor T‖) :
    ∃ l, IsArmIn T (rotHalfPlane z.φ) c z.base r R (shiftConfig T z.shift ω) l ∧
      ∀ y ∈ l, T.shiftV z.shift y ∈ w.support := by
  let f : T.G →g T.G :=
    ⟨T.shiftV (-z.shift), fun {i j} h => (T.shiftV_adj (-z.shift) i j).mpr h⟩
  have hcancel (y : T.V) : T.shiftV z.shift (f y) = y := T.shiftV_add_neg_cancel _ _
  have hpos (y : T.V) : T.pos (f y) - z.base = T.pos y - z.anchor T := by
    have h := ArmRecoding.relative T z.shift (f y) z.base
    rw [hcancel] at h
    rw [Side.anchor, add_assoc]
    exact h.symm
  let A := T.pos '' {y | T.shiftV z.shift y ∈ w.support}
  have hc (y) (hy : y ∈ (w.map f).support) :
      shiftConfig T z.shift ω y = c ∧ T.pos y ∈ rotHalfPlane z.φ ∩ A := by
    rw [Walk.support_map] at hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have hp := hpos a
    rw [hb, sub_zero] at hp
    refine ⟨?_, by rw [hp]; exact (hw a ha).2, f a, ?_, rfl⟩
    · rw [shiftConfig, hcancel]
      exact (hw a ha).1
    · change T.shiftV z.shift (f a) ∈ w.support
      rwa [hcancel]
  obtain ⟨l, ⟨hl, hn, hwalk, hcol, hi, hs, he⟩, _⟩ :=
    RadialArm.of_walk (x := z.base) (w.map f) hrR hc
      (by rwa [hpos]) (by rwa [hpos])
  refine ⟨l, ⟨hl, hn, hwalk, fun y hy => ⟨(hcol y hy).1, (hcol y hy).2.1⟩, hi, hs, he⟩, ?_⟩
  intro y hy
  obtain ⟨a, ha, heq⟩ := (hcol y hy).2.2
  exact T.pos_injective heq ▸ ha

/-- Recover the full simple walk. The inner witness can be a neighbour,
so its initial vertex is allowed one extra edge. -/
private theorem arm_walk {l : List T.V} (h : IsArmIn T Set.univ c x r R ω l)
    (hwidth : r + T.dMax ≤ R) (z : Side)
    (hz : ∀ y : ℂ, ‖y - x‖ < R + T.dMax → y - z.anchor T ∈ rotHalfPlane z.φ) :
    ∃ (u v : T.V) (w : T.G.Walk u v), w.support = l ∧ w.support.Nodup ∧
      v ∈ l.getLast? ∧ ‖T.pos u - x‖ < r + T.dMax ∧
      ∀ y ∈ w.support, ω y = c ∧ T.pos y - z.anchor T ∈ rotHalfPlane z.φ := by
  have hball (y : T.V) (hy : y ∈ l) : ‖T.pos y - x‖ < R + T.dMax :=
    (Finset.mem_filter.mp (ArmLanding.mem_annulus_of_arm
      (isArmInWithDefects_empty_iff.mpr h) hwidth hy)).2.2
  obtain ⟨hlen, hn, hw, hc, _, ⟨b, hb, hbx⟩, _⟩ := h
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, he⟩ := walk_of_isVertexWalk l hne hw
  refine ⟨_, _, w, he, by rwa [he], List.getLast?_eq_some_getLast hne, ?_, ?_⟩
  · rw [List.head_eq_getElem]
    rcases hb with rfl | hadj
    · linarith [T.dMax_pos]
    · linarith [triangle (T.pos (l[0]'(by omega))) (T.pos b) x, T.edge_dist_le_dMax hadj.symm]
  · rw [he]
    exact fun y hy => ⟨(hc y hy).1, hz _ (hball y hy)⟩

private theorem three_arms {p m t : List T.V} {U : Set ℂ}
    (hp : IsArmIn T U (!c) x r R ω p) (hm : IsArmIn T U c x r R ω m)
    (ht : IsArmIn T U (!c) x r R ω t)
    (hmp : ∀ y ∈ m, y ∉ p) (hmt : ∀ y ∈ m, y ∉ t) (hpt : ∀ y ∈ p, y ∉ t) :
    ω ∈ unorderedArmEvent T U (sideWord c) x r R := by
  have hw : sideWord c = ![!c, c, !c] := by cases c <;> rfl
  rw [hw]
  refine ⟨![p, m, t], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hm
    · exact ht
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact fun y hy hy' => hmp y hy' hy
    · exact hpt
    · exact hmp
    · exact hmt
    · exact fun y hy hy' => hpt y hy' hy
    · exact fun y hy hy' => hmt y hy' hy

/-- The side depends only on the port and the triangulation. The incident
arm runs backwards from its landing, between the two opposite-color arms
in the word. No geometric ordering of the three paths is required. -/
theorem conflict_subset (T : PeriodicTriangulation) (x : ℂ) (a : ℝ) {r R s : ℝ}
    (hr : 20 * T.dMax ≤ r) (hR : 256 * r ≤ R) (hs : 100 * (T.dMax + T.dLambda) ≤ s)
    (hu : s ≤ R / 8192) :
    ∃ z : Side, ‖z.anchor T - point x R a‖ ≤ s ∧
      ∀ c, conflict T x r R s a c ⊆ z.loose T c (8 * s) (R / 128) := by
  obtain ⟨z, hb, hz, hhalf⟩ := tangent T x R a hs
  have hd := T.dMax_pos
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hwidth : r / 8 + T.dMax ≤ R / 8 := by linarith only [hr, hR, hd]
  have hs' : T.dMax < s := by linarith only [hs, hΛ, hd]
  have hspos : 0 < s := hd.trans hs'
  have hscale : 8 * s ≤ R / 128 := by linarith only [hu, hspos]
  have hx : ‖x - point x R a‖ = R / 8 := by
    rw [norm_sub_rev, point, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have far (u : T.V) (hu' : ‖T.pos u - x‖ < r / 8 + T.dMax) :
      R / 128 ≤ ‖T.pos u - z.anchor T‖ := by
    linarith only [hr, hR, hd, hu, hz, hx, hu', triangle x (z.anchor T) (point x R a),
      triangle x (T.pos u) (z.anchor T), norm_sub_rev x (T.pos u)]
  have close (v : T.V) (hv : ‖T.pos v - point x R a‖ < 2 * s) :
      ‖T.pos v - z.anchor T‖ < 3 * s := by
    linarith only [hv, hz, triangle (T.pos v) (point x R a) (z.anchor T),
      norm_sub_rev (point x R a) (z.anchor T)]
  refine ⟨z, hz, ?_⟩
  rintro c ω ⟨l, k, hl, hk, hlk, hlend, hkend, q, hq, hqnear⟩
  obtain ⟨u, v, w, he, _, hv, hu', hw⟩ := arm_walk hl hwidth z hhalf
  obtain ⟨i, j, g, hg, hn, hj, hi, hcol⟩ := arm_walk hk hwidth z hhalf
  have hterminal : R / 128 ≤ ‖T.pos j - z.anchor T‖ := by
    linarith only [hscale, hspos, hz, hkend j hj, triangle (T.pos j) (z.anchor T) (point x R a)]
  have hq' := close q hqnear
  have hne : q ≠ j := by
    rintro rfl
    linarith only [hterminal, hq', hspos, hscale]
  obtain ⟨b, p, t, hadj, hp, ht, hpt⟩ := split_visit g hn (by rwa [hg] : q ∈ g.support) hne
  have hbnear : ‖T.pos b - z.anchor T‖ < 8 * s := by
    linarith only [hs', hspos, hq', triangle (T.pos b) (T.pos q) (z.anchor T),
      T.edge_dist_le_dMax hadj.symm]
  have hvnear : ‖T.pos v - z.anchor T‖ < 8 * s := by
    linarith only [hspos, close v (by linarith only [hspos, hlend v hv])]
  obtain ⟨M, hM, hMsub⟩ := pull_arm z hb w.reverse
    (by simpa only [Walk.support_reverse, List.mem_reverse] using hw) hscale hvnear (far u hu')
  obtain ⟨P, hP, hPsub⟩ := pull_arm z hb p (fun y hy => hcol y (hp hy))
    hscale (by linarith only [hq', hspos]) (far i hi)
  obtain ⟨Q, hQ, hQsub⟩ := pull_arm z hb t (fun y hy => hcol y (ht hy))
    hscale hbnear hterminal
  have hMl (y) (hy : y ∈ M) : T.shiftV z.shift y ∈ l := by
    simpa only [Walk.support_reverse, List.mem_reverse, he] using hMsub y hy
  rw [← hg] at hlk
  exact three_arms hP hM hQ
    (fun y hy hy' => hlk _ (hMl y hy) (hp (hPsub y hy')))
    (fun y hy hy' => hlk _ (hMl y hy) (ht (hQsub y hy')))
    (fun y hy hy' => hpt _ (hPsub y hy) (hQsub y hy'))

end
end PercolationRSW.Garban.Grid.Ports
