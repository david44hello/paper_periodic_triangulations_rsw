-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.HalfBarrier

@[expose] public section

/-!
# A half-annulus barrier from three rectangle crossings

Intersect each vertical crossing with the top crossing before trimming.
Starting at the shared vertex, follow the side down to its first visit
to nonpositive height. The two shared vertices can be joined in either
order along the top. Only the two retained end vertices may lie outside
the open half-plane.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation

section Walks

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Join two visits to a walk, with no requirement on their order. -/
private lemma walkBetween {l : List V} (hw : IsVertexWalk G l)
    (hu : u ∈ l) (hv : v ∈ l) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ l := by
  classical
  have hn := List.ne_nil_of_mem hu
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l hn hw
  have hu' : u ∈ p.support := hp.symm ▸ hu
  have hv' : v ∈ p.support := hp.symm ▸ hv
  refine ⟨(p.takeUntil u hu').reverse.append (p.takeUntil v hv'), fun z hz => ?_⟩
  rw [← hp]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hz | hz
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact p.support_takeUntil_subset_support hu' hz
  · exact p.support_takeUntil_subset_support hv' hz

/-- Stop just before leaving the allowed set, recording the exit edge separately. -/
private lemma firstExit (P : V → Prop) (p : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : V, a ∈ p.support ∧ ¬ P a ∧ G.Adj b a ∧
      ∃ q : G.Walk u b, ∀ z ∈ q.support, z ∈ p.support ∧ P z := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v h p ih =>
    by_cases hw : P w
    · obtain ⟨a, b, ha, hna, hba, q, hq⟩ := ih hw hv
      refine ⟨a, b, List.mem_cons_of_mem _ ha, hna, hba, .cons h q, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨List.mem_cons_self, hu⟩
      · exact ⟨List.mem_cons_of_mem _ (hq z hz).1, (hq z hz).2⟩
    · refine ⟨w, u, List.mem_cons_of_mem _ p.start_mem_support, hw, h, .nil, ?_⟩
      intro z hz
      obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hz
      exact ⟨List.mem_cons_self, hu⟩

end Walks

variable {T : PeriodicTriangulation} {φ r : ℝ} {x : ℂ} {c : Bool} {ω : T.V → Bool}

private def inBand (T : PeriodicTriangulation) (x : ℂ) (r : ℝ) (c : Bool)
    (ω : T.V → Bool) (v : T.V) : Prop :=
  ω v = c ∧ (104/100 : ℝ) * r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ (196/100 : ℝ) * r

private lemma joinSides (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    {L M R : List T.V} {l₀ r₀ u v : T.V}
    (wL : IsVertexWalk T.G L) (wM : IsVertexWalk T.G M) (wR : IsVertexWalk T.G R)
    (hl : l₀ ∈ L) (hr : r₀ ∈ R)
    (hl₀ : (frame φ x (T.pos l₀)).im ≤ 0) (hr₀ : (frame φ x (T.pos r₀)).im ≤ 0)
    (hL : ∀ z ∈ L, inBand T x r c ω z ∧ (frame φ x (T.pos z)).re < 0)
    (hM : ∀ z ∈ M, inBand T x r c ω z ∧ 0 < (frame φ x (T.pos z)).im)
    (hR : ∀ z ∈ R, inBand T x r c ω z ∧ 0 < (frame φ x (T.pos z)).re)
    (hu : u ∈ M) (huL : u ∈ L) (hv : v ∈ M) (hvR : v ∈ R) :
    ω ∈ barrierEvent T φ x c r := by
  let P := fun z : T.V => 0 < (frame φ x (T.pos z)).im
  obtain ⟨pL, hpL⟩ := walkBetween wL huL hl
  obtain ⟨pR, hpR⟩ := walkBetween wR hvR hr
  obtain ⟨pM, hpM⟩ := walkBetween wM hu hv
  obtain ⟨a, b, ha, hna, hba, qL, hqL⟩ :=
    firstExit P pL (hM u hu).2 (not_lt.mpr hl₀)
  obtain ⟨d, e, hd, hnd, hed, qR, hqR⟩ :=
    firstExit P pR (hM v hv).2 (not_lt.mpr hr₀)
  let q := qL.reverse.append (pM.append qR)
  have hq : ∀ z ∈ q.support, inBand T x r c ω z ∧ P z := by
    intro z hz
    simp only [q, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz | hz
    · exact ⟨(hL z (hpL z (hqL z hz).1)).1, (hqL z hz).2⟩
    · exact hM z (hpM z hz)
    · exact ⟨(hR z (hpR z (hqR z hz).1)).1, (hqR z hz).2⟩
  have ha' := hL a (hpL a ha)
  have hd' := hR d (hpR d hd)
  have hpos := List.length_pos_of_ne_nil q.support_ne_nil
  have hw : IsVertexWalk T.G (a :: (q.support ++ [d])) := by
    simpa only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat] using
      isVertexWalk_of_walk (SimpleGraph.Walk.cons hba.symm (q.concat hed))
  have hlen : 3 ≤ (a :: (q.support ++ [d])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hend : (a :: (q.support ++ [d]))[(a :: (q.support ++ [d])).length - 1] = d := by
    rw [← List.getLast_eq_getElem] <;> simp
  refine ⟨_, hlen, hw, ?_, ?_, ha'.2, le_of_not_gt hna, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact ha'.1
    · exact (hq z hz).1
    · exact hd'.1
  · rintro (_ | i) hi hlen'
    · omega
    simp only [List.length_cons, List.length_append, List.length_nil] at hlen'
    have hi' : i < q.support.length := by omega
    rw [List.getElem_cons_succ, List.getElem_append_left hi']
    have h : 0 < (frame φ x (T.pos q.support[i])).im :=
      (hq _ (List.getElem_mem hi')).2
    change 0 < (Complex.exp (-(φ * Complex.I)) * T.pos q.support[i]).im
    simpa only [frame, mul_sub, Complex.sub_im, hx, sub_zero] using h
  · rw [hend]
    exact hd'.2
  · rw [hend]
    exact le_of_not_gt hnd

/-- A displacement in the coordinates of the rectangle. -/
private noncomputable def shifted (φ : ℝ) (x s : ℂ) :=
  x + Complex.exp (φ * Complex.I) * s

private lemma unrotate_shifted (φ : ℝ) (x s : ℂ) :
    Complex.exp (-(φ * Complex.I)) * shifted φ x s =
      Complex.exp (-(φ * Complex.I)) * x + s := by
  rw [shifted, mul_add, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private lemma frame_shifted (φ : ℝ) (x s z : ℂ) :
    frame φ (shifted φ x s) z = frame φ x z - s := by
  unfold frame
  rw [mul_sub, unrotate_shifted, mul_sub, sub_add_eq_sub_sub]

private lemma frame_norm (φ : ℝ) (x z : ℂ) : ‖frame φ x z‖ = ‖z - x‖ := by
  have he : ‖Complex.exp (-(φ * Complex.I))‖ = 1 := by
    rw [show -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [frame, norm_mul, he, one_mul]

private lemma frame_close {z p : ℂ} {D : ℝ} (h : ‖p - z‖ ≤ D) (φ : ℝ) (y : ℂ) :
    |(frame φ y p).re - (frame φ y z).re| ≤ D ∧
    |(frame φ y p).im - (frame φ y z).im| ≤ D := by
  have hd : ‖frame φ y p - frame φ y z‖ ≤ D := by
    have he : frame φ y p - frame φ y z = frame φ z p := by
      rw [frame, frame, frame, ← mul_sub, sub_sub_sub_cancel_right]
    rwa [he, frame_norm]
  rw [← Complex.sub_re, ← Complex.sub_im]
  exact ⟨(Complex.abs_re_le_norm _).trans hd, (Complex.abs_im_le_norm _).trans hd⟩

private lemma segment_distances {u v : T.V} {z : ℂ} (hadj : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    ‖T.pos u - z‖ ≤ T.dMax ∧ ‖T.pos v - z‖ ≤ T.dMax := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hz
  constructor
  · have he : T.pos u - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        (t : ℂ) * (T.pos u - T.pos v) := by push_cast; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (T.edge_dist_le_dMax hadj)
  · have he : T.pos v - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        ((1 - t : ℝ) : ℂ) * (T.pos v - T.pos u) := by push_cast; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      (T.edge_dist_le_dMax hadj.symm)

/-- The outermost vertices may overshoot the sides by one edge. -/
private lemma crossing_bounds {y : ℂ} {a b : ℝ} {S₁ S₂ : Set ℂ} {l : List T.V}
    (h₁ : S₁ ⊆ rotatedRect φ y a b) (h₂ : S₂ ⊆ rotatedRect φ y a b)
    (hlen : 2 ≤ l.length) (hw : IsVertexWalk T.G l)
    (hi : ∀ i : ℕ, 0 < i → ∀ hi : i + 1 < l.length, T.pos l[i] ∈ rotatedRect φ y a b)
    (hstart : ∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))), z ∈ S₁)
    (hend : ∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega)))
      (T.pos (l[l.length - 1]'(by omega))), z ∈ S₂) :
    ∀ v ∈ l, |(frame φ y (T.pos v)).re| ≤ a / 2 + T.dMax ∧
      |(frame φ y (T.pos v)).im| ≤ b / 2 + T.dMax := by
  intro v hv
  have hnear : ∃ z ∈ rotatedRect φ y a b, ‖T.pos v - z‖ ≤ T.dMax := by
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
    by_cases h0 : i = 0
    · subst i
      obtain ⟨z, hz, hs⟩ := hstart
      exact ⟨z, h₁ hs, (segment_distances (hw 0 (by omega)) hz).1⟩
    by_cases hlast : i + 1 < l.length
    · exact ⟨_, hi i (by omega) hlast, by rw [sub_self, norm_zero]; exact T.dMax_nonneg⟩
    · obtain ⟨z, hz, hs⟩ := hend
      have hadj : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
        simpa only [show l.length - 2 + 1 = l.length - 1 by omega] using
          hw (l.length - 2) (by omega)
      have hv' : l[i] = l[l.length - 1]'(by omega) := by congr 1; omega
      rw [hv']
      exact ⟨z, h₂ hs, (segment_distances hadj hz).2⟩
  obtain ⟨z, hz, hd⟩ := hnear
  change |(frame φ y z).re| ≤ a / 2 ∧ |(frame φ y z).im| ≤ b / 2 at hz
  obtain ⟨hr, hi'⟩ := frame_close hd φ y
  constructor
  · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hr, abs_le.mp hz.1])
  · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hi', abs_le.mp hz.2])

private lemma band_upper {z : ℂ} (hr : 0 < r)
    (hre : |(frame φ x z).re| ≤ 1.36 * r) (him : |(frame φ x z).im| ≤ 1.36 * r) :
    ‖z - x‖ ≤ (196/100 : ℝ) * r := by
  rw [← frame_norm φ x z]
  set w := frame φ x z
  have hs : ‖w‖ ^ 2 ≤ ((196/100 : ℝ) * r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h₁ : w.re * w.re ≤ (1.36 * r) ^ 2 := by
      have hb := abs_le.mp hre
      nlinarith
    have h₂ : w.im * w.im ≤ (1.36 * r) ^ 2 := by
      have hb := abs_le.mp him
      nlinarith
    nlinarith
  nlinarith [norm_nonneg w]

private noncomputable def width (r : ℝ) := (27 / 100 : ℝ) * r
private noncomputable def offset (r : ℝ) := (1215 / 1000 : ℝ) * r

private lemma top_position {v : T.V} (hr : 100 * T.dMax ≤ r) (hc : ω v = c)
    (hb : |(frame φ (shifted φ x ((offset r : ℂ) * Complex.I)) (T.pos v)).re| ≤
        10 * width r / 2 + T.dMax ∧
      |(frame φ (shifted φ x ((offset r : ℂ) * Complex.I)) (T.pos v)).im| ≤
        width r / 2 + T.dMax) :
    inBand T x r c ω v ∧ 0 < (frame φ x (T.pos v)).im := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  simp only [frame_shifted, Complex.sub_re, Complex.sub_im, Complex.mul_I_re,
    Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero, sub_zero,
    offset, width] at hb
  have h := abs_le.mp hb.2
  have hlo : 1.07 * r ≤ (frame φ x (T.pos v)).im := by linarith
  have hhi : |(frame φ x (T.pos v)).im| ≤ 1.36 * r :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨⟨hc, ?_, band_upper hr' (by linarith [hb.1]) hhi⟩, by linarith⟩
  rw [← frame_norm φ x (T.pos v)]
  exact le_trans (by linarith [le_abs_self (frame φ x (T.pos v)).im])
    (Complex.abs_im_le_norm _)

private lemma side_position {s : ℝ} {v : T.V} (hr : 100 * T.dMax ≤ r)
    (hs : |s| = offset r) (hc : ω v = c)
    (hb : |(frame φ (shifted φ x s) (T.pos v)).re| ≤ width r / 2 + T.dMax ∧
      |(frame φ (shifted φ x s) (T.pos v)).im| ≤ 10 * width r / 2 + T.dMax) :
    inBand T x r c ω v ∧ |(frame φ x (T.pos v)).re - s| ≤ 0.145 * r := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  simp only [frame_shifted, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero, width] at hb
  set X := (frame φ x (T.pos v)).re
  have h : |X - s| ≤ 0.145 * r := by linarith [hb.1]
  have ha := (abs_sub_abs_le_abs_sub X s).trans h
  have hb' := abs_sub_abs_le_abs_sub s X
  rw [abs_sub_comm s X] at hb'
  rw [hs, offset] at ha hb'
  have hhi : |X| ≤ 1.36 * r := by linarith
  refine ⟨⟨hc, ?_, band_upper hr' hhi (by linarith [hb.2])⟩, h⟩
  rw [← frame_norm φ x (T.pos v)]
  exact le_trans (by linarith) (Complex.abs_re_le_norm _)

/-- Even the first vertex of a vertical crossing is below the boundary,
since its first edge meets the bottom at height -1.35 r. -/
private lemma side_start {s : ℝ} {u v : T.V} (hr : 100 * T.dMax ≤ r)
    (hadj : T.G.Adj u v)
    (h : ∃ z ∈ closedSeg (T.pos u) (T.pos v),
      z ∈ rectBottomSide φ (shifted φ x s) (width r) (10 * width r)) :
    (frame φ x (T.pos u)).im ≤ 0 := by
  obtain ⟨z, hz, hb⟩ := h
  have him : (frame φ (shifted φ x s) z).im = -(10 * width r / 2) := hb.2
  rw [frame_shifted, Complex.sub_im, Complex.ofReal_im, sub_zero, width] at him
  have hd := (abs_le.mp (frame_close (segment_distances hadj hz).1 φ x).2).2
  linarith [T.dMax_nonneg]

set_option maxHeartbeats 500000 in
/-- Three aspect-ratio-ten rectangles suffice. The top crossing is
horizontal in the rotated frame and the two side crossings are vertical.
The assumption on the center says it lies on the boundary line. -/
theorem three_rects_subset_barrierEvent (T : PeriodicTriangulation) (φ : ℝ)
    (x : ℂ) (c : Bool) {r : ℝ} (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hr : 100 * T.dMax ≤ r) :
    let w := (27 / 100 : ℝ) * r
    let off := (1215 / 1000 : ℝ) * r
    let center := fun z : ℂ => x + Complex.exp (φ * Complex.I) * z
    let H := fun y : ℂ => {ω | HasColorCrossing T c (rotatedRect φ y (10 * w) w)
      (rectLeftSide φ y (10 * w) w) (rectRightSide φ y (10 * w) w) ω}
    let V := fun y : ℂ => {ω | HasColorCrossing T c (rotatedRect φ y w (10 * w))
      (rectBottomSide φ y w (10 * w)) (rectTopSide φ y w (10 * w)) ω}
    H (center ((off : ℂ) * Complex.I)) ∩ V (center (↑(-off) : ℂ)) ∩ V (center off) ⊆
      barrierEvent T φ x c r := by
  intro w off center H V
  rintro ω ⟨⟨⟨M, hlen, hw, hc, hi, hstart, hend⟩, hl⟩, hrgt⟩
  have hr' : 0 < r := by linarith [T.dMax_pos]
  have hw' : 0 ≤ w := by unfold w; positivity
  have hw10 : 0 ≤ 10 * w := by positivity
  have hoff : off = 9 * w / 2 := by unfold off w; ring
  have hoff' : 0 ≤ off := by linarith
  have hshift (z : ℂ) : Complex.exp (-(φ * Complex.I)) * center z =
      Complex.exp (-(φ * Complex.I)) * x + z := unrotate_shifted φ x z
  have hM : ∀ z ∈ M, inBand T x r c ω z ∧ 0 < (frame φ x (T.pos z)).im := by
    intro z hz
    refine top_position hr (hc z hz) (crossing_bounds ?_ ?_ hlen hw hi hstart hend z hz)
    · exact fun _ h => ⟨by rw [h.1, abs_neg, abs_of_nonneg (by linarith)], h.2⟩
    · exact fun _ h => ⟨by rw [h.1, abs_of_nonneg (by linarith)], h.2⟩
  have attach (s : ℝ) (hs : |s| = off) (hS : ω ∈ V (center s)) :
      ∃ (S : List T.V) (a u : T.V), IsVertexWalk T.G S ∧ a ∈ S ∧
        (frame φ x (T.pos a)).im ≤ 0 ∧
        (∀ z ∈ S, inBand T x r c ω z ∧ |(frame φ x (T.pos z)).re - s| ≤ 0.145 * r) ∧
        u ∈ M ∧ u ∈ S := by
    obtain ⟨S, hlenS, hwS, hcS, hiS, hbot, htop⟩ := hS
    have hspan := abs_le.mp hs.le
    obtain ⟨u, hu, huS⟩ := overlapping_rect_crossings_share_vertex T φ
      (c₁ := c) (c₂ := c) (ω₁ := ω) (ω₂ := ω) hw10 hw' hw' hw10
      (by simp only [hshift, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im,
          Complex.ofReal_re]; linarith only [hspan, hoff])
      (by simp only [hshift, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im,
          Complex.ofReal_re]; linarith only [hspan, hoff])
      (by simp only [hshift, Complex.add_im, Complex.mul_I_im, Complex.ofReal_im,
          Complex.ofReal_re]; linarith only [hoff, hw'])
      (by simp only [hshift, Complex.add_im, Complex.mul_I_im, Complex.ofReal_im,
          Complex.ofReal_re]; linarith only [hoff])
      hlen hw hi hstart hend hlenS hwS hiS hbot htop
    refine ⟨S, S[0]'(by omega), u, hwS, List.getElem_mem _,
      side_start (s := s) hr (hwS 0 (by omega)) hbot, ?_, hu, huS⟩
    intro z hz
    refine side_position hr hs (hcS z hz) (crossing_bounds ?_ ?_ hlenS hwS hiS hbot htop z hz)
    · exact fun _ h => ⟨h.1, by rw [h.2, abs_neg, abs_of_nonneg (by linarith)]⟩
    · exact fun _ h => ⟨h.1, by rw [h.2, abs_of_nonneg (by linarith)]⟩
  obtain ⟨L, a, u, wL, ha, ha₀, hL, hu, huL⟩ :=
    attach (-off) (by rw [abs_neg, abs_of_nonneg hoff']) hl
  obtain ⟨R, d, v, wR, hd, hd₀, hR, hv, hvR⟩ :=
    attach off (abs_of_nonneg hoff') hrgt
  refine joinSides hx wL hw wR ha hd ha₀ hd₀ ?_ hM ?_ hu huL hv hvR
  · intro z hz
    refine ⟨(hL z hz).1, ?_⟩
    have hupp := (abs_le.mp (hL z hz).2).2
    unfold off at hupp
    linarith only [hupp, hr']
  · intro z hz
    refine ⟨(hR z hz).1, ?_⟩
    have hlow := (abs_le.mp (hR z hz).2).1
    unfold off at hlow
    linarith only [hlow, hr']

/-- Apply Harris twice and then flip the finite intersection. This uses
only finite support of the input events. -/
private lemma three_event_lower (T : PeriodicTriangulation) {q : ℝ} (hq : 0 ≤ q)
    {A B C : Set (T.V → Bool)} {SA SB SC : Finset T.V}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C)
    (dA : DependsOnFinset A SA) (dB : DependsOnFinset B SB) (dC : DependsOnFinset C SC)
    (pA : q ≤ T.critMeasure.real A) (pB : q ≤ T.critMeasure.real B)
    (pC : q ≤ T.critMeasure.real C) :
    q ^ 3 ≤ T.critMeasure.real (A ∩ B ∩ C) ∧
    q ^ 3 ≤ T.critMeasure.real (flipConfig ⁻¹' (A ∩ B ∩ C)) := by
  classical
  let S := SA ∪ SB ∪ SC
  have dA' : DependsOnFinset A S := fun ω ω' h =>
    dA ω ω' fun v hv => h v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have dB' : DependsOnFinset B S := fun ω ω' h =>
    dB ω ω' fun v hv => h v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have dC' : DependsOnFinset C S := fun ω ω' h =>
    dC ω ω' fun v hv => h v (Finset.mem_union_right _ hv)
  have dAB : DependsOnFinset (A ∩ B) S :=
    fun ω ω' h => and_congr (dA' ω ω' h) (dB' ω ω' h)
  have dABC : DependsOnFinset (A ∩ B ∩ C) S :=
    fun ω ω' h => and_congr (dAB ω ω' h) (dC' ω ω' h)
  have pAB : q * q ≤ T.critMeasure.real (A ∩ B) :=
    (mul_le_mul pA pB hq measureReal_nonneg).trans
      (harris_fkg_upper T halfParam hA hB dA' dB')
  rw [critMeasure_flip_eq T dABC, and_self, pow_succ, sq]
  exact (mul_le_mul pAB pC hq measureReal_nonneg).trans
    (harris_fkg_upper T halfParam (hA.inter hB) hC dAB dC')

/-- At the given scale it suffices to know the horizontal black crossing
bound at ratio ten, uniformly in center and angle. The result works for
either color and every center on the boundary of the rotated half-plane. -/
theorem barrierEvent_lower_of_crossings (T : PeriodicTriangulation) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 100 * T.dMax ≤ r)
    (hcross : ∀ (θ : ℝ) (y : ℂ),
      let w := (27 / 100 : ℝ) * r
      q ≤ T.critMeasure.real (horizBlackCross T θ y (10 * w) w))
    (φ : ℝ) (x : ℂ) (c : Bool) (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0) :
    q ^ 3 ≤ T.critMeasure.real (barrierEvent T φ x c r) := by
  let w := (27 / 100 : ℝ) * r
  let off := (1215 / 1000 : ℝ) * r
  let y := shifted φ x ((off : ℂ) * Complex.I)
  let l := shifted φ x (↑(-off) : ℂ)
  let d := shifted φ x off
  have hv (z : ℂ) : q ≤ T.critMeasure.real (vertBlackCross T φ z w (10 * w)) := by
    rw [vertBlackCross_eq_horizBlackCross_rot]
    exact hcross _ z
  obtain ⟨hblack, hwhite⟩ := three_event_lower T hq
    (isUpperSet_horizBlackCross T φ y (10 * w) w)
    (isUpperSet_vertBlackCross T φ l w (10 * w))
    (isUpperSet_vertBlackCross T φ d w (10 * w))
    (dependsOnFinset_horizBlackCross T _ _ _ _)
    (dependsOnFinset_vertBlackCross T _ _ _ _)
    (dependsOnFinset_vertBlackCross T _ _ _ _)
    (hcross φ y) (hv l) (hv d)
  have : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure
    infer_instance
  cases c
  · rw [Set.preimage_inter, Set.preimage_inter, flipConfig_preimage_horizBlackCross,
      flipConfig_preimage_vertBlackCross, flipConfig_preimage_vertBlackCross] at hwhite
    exact hwhite.trans (measureReal_mono (three_rects_subset_barrierEvent T φ x false hx hr))
  · exact hblack.trans (measureReal_mono (three_rects_subset_barrierEvent T φ x true hx hr))

section RSW

variable (T : PeriodicTriangulation) {cRSW r₀ : ℝ → ℝ}
  (hrect : ∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
    cRSW ρ ≤ T.critMeasure.real (horizBlackCross T θ x (ρ * r) r) ∧
    T.critMeasure.real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
    cRSW ρ ≤ T.critMeasure.real (horizWhiteCross T θ x (ρ * r) r) ∧
    T.critMeasure.real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
    cRSW ρ ≤ T.critMeasure.real (vertBlackCross T θ x r (ρ * r)) ∧
    T.critMeasure.real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
    cRSW ρ ≤ T.critMeasure.real (vertWhiteCross T θ x r (ρ * r)) ∧
    T.critMeasure.real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ))

include hrect

/-- Explicit critical barrier bound using the rectangle clause of
`AllScalesRSWStatement`. The scale threshold ensures that the short side
of the three rectangles is at least `r₀ 10`. -/
theorem barrierEvent_lower_of_rsw (hq : 0 ≤ cRSW 10)
    (φ t : ℝ) (x : ℂ) (c : Bool) (r : ℝ)
    (hx : x = Complex.exp (φ * Complex.I) * (t : ℂ))
    (hr : max (100 * T.dMax) (100 / 27 * r₀ 10) ≤ r) :
    cRSW 10 ^ 3 ≤ T.critMeasure.real (barrierEvent T φ x c r) := by
  obtain ⟨hd, hs⟩ := max_le_iff.mp hr
  refine barrierEvent_lower_of_crossings T hq hd ?_ φ x c ?_
  · intro θ y
    exact (hrect 10 θ ((27 / 100 : ℝ) * r) y (by norm_num) (by linarith)).1
  · rw [hx, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul, Complex.ofReal_im]

/-- Uniformity in angle, center along the line, color and all sufficiently
large radii. Neither the circuit clause nor any order of crossings is needed. -/
theorem uniform_barrierEvent_lower (hq : ∀ ρ : ℝ, 0 < ρ →
    0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) :
    ∃ δ s : ℝ, 0 < δ ∧ δ < 1 ∧ 100 * T.dMax ≤ s ∧
      ∀ (φ t : ℝ) (x : ℂ) (c : Bool) (r : ℝ),
        x = Complex.exp (φ * Complex.I) * (t : ℂ) → s ≤ r →
        δ ≤ T.critMeasure.real (barrierEvent T φ x c r) := by
  obtain ⟨hp, hup⟩ := hq 10 (by norm_num)
  refine ⟨_, _, pow_pos hp 3, ?_, le_max_left _ _, barrierEvent_lower_of_rsw T hrect hp.le⟩
  exact (pow_le_pow_left₀ hp.le hup 3).trans_lt (by norm_num)

end RSW

end PercolationRSW.Annular
