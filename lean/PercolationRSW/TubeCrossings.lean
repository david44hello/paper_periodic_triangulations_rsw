-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Tubes
public import PercolationRSW.RadialArmSeparation
public import PercolationRSW.OneArmJoin
public import PercolationRSW.PlanarCrossings

@[expose] public section

/-!
# From a disk chain to a lower bound for disjoint arms

Put a horizontal and a vertical rectangle at each center. The horizontal
crossing meets the vertical crossing at the next center, whatever the
direction of the step. Thus a single aspect ratio suffices. The disks
contain even the possible vertex overhangs at the ends of each path.
-/

namespace PercolationRSW.RadialArm

open MeasureTheory
open Annular (Link Bound edge_near link_of_list)

noncomputable section

variable {T : PeriodicTriangulation} {U : Set ℂ} {x y : ℂ} {r R s a b q : ℝ}
  {ω : T.V → Bool} {c : Bool} {p : unitInterval} {N : ℕ}

namespace Chain

def horizontal (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (s : ℝ) :=
  {ω | HasColorCrossing T c (rotatedRect 0 x (4*s) s)
    (rectLeftSide 0 x (4*s) s) (rectRightSide 0 x (4*s) s) ω}

def vertical (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (s : ℝ) :=
  {ω | HasColorCrossing T c (rotatedRect 0 x s (4*s))
    (rectBottomSide 0 x s (4*s)) (rectTopSide 0 x s (4*s)) ω}

def plus (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (s : ℝ) :=
  horizontal T c x s ∩ vertical T c x s

private theorem ends (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rectLeftSide 0 x a b ⊆ rotatedRect 0 x a b ∧ rectRightSide 0 x a b ⊆ rotatedRect 0 x a b ∧
    rectBottomSide 0 x a b ⊆ rotatedRect 0 x a b ∧ rectTopSide 0 x a b ⊆ rotatedRect 0 x a b :=
  ⟨fun _ h => ⟨by rw [h.1, abs_neg, abs_of_nonneg (by linarith)], h.2⟩,
    fun _ h => ⟨by rw [h.1, abs_of_nonneg (by linarith)], h.2⟩,
    fun _ h => ⟨h.1, by rw [h.2, abs_neg, abs_of_nonneg (by linarith)]⟩,
    fun _ h => ⟨h.1, by rw [h.2, abs_of_nonneg (by linarith)]⟩⟩

private theorem bound {L D : Set ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : L ⊆ rotatedRect 0 x a b) (hD : D ⊆ rotatedRect 0 x a b)
    (hq : 0 ≤ q) (hm : q ≤ (T.percMeasure p).real
      {ω | HasColorCrossing T c (rotatedRect 0 x a b) L D ω}) :
    Bound p c {ω | HasColorCrossing T c (rotatedRect 0 x a b) L D ω} q := by
  refine ⟨?_, ⟨_, dependsOnFinset_hasColorCrossing_rect T c 0 x a b ?_ ?_⟩, hq, hm⟩
  · rintro σ τ he ⟨l, hn, hw, hc, hi, hf, ht⟩
    exact ⟨l, hn, hw, fun z hz => he z (hc z hz), hi, hf, ht⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact fun _ h => rotatedRect_norm_le (hL h)
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact fun _ h => rotatedRect_norm_le (hD h)

theorem plus_bound (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hh : q ≤ (T.percMeasure p).real (horizontal T c x s))
    (hv : q ≤ (T.percMeasure p).real (vertical T c x s)) :
    Bound p c (plus T c x s) (q * q) := by
  have ha : 0 ≤ 4 * s := by positivity
  obtain ⟨hl, hr, _⟩ := ends (x := x) ha hs
  obtain ⟨_, _, hb, ht⟩ := ends (x := x) hs ha
  exact (bound ha hs hl hr hq hh).inter (bound hs ha hb ht hq hv)

private structure Span (T : PeriodicTriangulation) (c : Bool) (ω : T.V → Bool)
    (x : ℂ) (a b : ℝ) (L D : Set ℂ) (l : List T.V) : Prop where
  len : 2 ≤ l.length
  walk : IsVertexWalk T.G l
  color : ∀ v ∈ l, ω v = c
  inside : ∀ i : ℕ, 0 < i → ∀ hi : i+1 < l.length, T.pos l[i] ∈ rotatedRect 0 x a b
  first : ∃ z ∈ closedSeg (T.pos l[0]) (T.pos l[1]), z ∈ L
  last : ∃ z ∈ closedSeg (T.pos l[l.length-2]) (T.pos l[l.length-1]), z ∈ D

private abbrev H (T : PeriodicTriangulation) (c : Bool) (ω : T.V → Bool) (x : ℂ) (s : ℝ) :=
  Span T c ω x (4*s) s (rectLeftSide 0 x (4*s) s) (rectRightSide 0 x (4*s) s)

private abbrev V (T : PeriodicTriangulation) (c : Bool) (ω : T.V → Bool) (x : ℂ) (s : ℝ) :=
  Span T c ω x s (4*s) (rectBottomSide 0 x s (4*s)) (rectTopSide 0 x s (4*s))

private theorem Span.near {L D : Set ℂ} {l : List T.V} (h : Span T c ω x a b L D l)
    (hL : L ⊆ rotatedRect 0 x a b) (hD : D ⊆ rotatedRect 0 x a b)
    (hs : T.dMax ≤ s) (hab : a + b = 5 * s) :
    ∀ z ∈ l, ‖T.pos z - x‖ ≤ 5 * s := by
  intro z hz
  have hd := T.dMax_nonneg
  have hn := h.len
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  by_cases hf : i = 0
  · subst i
    obtain ⟨u, hu, hside⟩ := h.first
    have ht := dist_triangle (T.pos l[0]) u x
    simp only [dist_eq_norm] at ht
    linarith [(edge_near (h.walk 0 (by omega)) hu).1, rotatedRect_norm_le (hL hside)]
  by_cases ht : i+1 < l.length
  · linarith [rotatedRect_norm_le (h.inside i (by omega) ht)]
  · have ei : i = l.length-1 := by omega
    subst i
    obtain ⟨u, hu, hside⟩ := h.last
    have hstep : T.G.Adj l[l.length-2] l[l.length-1] := by
      simpa only [show l.length-2+1 = l.length-1 by omega] using h.walk (l.length-2) (by omega)
    have ht := dist_triangle (T.pos l[l.length-1]) u x
    simp only [dist_eq_norm] at ht
    linarith [(edge_near hstep hu).2, rotatedRect_norm_le (hD hside)]

private theorem meet {l k : List T.V} (hl : H T c ω x s l) (hk : V T c ω y s k)
    (hxy : ‖x - y‖ ≤ s) : ∃ z ∈ l, z ∈ k := by
  have hs := (norm_nonneg _).trans hxy
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hxy)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hxy)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  exact overlapping_rect_crossings_share_vertex T 0
    (show 0 ≤ 4*s by positivity) hs hs (show 0 ≤ 4*s by positivity)
    (x₁ := x) (x₂ := y) (c₁ := c) (c₂ := c) (ω₁ := ω) (ω₂ := ω)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    hl.len hl.walk hl.inside hl.first hl.last hk.len hk.walk hk.inside hk.first hk.last

theorem linked {f : ℕ → ℂ} (hs : T.dMax ≤ s)
    (hstep : ∀ i < N, ‖f (i+1) - f i‖ ≤ s)
    (hU : ∀ i ≤ N, ∀ z : ℂ, ‖z - f i‖ ≤ 5 * s → z ∈ U)
    (hall : ∀ i ≤ N, ω ∈ plus T c (f i) s) :
    ∃ u v : T.V, ‖T.pos u - f 0‖ ≤ 5*s ∧ ‖T.pos v - f N‖ ≤ 5*s ∧
      ∃ w : T.G.Walk u v, ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ U := by
  classical
  have hs' := T.dMax_nonneg.trans hs
  have ha : 0 ≤ 4*s := by positivity
  have spans (i : ℕ) (hi : i ≤ N) : ∃ l k, H T c ω (f i) s l ∧ V T c ω (f i) s k := by
    obtain ⟨⟨l, a,b,g,d,e,j⟩, k, h,o,u,p,q,t⟩ := hall i hi
    exact ⟨l, k, ⟨a,b,g,d,e,j⟩, ⟨h,o,u,p,q,t⟩⟩
  choose! l k h g using spans
  let τ := fun z => if T.pos z ∈ U then ω z else !c
  have near (i : ℕ) (hi : i ≤ N) := (h i hi).near (ends ha hs').1 (ends ha hs').2.1 hs (by ring)
  have col (i : ℕ) (hi : i ≤ N) : ∀ z ∈ l i, τ z = c :=
    fun z hz => (ite_eq_left (hU i hi _ (near i hi z hz))).trans ((h i hi).color z hz)
  have vert (i : ℕ) (hi : i ≤ N) : ∀ z ∈ k i, τ z = c :=
    fun z hz => (ite_eq_left (hU i hi _ ((g i hi).near (ends hs' ha).2.2.1
      (ends hs' ha).2.2.2 hs (by ring) z hz))).trans ((g i hi).color z hz)
  obtain ⟨u, hu, _⟩ := meet (h 0 (by omega)) (g 0 (by omega)) (by simpa using hs')
  have path : ∀ i ≤ N, ∀ v ∈ l i, Link T τ c u v := by
    intro i
    induction i with
    | zero => exact fun hi _ hv => link_of_list (h 0 hi).walk (col 0 hi) hu hv
    | succ i ih =>
      intro hi v hv
      obtain ⟨a, ha, ha'⟩ := meet (h i (by omega)) (g _ hi)
        (by rw [norm_sub_rev]; exact hstep i hi)
      obtain ⟨b, hb, hb'⟩ := meet (h _ hi) (g _ hi) (by simpa using hs')
      exact ((ih (by omega) _ ha).trans (link_of_list (g _ hi).walk (vert _ hi) ha' hb')).trans
        (link_of_list (h _ hi).walk (col _ hi) hb hv)
  obtain ⟨v, hv, _⟩ := meet (h N le_rfl) (g N le_rfl) (by simpa using hs')
  obtain ⟨w, hw⟩ := path N le_rfl v hv
  refine ⟨u, v, near 0 (by omega) _ hu, near N le_rfl _ hv, w, ?_⟩
  intro z hz
  have he := hw z hz
  dsimp [τ] at he
  split at he
  · exact ⟨he, by assumption⟩
  · cases c <;> simp at he

/-- Every prefix is an intersection of events monotone in the same color. -/
theorem all_bound {f : ℕ → ℂ}
    (h : ∀ i ≤ N, Bound p c (plus T c (f i) s) q) :
    Bound p c {ω | ∀ i ≤ N, ω ∈ plus T c (f i) s} (q ^ (N+1)) := by
  induction N with
  | zero =>
    simpa using h 0 le_rfl
  | succ n ih =>
    have he : {ω | ∀ i ≤ n+1, ω ∈ plus T c (f i) s} =
        {ω | ∀ i ≤ n, ω ∈ plus T c (f i) s} ∩ plus T c (f (n+1)) s := by
      ext ω
      refine ⟨fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩, ?_⟩
      rintro ⟨h, ht⟩ i hi
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact ht
      · exact h i (by omega)
    rw [he, pow_succ]
    exact (ih fun i hi => h i (by omega)).inter (h _ le_rfl)

theorem lower_of_boxes (chain : Chain U x r R s N) (hs : T.dMax ≤ s) (hrR : r ≤ R)
    (hq : 0 ≤ q) (hbox : ∀ y : ℂ, q ≤ (T.percMeasure p).real (horizontal T c y s) ∧
      q ≤ (T.percMeasure p).real (vertical T c y s)) :
    (q * q) ^ (N+1) ≤ (T.percMeasure p).real (event T U c x r R) := by
  obtain ⟨f, hf, ht, hstep, hd⟩ := chain
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have h := all_bound (N := N) (f := f) (fun i _ => plus_bound
    (T.dMax_nonneg.trans hs) hq (hbox (f i)).1 (hbox (f i)).2)
  refine h.lower.trans (measureReal_mono ?_)
  intro ω hω
  obtain ⟨u, v, hu, hv, w, hw⟩ := linked hs hstep hd hω
  refine of_walk w hrR hw ?_ ?_
  · have hdist := dist_triangle (T.pos u) (f 0) x
    simp only [dist_eq_norm] at hdist
    linarith
  · have hdist := dist_triangle (f N) (T.pos v) x
    simp only [dist_eq_norm] at hdist
    rw [norm_sub_rev (f N) (T.pos v)] at hdist
    linarith

theorem lower_of_rsw {rStar L₀ : ℝ} {profile : ℝ → ℝ}
    (chain : Chain U x r R s N) (hrR : r ≤ R)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ profile)
    (hs : rStar ≤ s) (hL : 4*s ≤ L₀) :
    (profile 4 * profile 4) ^ (N+1) ≤ (T.percMeasure p).real (event T U c x r R) := by
  obtain ⟨hm, hc, hbox⟩ := hrsw
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hd := T.dMax_pos
  refine chain.lower_of_boxes (by linarith) hrR (hc 4 (by norm_num)).1.le ?_
  intro y
  have h := fun θ => hbox 4 s θ y (by norm_num) hs (by linarith) (by linarith) hL
  cases c
  · refine ⟨(h 0).2.2.1, ?_⟩
    change profile 4 ≤ (T.percMeasure p).real (vertWhiteCross T 0 y s (4*s))
    rw [← flipConfig_preimage_vertBlackCross, vertBlackCross_eq_horizBlackCross_rot,
      flipConfig_preimage_horizBlackCross]
    exact (h _).2.2.1
  · refine ⟨(h 0).1, ?_⟩
    change profile 4 ≤ (T.percMeasure p).real (vertBlackCross T 0 y s (4*s))
    rw [vertBlackCross_eq_horizBlackCross_rot]
    exact (h _).1

end Chain

end

end PercolationRSW.RadialArm
