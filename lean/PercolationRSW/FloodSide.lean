-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SwitchArrival

@[expose] public section

/-!
# Deterministic probes from the exterior side arms

For each side, intersect the exterior arm and the horizontal extension
with a transverse bar. Intersect that *same* extension with the descent.
The inner edges of the latter pair of rectangles agree exactly, so this
step uses the unpadded rectangle crossing theorem. Only afterwards do
we allow the one-edge padding for the bounds on actual sites.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.FloodSide

open SimpleGraph PeriodicTriangulation SwitchConstruction SwitchProbability FiveQuad
open SwitchArrival (X Y center horizontal vertical padded within inner lane_ports)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {c : Bool} {o : ℂ} {r R : ℝ}
  {ω ξ : T.V → Bool} {z x y u v : T.V} {k : List T.V}

def slot (c : Bool) : Fin 5 := if c then 0 else 3

def sx (T : PeriodicTriangulation) (o : ℂ) (c : Bool) (z : T.V) :=
  if c then X T o z else -X T o z

theorem sx_abs : |sx T o c z| = |X T o z| := by
  cases c <;> simp [sx]

def Side (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool) (z : T.V) : Prop :=
  (88*r/100 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧
    -(7*r/100) ≤ Y T o z ∧ Y T o z ≤ r/5) ∨
  (38*r/10 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧ |Y T o z| ≤ r/5) ∨
  (88*r/100 ≤ sx T o c z ∧ sx T o c z ≤ 107*r/100 ∧
    -(132*r/100) ≤ Y T o z ∧ Y T o z ≤ r/5)

/-- The portion up to the change of direction, including the entire
portion on the bar. -/
def Upper (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool) (z : T.V) : Prop :=
  (88*r/100 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧ |Y T o z| ≤ 7*r/100) ∨
    (38*r/10 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧ |Y T o z| ≤ r/5)

def Down (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool) (z : T.V) : Prop :=
  88*r/100 ≤ sx T o c z ∧ sx T o c z ≤ 107*r/100 ∧
    -(132*r/100) ≤ Y T o z ∧ Y T o z ≤ r/5

theorem Upper.side (h : Upper T o r c z) : Side T o r c z := by
  rcases h with ⟨ha, hb, hc⟩ | h
  · exact .inl ⟨ha, hb, (abs_le.mp hc).1, by linarith [(abs_le.mp hc).2, abs_nonneg (Y T o z)]⟩
  · exact .inr (.inl h)

theorem Down.side (h : Down T o r c z) : Side T o r c z := .inr (.inr h)

def left (c : Bool) (a b : ℝ) := if c then a else -b
def right (c : Bool) (a b : ℝ) := if c then b else -a

def extension (o : ℂ) (r : ℝ) (c : Bool) :=
  horizontal o (left c (9*r/10) (42*r/10)) (right c (9*r/10) (42*r/10))
    (-(r/20)) (r/20)

def bar (o : ℂ) (r : ℝ) (c : Bool) :=
  vertical o (left c (39*r/10) (41*r/10)) (right c (39*r/10) (41*r/10))
    (-(18*r/100)) (18*r/100)

def descent (o : ℂ) (r : ℝ) (c : Bool) :=
  vertical o (left c (9*r/10) (105*r/100)) (right c (9*r/10) (105*r/100))
    (-(13*r/10)) (15*r/100)

def boxes (o : ℂ) (r : ℝ) (c : Bool) : List Box :=
  [extension o r c, bar o r c, descent o r c]

@[simp] theorem boxes_length : (boxes o r c).length = 3 := rfl

theorem boxes_fit {B : Budget} (hk : 33 ≤ B.aspect) (hs : B.scale * B.aspect ≤ 36/100)
    (hr : 0 ≤ r) : ∀ a ∈ boxes o r c, Fits B r a := by
  intro a h
  have h₁ := mul_le_mul_of_nonneg_right hs hr
  have h₂ := mul_le_mul_of_nonneg_right hk hr
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> cases c <;>
    simp only [Fits, extension, bar, descent, horizontal, vertical, left, right, Bool.false_eq_true,
      ↓reduceIte, le_div_iff₀ B.aspect_pos, div_le_iff₀ B.aspect_pos] <;>
    constructor <;> linarith

/-! ## Retaining the crossing witnesses -/

structure Run (T : PeriodicTriangulation) (ξ : T.V → Bool)
    (o : ℂ) (l h b t : ℝ) (A D : Set ℂ) where
  path : List T.V
  len : 2 ≤ path.length
  walk : IsVertexWalk T.G path
  col : ∀ z ∈ path, ξ z = true
  inside : ∀ i : ℕ, 0 < i → ∀ hi : i + 1 < path.length,
    T.pos path[i] ∈ rotatedRect 0 (center o l h b t) (h-l) (t-b)
  first : ∃ z ∈ closedSeg (T.pos path[0]) (T.pos path[1]), z ∈ A
  last : ∃ z ∈ closedSeg (T.pos path[path.length-2]) (T.pos path[path.length-1]), z ∈ D

variable {l h b t : ℝ} {A D : Set ℂ}

private abbrev HRun (T : PeriodicTriangulation) (ξ : T.V → Bool) (o : ℂ) (l h b t : ℝ) :=
  Run T ξ o l h b t (rectLeftSide 0 (center o l h b t) (h-l) (t-b))
    (rectRightSide 0 (center o l h b t) (h-l) (t-b))

private abbrev VRun (T : PeriodicTriangulation) (ξ : T.V → Bool) (o : ℂ) (l h b t : ℝ) :=
  Run T ξ o l h b t (rectBottomSide 0 (center o l h b t) (h-l) (t-b))
    (rectTopSide 0 (center o l h b t) (h-l) (t-b))

private theorem horizontal_run (hc : ξ ∈ (horizontal o l h b t).cross T true) :
    Nonempty (HRun T ξ o l h b t) := by
  obtain ⟨k, hn, hw, hc, hi, hs, he⟩ := hc
  exact ⟨k, hn, hw, hc, hi, hs, he⟩

private theorem vertical_run (hc : ξ ∈ (vertical o l h b t).cross T true) :
    Nonempty (VRun T ξ o l h b t) := by
  have h' : ξ ∈ vertBlackCross T 0 (center o l h b t) (h-l) (t-b) := by
    rw [vertBlackCross_eq_horizBlackCross_rot, zero_add]
    exact hc
  obtain ⟨k, hn, hw, hc, hi, hs, he⟩ := h'
  exact ⟨k, hn, hw, hc, hi, hs, he⟩

namespace Run

variable (p : Run T ξ o l h b t A D)

private theorem nonempty : p.path ≠ [] :=
  List.ne_nil_of_length_pos (by have := p.len; omega)

private def start := p.path.head p.nonempty
private def stop := p.path.getLast p.nonempty
private def w : T.G.Walk p.start p.stop :=
  (walk_of_isVertexWalk _ p.nonempty p.walk).choose

private theorem eq : p.w.support = p.path :=
  (walk_of_isVertexWalk _ p.nonempty p.walk).choose_spec

private theorem endpoints :
    (∃ a ∈ A, ‖T.pos p.start-a‖ ≤ T.dMax) ∧ (∃ d ∈ D, ‖T.pos p.stop-d‖ ≤ T.dMax) := by
  obtain ⟨a, ha, ha'⟩ := p.first
  obtain ⟨d, hd, hd'⟩ := p.last
  have hn := p.len
  have e : T.G.Adj p.path[p.path.length-2] p.path[p.path.length-1] := by
    simpa only [show p.path.length-2+1 = p.path.length-1 by omega] using
      p.walk (p.path.length-2) (by omega)
  refine ⟨⟨a, ha', ?_⟩, ⟨d, hd', ?_⟩⟩
  · rw [start, List.head_eq_getElem]
    exact (Annular.edge_near (p.walk 0 (by omega)) ha).1
  · rw [stop, List.getLast_eq_getElem]
    exact (Annular.edge_near e hd).2

private theorem bounds
    (ha : A ⊆ rotatedRect 0 (center o l h b t) (h-l) (t-b))
    (hd : D ⊆ rotatedRect 0 (center o l h b t) (h-l) (t-b))
    (hz : z ∈ p.w.support) : padded T o l h b t z ∧ ξ z = true := by
  have near (v : T.V) {a : ℂ} (h₁ : a ∈ rotatedRect 0 (center o l h b t) (h-l) (t-b))
      (h₂ : ‖T.pos v - a‖ ≤ T.dMax) : padded T o l h b t v := by
    have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans h₂)
    have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans h₂)
    simp only [rotatedRect, Set.mem_ofPred_eq, center, Complex.ofReal_zero,
      zero_mul, neg_zero, Complex.exp_zero, one_mul, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, abs_le, X, Y, padded] at h₁ hx hy ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [p.eq] at hz
  refine ⟨?_, p.col z hz⟩
  have hn := p.len
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  by_cases h₀ : j = 0
  · subst j
    obtain ⟨a, ha', hdist⟩ := p.endpoints.1
    rw [start, List.head_eq_getElem] at hdist
    exact near _ (ha ha') hdist
  by_cases h₁ : j+1 < p.path.length
  · exact near _ (p.inside j (by omega) h₁) (by simpa using T.dMax_nonneg)
  have : j = p.path.length-1 := by omega
  subst j
  obtain ⟨d, hd', hdist⟩ := p.endpoints.2
  rw [stop, List.getLast_eq_getElem] at hdist
  exact near _ (hd hd') hdist

end Run

private theorem horizontal_bounds (p : HRun T ξ o l h b t) (hw : l ≤ h)
    (hz : z ∈ p.w.support) : padded T o l h b t z ∧ ξ z = true :=
  p.bounds (fun _ h => ⟨by rw [h.1, abs_neg, abs_of_nonneg (by linarith)], h.2⟩)
    (fun _ h => ⟨by rw [h.1, abs_of_nonneg (by linarith)], h.2⟩) hz

private theorem vertical_bounds (p : VRun T ξ o l h b t) (hw : b ≤ t)
    (hz : z ∈ p.w.support) : padded T o l h b t z ∧ ξ z = true :=
  p.bounds (fun _ h => ⟨h.1, by rw [h.2, abs_neg, abs_of_nonneg (by linarith)]⟩)
    (fun _ h => ⟨h.1, by rw [h.2, abs_of_nonneg (by linarith)]⟩) hz

private theorem vertical_ends (p : VRun T ξ o l h b t) :
    Y T o p.start ≤ b + T.dMax ∧ t - T.dMax ≤ Y T o p.stop := by
  obtain ⟨⟨a, ha, h₁⟩, ⟨d, hd, h₂⟩⟩ := p.endpoints
  have ha' := abs_le.mp ((Complex.abs_im_le_norm _).trans h₁)
  have hd' := abs_le.mp ((Complex.abs_im_le_norm _).trans h₂)
  simp [rectBottomSide, rectTopSide, center] at ha hd
  simp only [Y, Complex.sub_im] at ha' hd' ⊢
  constructor <;> linarith

/-- Closed-side inequalities suffice, including equality along one edge. -/
private theorem intersect {l' h' b' t' : ℝ} (p : HRun T ξ o l h b t) (q : VRun T ξ o l' h' b' t')
    (hx : l ≤ l') (hx' : h' ≤ h) (hy : b' ≤ b) (hy' : t ≤ t') (hl : l' ≤ h') (hb : b ≤ t) :
    ∃ z ∈ p.w.support, z ∈ q.w.support := by
  rw [p.eq, q.eq]
  exact overlapping_rect_crossings_share_vertex T 0
    (x₁ := center o l h b t) (x₂ := center o l' h' b' t') (c₁ := true) (c₂ := true)
    (ω₁ := ξ) (ω₂ := ξ) (a₁ := h-l) (b₁ := t-b) (a₂ := h'-l') (b₂ := t'-b')
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by simp [center]; linarith) (by simp [center]; linarith)
    (by simp [center]; linarith) (by simp [center]; linarith)
    p.len p.walk p.inside p.first p.last q.len q.walk q.inside q.first q.last

/-! ## Crossing the side lane -/

theorem lane (hr : 100*T.dMax ≤ r)
    (hz : z ∈ Aim.lane T (18*r/5) o (inner (slot c-1)))
    (hd : ‖T.pos z-o‖ ≤ 54*r/10) :
    35*r/10 ≤ sx T o c z ∧ |Y T o z| ≤ r/100 := by
  have h := lane_ports hr hz hd
  cases c
  · change X T o z ≤ -(35*r/10) ∧ |Y T o z| ≤ r/100 at h
    exact ⟨show 35*r/10 ≤ -X T o z by linarith [h.1], h.2⟩
  · exact h

/-- Follow the arm up to one edge before its first visit to radius 4.8r.
This prefix is entirely constrained by the inner angular window. -/
theorem lane_walk (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (route : Aim.Route T ω (18*r/5) R o (inner (slot c-1)) (slot c) k) :
    ∃ x y, ∃ p : T.G.Walk x y,
      sx T o c x ≤ 36*r/10 ∧ 47*r/10 ≤ sx T o c y ∧
      ∀ z ∈ p.support, z ∈ k ∧ |Y T o z| ≤ r/100 := by
  have hp := T.dMax_pos
  have hn := route.length
  have ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, hw⟩ := walk_of_isVertexWalk k ne route.walk
  have hstart : ‖T.pos (k.head ne)-o‖ < 18*r/5 := by
    rw [List.head_eq_getElem]
    exact route.start.2
  have hend : 48*r/10 ≤ ‖T.pos (k.getLast ne)-o‖ := by
    rw [List.getLast_eq_getElem]
    linarith [route.reaches]
  let far : Set T.V := {z | 48*r/10 ≤ ‖T.pos z-o‖}
  obtain ⟨z, hz, v, p, e, w', he, hpre⟩ := first_entry w
    (show k.head ne ∉ far from not_le.mpr (by linarith : ‖T.pos (k.head ne)-o‖ < 48*r/10))
    ⟨_, w.end_mem_support, hend⟩
  have sub (u) (hu : u ∈ p.support) : u ∈ k := by
    rw [← hw, he, Walk.mem_support_append_iff]
    exact .inl hu
  have band (u) (hu : u ∈ p.support) : 35*r/10 ≤ sx T o c u ∧ |Y T o u| ≤ r/100 := by
    apply lane hr (route.inside u (sub u hu)).2.1
    have h : ‖T.pos u-o‖ < 48*r/10 := lt_of_not_ge (hpre u hu)
    linarith
  refine ⟨_, _, p, ?_, ?_, fun u hu => ⟨sub _ hu, (band _ hu).2⟩⟩
  · refine (le_abs_self _).trans ?_
    rw [sx_abs]
    exact (Complex.abs_re_le_norm _).trans (by linarith)
  · obtain ⟨hx, hy⟩ := band v p.end_mem_support
    have hn : ‖T.pos v-o‖ ≤ |X T o v| + |Y T o v| := Complex.norm_le_abs_re_add_abs_im _
    rw [← sx_abs (c := c), abs_of_nonneg (by linarith : 0 ≤ sx T o c v)] at hn
    have ht := norm_add_le (T.pos z-T.pos v) (T.pos v-o)
    rw [sub_add_sub_cancel] at ht
    change 48*r/10 ≤ ‖T.pos z-o‖ at hz
    linarith [T.edge_dist_le_dMax e.symm]

/-- The same transverse-bar criterion applies to a bar obtained from
the auxiliary boxes or to a retained bar in a stopped trace. -/
theorem bar_meets (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (route : Aim.Route T ω (18*r/5) R o (inner (slot c-1)) (slot c) k)
    (q : T.G.Walk u v) (hu : Y T o u ≤ -(r/10)) (hv : r/10 ≤ Y T o v)
    (hq : ∀ z ∈ q.support, 38*r/10 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100) :
    ∃ z ∈ k, z ∈ q.support := by
  have hp := T.dMax_pos
  obtain ⟨x, y, p, hx, hy, h⟩ := lane_walk hr hR route
  have ht (z) (hz : z ∈ p.support) : -(r/10) ≤ Y T o z ∧ Y T o z ≤ r/10 := by
    obtain ⟨hl, hh⟩ := abs_le.mp (h z hz).2
    constructor <;> linarith
  cases c
  · simp only [sx, Bool.false_eq_true, ↓reduceIte] at hx hy hq
    obtain ⟨z, hz, hz'⟩ := SwitchArrival.meet p.reverse q
      (l := -(422*r/100)) (h := -(38*r/10)) (by linarith) (by linarith)
      (by linarith) (by linarith) hu hv
      (by simp only [Walk.support_reverse, List.mem_reverse]; exact ht)
      (by intro z hz; constructor <;> linarith [hq z hz])
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact ⟨z, (h z hz).1, hz'⟩
  · simp only [sx, ↓reduceIte] at hx hy hq
    obtain ⟨z, hz, hz'⟩ := SwitchArrival.meet p q
      (by linarith) (by linarith) (by linarith) (by linarith) hu hv ht hq
    exact ⟨z, (h z hz).1, hz'⟩

private theorem signed_pad {a d : ℝ}
    (hz : padded T o (left c a d) (right c a d) b t z) :
    a-T.dMax ≤ sx T o c z ∧ sx T o c z ≤ d+T.dMax ∧
      b-T.dMax ≤ Y T o z ∧ Y T o z ≤ t+T.dMax := by
  cases c
  · simp only [padded, left, right, sx, Bool.false_eq_true, ↓reduceIte] at hz ⊢
    exact ⟨by linarith, by linarith, hz.2.2⟩
  · exact hz

private abbrev Extension (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool)
    (ξ : T.V → Bool) :=
  HRun T ξ o (left c (9*r/10) (42*r/10)) (right c (9*r/10) (42*r/10)) (-(r/20)) (r/20)

private abbrev Bar (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool)
    (ξ : T.V → Bool) :=
  VRun T ξ o (left c (39*r/10) (41*r/10)) (right c (39*r/10) (41*r/10))
    (-(18*r/100)) (18*r/100)

private abbrev Descent (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool)
    (ξ : T.V → Bool) :=
  VRun T ξ o (left c (9*r/10) (105*r/100)) (right c (9*r/10) (105*r/100))
    (-(13*r/10)) (15*r/100)

private theorem extend_spec (hr : 100*T.dMax ≤ r) (p : Extension T o r c ξ)
    (hz : z ∈ p.w.support) :
    (88*r/100 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧ |Y T o z| ≤ 7*r/100) ∧
      ξ z = true := by
  have hp := T.dMax_pos
  obtain ⟨ha, hc⟩ := horizontal_bounds p (by cases c <;> simp [left, right] <;> linarith) hz
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signed_pad ha
  exact ⟨⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩, hc⟩

private theorem bar_spec (hr : 100*T.dMax ≤ r) (p : Bar T o r c ξ)
    (hz : z ∈ p.w.support) :
    (38*r/10 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧ |Y T o z| ≤ r/5) ∧
      ξ z = true := by
  have hp := T.dMax_pos
  obtain ⟨ha, hc⟩ := vertical_bounds p (by linarith) hz
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signed_pad ha
  exact ⟨⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩, hc⟩

private theorem descent_spec (hr : 100*T.dMax ≤ r) (p : Descent T o r c ξ)
    (hz : z ∈ p.w.support) : Down T o r c z ∧ ξ z = true := by
  have hp := T.dMax_pos
  obtain ⟨ha, hc⟩ := vertical_bounds p (by linarith) hz
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signed_pad ha
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, hc⟩

/-- The entire construction is in the auxiliary sample except for locating
the initial site on the actual exterior route. The switch from the extension
to the descent occurs at the shared site go. -/
theorem probe (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (route : Aim.Route T ω (18*r/5) R o (inner (slot c-1)) (slot c) k)
    (hξ : ξ ∈ rectangles T true (boxes o r c)) :
    ∃ start ∈ k, ∃ go last, ∃ p : T.G.Walk start go, ∃ q : T.G.Walk go last,
      38*r/10 ≤ sx T o c start ∧
      88*r/100 ≤ sx T o c go ∧ sx T o c go ≤ 107*r/100 ∧ |Y T o go| ≤ 7*r/100 ∧
      Y T o last ≤ -(125*r/100) ∧
      (∀ z ∈ p.support, Upper T o r c z ∧ ξ z = true) ∧
      (∀ z ∈ q.support, Down T o r c z ∧ ξ z = true) := by
  have hp := T.dMax_pos
  have he : ξ ∈ (extension o r c).cross T true := hξ _ (by simp [boxes])
  have hb : ξ ∈ (bar o r c).cross T true := hξ _ (by simp [boxes])
  have hd : ξ ∈ (descent o r c).cross T true := hξ _ (by simp [boxes])
  obtain ⟨e⟩ : Nonempty (Extension T o r c ξ) := horizontal_run he
  obtain ⟨a⟩ : Nonempty (Bar T o r c ξ) := vertical_run hb
  obtain ⟨d⟩ : Nonempty (Descent T o r c ξ) := vertical_run hd
  obtain ⟨ha₁, ha₂⟩ := vertical_ends a
  obtain ⟨start, hstart, hsa⟩ := bar_meets hr hR route a.w (by linarith) (by linarith)
    (fun z hz => ⟨(bar_spec hr a hz).1.1, (bar_spec hr a hz).1.2.1⟩)
  obtain ⟨u, hue, hua⟩ := intersect e a
    (by cases c <;> simp [left] <;> linarith)
    (by cases c <;> simp [right] <;> linarith) (by linarith) (by linarith)
    (by cases c <;> simp [left, right] <;> linarith) (by linarith)
  obtain ⟨go, hge, hgd⟩ := intersect e d
    (by cases c <;> simp [left]; linarith)
    (by cases c <;> simp [right]; linarith) (by linarith) (by linarith)
    (by cases c <;> simp [left, right] <;> linarith) (by linarith)
  obtain ⟨w, hw⟩ := within a.w hsa hua
  obtain ⟨f, hf⟩ := within e.w hue hge
  obtain ⟨h₁, h₂, _, _⟩ := (descent_spec hr d hgd).1
  refine ⟨start, hstart, go, d.start, w.append f, (d.w.takeUntil go hgd).reverse,
    (bar_spec hr a hsa).1.1, h₁, h₂, (extend_spec hr e hge).1.2.2,
    by linarith [(vertical_ends d).1], ?_, ?_⟩
  · intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · obtain ⟨hy, hc⟩ := bar_spec hr a (hw _ hz)
      exact ⟨.inr hy, hc⟩
    · obtain ⟨hy, hc⟩ := extend_spec hr e (hf _ hz)
      exact ⟨.inl hy, hc⟩
  · intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact descent_spec hr d (d.w.support_takeUntil_subset_support hgd hz)

/-! ## Bounds on the whole probe -/

/-- A single auxiliary walk that still identifies the turning site. -/
theorem combined (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R)
    (route : Aim.Route T ω (18*r/5) R o (inner (slot c-1)) (slot c) k)
    (hξ : ξ ∈ rectangles T true (boxes o r c)) :
    ∃ start ∈ k, ∃ last, ∃ w : T.G.Walk start last,
      38*r/10 ≤ sx T o c start ∧ Y T o last ≤ -(125*r/100) ∧
      (∀ z ∈ w.support, Side T o r c z ∧ ξ z = true) ∧
      ∃ go ∈ w.support, 88*r/100 ≤ sx T o c go ∧ sx T o c go ≤ 107*r/100 ∧
        |Y T o go| ≤ 7*r/100 := by
  obtain ⟨x, hx, g, y, p, q, he, hl, hr, hg, hy, hp, hq⟩ := probe hr hR route hξ
  refine ⟨x, hx, y, p.append q, he, hy, ?_, g, ?_, hl, hr, hg⟩
  · intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact ⟨(hp z hz).1.side, (hp z hz).2⟩
    · exact ⟨(hq z hz).1.side, (hq z hz).2⟩
  · exact (Walk.mem_support_append_iff ..).mpr (.inl p.end_mem_support)

theorem Side.bounds (h : Side T o r c z) (hr : 0 ≤ r) :
    88*r/100 ≤ sx T o c z ∧ sx T o c z ≤ 422*r/100 ∧
      -(132*r/100) ≤ Y T o z ∧ Y T o z ≤ r/5 := by
  rcases h with h | h | h
  · exact ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩
  · exact ⟨by linarith [h.1], h.2.1, by linarith [(abs_le.mp h.2.2).1], (abs_le.mp h.2.2).2⟩
  · exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

theorem Side.abs_X (h : Side T o r c z) (hr : 0 ≤ r) : 88*r/100 ≤ |X T o z| :=
  (h.bounds hr).1.trans ((le_abs_self _).trans_eq sx_abs)

theorem Side.near (h : Side T o r c z) (hr : 0 ≤ r) : ‖T.pos z-o‖ ≤ 45*r/10 := by
  have hx : |X T o z| = sx T o c z := by
    rw [← sx_abs (c := c), abs_of_nonneg (by linarith [(h.bounds hr).1] : 0 ≤ sx T o c z)]
  have ht : ‖T.pos z-o‖ ≤ |X T o z| + |Y T o z| := Complex.norm_le_abs_re_add_abs_im _
  rcases h with ⟨_, h₂, h₃, h₄⟩ | ⟨_, h₂, h₃⟩ | ⟨_, h₂, h₃, h₄⟩
  · linarith [show |Y T o z| ≤ r/5 from abs_le.mpr ⟨by linarith, h₄⟩]
  · linarith
  · linarith [show |Y T o z| ≤ 132*r/100 from abs_le.mpr ⟨h₃, by linarith⟩]

theorem Side.not_band (h : Side T o r c z) (hr : 0 < r) (d : Bool) :
    ¬ SwitchArrival.band T o r d z := by
  intro hz
  linarith [h.abs_X hr.le, SwitchArrival.band_abs hz hr.le]

/-- Every exterior lane visiting a side strip has the correct label. -/
theorem Side.lane_unique (h : Side T o r c z) (hr : 100*T.dMax ≤ r)
    {j : Fin 5} (hz : z ∈ Aim.lane T (18*r/5) o (inner (j-1))) : j = slot c := by
  have hp := T.dMax_pos
  have hr' : 0 ≤ r := by linarith
  have hp' := lane_ports hr hz (by linarith [h.near hr'])
  have hx := (h.bounds hr').1
  have hy := (h.bounds hr').2.2.2
  have hab := h.abs_X hr'
  cases c <;> fin_cases j <;> first
    | rfl
    | (norm_num [SwitchArrival.ports, sx] at hp' hx; linarith)

end
end PercolationRSW.FloodSide
