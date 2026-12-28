-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SwitchProbability
public import PercolationRSW.FiveApproach

@[expose] public section

/-! # The upper arrivals from two actual rectangle crossings per arm

Coordinates are relative to the center of the exterior mouths. The two
boxes for each arm are a long vertical crossing and a short horizontal
bar. Both are tested in the auxiliary sample. Only the part down to the
first hit of the cut is retained.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.SwitchArrival

open SimpleGraph PeriodicTriangulation FiveArmSwitch SwitchConstruction SwitchProbability
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {c : Bool} {ω ξ : T.V → Bool}
  {x y z u v : T.V} {o : ℂ} {l h b t r : ℝ}

/-! ## Translated rectangles, including the two endpoint edges -/

def X (T : PeriodicTriangulation) (o : ℂ) (z : T.V) := (T.pos z - o).re
def Y (T : PeriodicTriangulation) (o : ℂ) (z : T.V) := (T.pos z - o).im

def center (o : ℂ) (l h b t : ℝ) : ℂ :=
  o + ⟨(l+h)/2, (b+t)/2⟩

def horizontal (o : ℂ) (l h b t : ℝ) : Box :=
  ⟨center o l h b t, 0, h-l, t-b⟩

def vertical (o : ℂ) (l h b t : ℝ) : Box :=
  ⟨center o l h b t, Real.pi/2, t-b, h-l⟩

def padded (T : PeriodicTriangulation) (o : ℂ) (l h b t : ℝ) (z : T.V) : Prop :=
  l - T.dMax ≤ X T o z ∧ X T o z ≤ h + T.dMax ∧
  b - T.dMax ≤ Y T o z ∧ Y T o z ≤ t + T.dMax

private theorem near (z : T.V) {a : ℂ}
    (hd : ‖T.pos z - a‖ ≤ T.dMax) :
    -T.dMax ≤ X T o z - (a-o).re ∧ X T o z - (a-o).re ≤ T.dMax ∧
    -T.dMax ≤ Y T o z - (a-o).im ∧ Y T o z - (a-o).im ≤ T.dMax := by
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  simp only [X, Y, Complex.sub_re, Complex.sub_im] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem narrow {a : ℂ}
    (ha : a ∈ rotatedRect 0 (center o l h b t) (h-l) (t-b)) :
    l ≤ (a-o).re ∧ (a-o).re ≤ h ∧ b ≤ (a-o).im ∧ (a-o).im ≤ t := by
  simp only [rotatedRect, Set.mem_ofPred_eq, center, Complex.ofReal_zero,
    zero_mul, neg_zero, Complex.exp_zero, one_mul, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, abs_le] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem pad {a : ℂ} (ha : a ∈ rotatedRect 0 (center o l h b t) (h-l) (t-b))
    (hd : ‖T.pos z - a‖ ≤ T.dMax) : padded T o l h b t z := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := narrow ha
  obtain ⟨g₁, g₂, g₃, g₄⟩ := near (o := o) z hd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The geometric estimates used for either orientation. -/
private theorem extract {L R : Set ℂ}
    (hl : L ⊆ rotatedRect 0 (center o l h b t) (h-l) (t-b))
    (hr : R ⊆ rotatedRect 0 (center o l h b t) (h-l) (t-b))
    (hc : HasColorCrossing T c (rotatedRect 0 (center o l h b t) (h-l) (t-b)) L R ξ) :
    ∃ x y, ∃ w : T.G.Walk x y,
      (∃ a ∈ L, ‖T.pos x-a‖ ≤ T.dMax) ∧ (∃ a ∈ R, ‖T.pos y-a‖ ≤ T.dMax) ∧
      ∀ z ∈ w.support, padded T o l h b t z ∧ ξ z = c := by
  obtain ⟨k, hn, hw, hcol, hi, ⟨a, ha, ha'⟩, ⟨d, hd, hd'⟩⟩ := hc
  have h₁ := (Annular.edge_near (hw 0 (by omega)) ha).1
  have step : T.G.Adj k[k.length-2] k[k.length-1] := by
    simpa only [show k.length - 2 + 1 = k.length - 1 by omega] using hw (k.length-2) (by omega)
  have h₂ := (Annular.edge_near step hd).2
  obtain ⟨w, he⟩ := walk_of_isVertexWalk k (List.ne_nil_of_length_pos (by omega)) hw
  refine ⟨_, _, w, ⟨a, ha', by rwa [List.head_eq_getElem]⟩,
    ⟨d, hd', by rwa [List.getLast_eq_getElem]⟩, ?_⟩
  rw [he]
  intro z hz
  refine ⟨?_, hcol _ hz⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  by_cases hj₀ : j = 0
  · subst j
    exact pad (hl ha') h₁
  by_cases hj₁ : j+1 < k.length
  · exact pad (hi j (by omega) hj₁) (by simpa using T.dMax_nonneg)
  · have : j = k.length-1 := by omega
    subst j
    exact pad (hr hd') h₂

theorem horizontal_walk (hl : l ≤ h) (_hb : b ≤ t)
    (hc : ξ ∈ (horizontal o l h b t).cross T c) :
    ∃ x y, ∃ w : T.G.Walk x y, X T o x ≤ l + T.dMax ∧ h - T.dMax ≤ X T o y ∧
      ∀ z ∈ w.support, padded T o l h b t z ∧ ξ z = c := by
  obtain ⟨x, y, w, ⟨a, ha, hax⟩, ⟨d, hd, hdy⟩, hw⟩ :=
    extract (T := T) (o := o) (l := l) (h := h) (b := b) (t := t) (c := c) (ξ := ξ)
      (L := rectLeftSide 0 (center o l h b t) (h-l) (t-b))
      (R := rectRightSide 0 (center o l h b t) (h-l) (t-b))
      (fun _ h => ⟨by rw [h.1, abs_neg, abs_of_nonneg (by linarith)], h.2⟩)
      (fun _ h => ⟨by rw [h.1, abs_of_nonneg (by linarith)], h.2⟩) hc
  have h₁ := (near (o := o) x hax).2.1
  have h₂ := (near (o := o) y hdy).1
  simp [rectLeftSide, rectRightSide, center] at ha hd
  simp only [Complex.sub_re] at h₁ h₂
  exact ⟨_, _, w, by linarith, by linarith, hw⟩

theorem vertical_walk (_hl : l ≤ h) (hb : b ≤ t)
    (hc : ξ ∈ (vertical o l h b t).cross T c) :
    ∃ x y, ∃ w : T.G.Walk x y, Y T o x ≤ b + T.dMax ∧ t - T.dMax ≤ Y T o y ∧
      ∀ z ∈ w.support, padded T o l h b t z ∧ ξ z = c := by
  have hc' : HasColorCrossing T c (rotatedRect 0 (center o l h b t) (h-l) (t-b))
      (rectBottomSide 0 (center o l h b t) (h-l) (t-b))
      (rectTopSide 0 (center o l h b t) (h-l) (t-b)) ξ := by
    cases c
    · change ξ ∈ vertWhiteCross T 0 _ _ _
      rw [← flipConfig_preimage_vertBlackCross, vertBlackCross_eq_horizBlackCross_rot,
        flipConfig_preimage_horizBlackCross, zero_add]
      exact hc
    · change ξ ∈ vertBlackCross T 0 _ _ _
      rw [vertBlackCross_eq_horizBlackCross_rot, zero_add]
      exact hc
  obtain ⟨x, y, w, ⟨a, ha, hax⟩, ⟨d, hd, hdy⟩, hw⟩ :=
    extract (o := o) (l := l) (h := h) (b := b) (t := t)
      (L := rectBottomSide 0 (center o l h b t) (h-l) (t-b))
      (R := rectTopSide 0 (center o l h b t) (h-l) (t-b))
      (fun _ h => ⟨h.1, by rw [h.2, abs_neg, abs_of_nonneg (by linarith)]⟩)
      (fun _ h => ⟨h.1, by rw [h.2, abs_of_nonneg (by linarith)]⟩) hc'
  have h₁ := (near (o := o) x hax).2.2.2
  have h₂ := (near (o := o) y hdy).2.2.1
  simp [rectBottomSide, rectTopSide, center] at ha hd
  simp only [Complex.sub_im] at h₁ h₂
  exact ⟨_, _, w, by linarith, by linarith, hw⟩

/-- Piecewise linear interpolation of a nonconstant walk. -/
private theorem curve (p : T.G.Walk x y) (hne : x ≠ y) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = T.pos x ∧ γ 1 = T.pos y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a ∈ p.support, ∃ b ∈ p.support,
        T.G.Adj a b ∧ γ t ∈ closedSeg (T.pos a) (T.pos b) := by
  have hl : 2 ≤ p.support.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons h p => simp [Walk.length_support]
  let pts := p.support.map T.pos
  have hn : 2 ≤ pts.length := by simpa [pts] using hl
  refine ⟨plCurve pts, plCurve_continuousOn pts hn, ?_, ?_, ?_⟩
  · rw [plCurve_zero pts hn]
    simp [pts]
  · rw [plCurve_one pts hn]
    simp [pts, Walk.length_support]
  · intro s hs
    obtain ⟨i, hi, he⟩ := plCurve_mem_seg pts hn hs
    have hi' : i + 1 < p.support.length := by simpa [pts] using hi
    refine ⟨_, List.getElem_mem (show i < p.support.length by omega),
      _, List.getElem_mem hi', (List.isChain_iff_getElem.mp p.isChain_adj_support) i hi', ?_⟩
    simpa [pts] using he

private theorem convex_interval {a d s : ℝ} (ha : l ≤ a ∧ a ≤ h) (hd : l ≤ d ∧ d ≤ h)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : l ≤ (1-s)*a + s*d ∧ (1-s)*a + s*d ≤ h := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hs'), mul_le_mul_of_nonneg_left hd.1 hs]
  · linarith [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hs'), mul_le_mul_of_nonneg_left hd.2 hs]

/-- Translated strip intersection. No condition on the parallel coordinates
in the interiors of the walks is needed. -/
theorem meet (p : T.G.Walk x y) (q : T.G.Walk u v) (hl : l < h) (hb : b < t)
    (hx : X T o x ≤ l) (hy : h ≤ X T o y)
    (hu : Y T o u ≤ b) (hv : t ≤ Y T o v)
    (hp : ∀ z ∈ p.support, b ≤ Y T o z ∧ Y T o z ≤ t)
    (hq : ∀ z ∈ q.support, l ≤ X T o z ∧ X T o z ≤ h) :
    ∃ z ∈ p.support, z ∈ q.support := by
  obtain ⟨f, hf, hf₀, hf₁, hpf⟩ := curve p (by rintro rfl; linarith)
  obtain ⟨g, hg, hg₀, hg₁, hqg⟩ := curve q (by rintro rfl; linarith)
  simp only [X, Y, Complex.sub_re, Complex.sub_im, le_sub_iff_add_le,
    sub_le_iff_le_add] at hx hy hu hv hp hq
  have hH (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      b+o.im ≤ (f s).im ∧ (f s).im ≤ t+o.im := by
    obtain ⟨a, ha, d, hd, _, j, hj, hj', e⟩ := hpf s hs
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact convex_interval (hp _ ha) (hp _ hd) hj hj'
  have hV (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      l+o.re ≤ (g s).re ∧ (g s).re ≤ h+o.re := by
    obtain ⟨a, ha, d, hd, _, j, hj, hj', e⟩ := hqg s hs
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact convex_interval (hq _ ha) (hq _ hd) hj hj'
  obtain ⟨s, hs, j, hj, eq⟩ := continuous_crossings_intersect hf hg hH
    (by rwa [hf₀] : (f 0).re ≤ l+o.re) (by rwa [hf₁] : h+o.re ≤ (f 1).re)
    hV (by rwa [hg₀]) (by rwa [hg₁])
  obtain ⟨a, ha, d, hd, had, h₁⟩ := hpf s hs
  obtain ⟨m, hm, n, hn, hmn, h₂⟩ := hqg j hj
  by_contra! hne
  have ne {a m} (ha : a ∈ p.support) (hm : m ∈ q.support) : a ≠ m :=
    fun e => hne a ha (e.symm ▸ hm)
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints had hmn
    (ne ha hm) (ne ha hn) (ne hd hm) (ne hd hn)) (eq ▸ h₁) h₂

/-! ## Upper regions after the middle exploration -/

variable {P : Patch T} {M : Basin T}

def rim (P : Patch T) : Set T.V := {x | ∃ k < P.n, P.B k = x}

theorem mem_rim {k : ℕ} (hk : k < P.cyc.length) : P.cyc[k] ∈ rim P :=
  ⟨k, hk, by simp [Patch.B, Disk.boundaryAt, Nat.mod_eq_of_lt hk]⟩

/-- At a vertex off the boundary cycle all incident facial barycenters
have the same winding as the vertex. -/
private theorem incident {a : T.F} {j : Fin 3} (h : T.triVerts a j = x)
    (hx : x ∉ rim P) :
    windingSum (P.cyc.map T.pos) (T.barycenter a) =
      windingSum (P.cyc.map T.pos) (T.pos x) := by
  have hn := P.simple.1
  let γ (s : ℝ) := ((1 - s : ℝ) : ℂ) * T.barycenter a + (s : ℂ) * T.pos x
  have op (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) : γ s ∈ openTriangle (T.triPos a) := by
    have h₀ : 0 < (1-s)/3 := by linarith
    have h₁ : 0 < (1-s)/3 + s := by linarith
    unfold γ
    rw [← h]
    fin_cases j
    · exact ⟨(1-s)/3+s,(1-s)/3,(1-s)/3,h₁,h₀,h₀,by ring,
        by simp only [barycenter, triBarycenter, triPos]; push_cast; ring⟩
    · exact ⟨(1-s)/3,(1-s)/3+s,(1-s)/3,h₀,h₁,h₀,by ring,
        by simp only [barycenter, triBarycenter, triPos]; push_cast; ring⟩
    · exact ⟨(1-s)/3,(1-s)/3,(1-s)/3+s,h₀,h₀,h₁,by ring,
        by simp only [barycenter, triBarycenter, triPos]; push_cast; ring⟩
  have havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (P.cyc.map T.pos).length,
      γ s ∉ closedSeg (P.cyc.map T.pos)[i.val]
        ((P.cyc.map T.pos)[(i.val+1) % (P.cyc.map T.pos).length]'(Nat.mod_lt _ (by simp; omega))) := by
    intro s hs i
    simp only [List.length_map, List.getElem_map]
    have hi : i.val < P.cyc.length := by simpa using i.isLt
    have he := P.simple.2.2 ⟨i.val, hi⟩
    rcases hs.2.eq_or_lt with rfl | hlt
    · simp only [γ, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      rintro ⟨d, hd, hd', hpos⟩
      rcases hd.eq_or_lt with rfl | h₀
      · simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
          add_zero] at hpos
        exact hx ((T.pos_injective hpos).symm ▸ mem_rim hi)
      rcases hd'.eq_or_lt with rfl | h₁
      · simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
          one_mul] at hpos
        exact hx ((T.pos_injective hpos).symm ▸ mem_rim (Nat.mod_lt _ (by omega)))
      exact T.not_vertex_in_openSeg he h ⟨d, h₀, h₁, hpos⟩
    · exact Set.disjoint_left.mp (T.openTriangle_disjoint_closedSeg a he) (op s hs.1 hlt)
  have he := windingSum_const_on_path (P.cyc.map T.pos) (by simp; omega)
    (by fun_prop : ContinuousOn γ (Set.Icc 0 1)) havoid
  simpa [γ] using he

/-- Every edge out of a nonboundary site in a patch is an edge of that patch.
This also handles the edge on which a vertical path first hits the cut. -/
theorem interior_step (hx : x ∈ P.disk.vertices) (ho : x ∉ rim P) (e : T.G.Adj x y) :
    P.disk.graph.Adj x y ∧ y ∈ P.disk.vertices := by
  obtain ⟨a, ha, j, hj⟩ := (T.mem_vertsOfFaces_iff P.faces _).mp hx
  obtain ⟨⟨f,k⟩, ⟨hk,hk'⟩, _⟩ := T.edge_two_faces e
  have hf : f ∈ P.faces := by
    rw [T.mem_interiorFaces_iff P.simple, incident hk ho, ← incident hj ho]
    exact (T.mem_interiorFaces_iff P.simple a).mp ha
  exact ⟨(T.mem_edgesOfFaces_iff P.faces _).mpr ⟨f,hf,k,by rw [hk, hk']⟩,
    (T.mem_vertsOfFaces_iff P.faces _).mpr ⟨f,hf,k+2,hk'⟩⟩

/-- Any queried vertex in the middle is linked to the bottom by a walk
that avoids the selected path except possibly at its initial vertex. -/
theorem below {i : M.Index} (hi : ω ∈ (M.record i).event)
    (hx : x ∈ (M.record i).seen) :
    ∃ y ∈ M.bottom, ∃ p : M.P.disk.graph.Walk x y,
      ∀ z ∈ p.support, z ∈ M.P.disk.vertices ∧ (z = x ∨ z ∉ (M.path i).support) := by
  have known (a : T.V) (ha : a ∈ i.val) :
      ∃ y ∈ M.bottom, ∃ w : M.P.disk.graph.Walk a y,
        ∀ z ∈ w.support, z ∈ M.P.disk.vertices ∧ z ∉ (M.path i).support := by
    have hc : a ∈ Flood.cluster M.P.disk M.bottom false ω := by
      rw [show Flood.cluster M.P.disk M.bottom false ω = i.val from hi]
      exact ha
    obtain ⟨y, hy, w, hw⟩ := Flood.mem_cluster.mp hc
    refine ⟨y, hy, w, fun z hz => ⟨(hw z hz).1, fun h => ?_⟩⟩
    cases ((M.path_spec hi z h).2.1.symm.trans (hw z hz).2.2)
  obtain ⟨hd, h⟩ := Finset.mem_filter.mp hx
  rcases h with h | h | ⟨a, ha, e⟩
  · exact ⟨x, h, .nil, by simpa using hd⟩
  · obtain ⟨y, hy, w, hw⟩ := known x h
    exact ⟨y, hy, w, fun z hz => ⟨(hw z hz).1, .inr (hw z hz).2⟩⟩
  · obtain ⟨y, hy, w, hw⟩ := known a ha
    refine ⟨y, hy, .cons e w, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hd, .inl rfl⟩
    · exact ⟨(hw z hz).1, .inr (hw z hz).2⟩

/-- In particular, an approach from the top which has yet to touch the
selected path visits no site queried by the middle exploration. -/
theorem fresh_from_top {i : M.Index} (hi : ω ∈ (M.record i).event)
    {k : ℕ} (hk : 0 < k) (hk' : k < M.h) (w : M.P.disk.graph.Walk (M.P.B k) x)
    (hw : ∀ z ∈ w.support, z ∈ M.P.disk.vertices ∧ z ∉ (M.path i).support) :
    x ∉ (M.record i).seen := by
  intro hx
  obtain ⟨_, ⟨j, ⟨hj, hj'⟩, rfl⟩, q, hq⟩ := below hi hx
  have := M.room
  have hm := Disk.pathsMeet_of_cycle M.P.simple M.P.ccw 0 hk hk' hj
    (show j ≤ M.P.n by omega)
  obtain ⟨z, hz, hz'⟩ := hm.walks (M.path i) (w.append q)
    (fun z h => (M.path_spec hi z h).1) (by
      intro z h
      rw [Walk.mem_support_append_iff] at h
      exact h.elim (fun h => (hw z h).1) (fun h => (hq z h).1))
  rw [Walk.mem_support_append_iff] at hz'
  rcases hz' with h | h
  · exact (hw z h).2 hz
  · have he := (hq z h).2.resolve_right (by simpa using hz)
    exact (hw x w.end_mem_support).2 (he ▸ hz)

/-- A top approach may repeatedly enter and leave the patch. Its last
entry starts a walk of the kind needed by fresh_from_top. -/
theorem fresh_strip {i : M.Index} (hi : ω ∈ (M.record i).event)
    (w : T.G.Walk x y) (hx : x ∉ M.P.disk.vertices)
    (hw : ∀ z ∈ w.support, z ∉ (M.path i).support)
    (hb : ∀ z ∈ w.support, z ∈ rim M.P → ∃ k, 0 < k ∧ k < M.h ∧ M.P.B k = z) :
    ∀ z ∈ w.support, z ∉ (M.record i).seen := by
  let Good (v : T.V) := v ∈ M.P.disk.vertices →
    ∃ k, 0 < k ∧ k < M.h ∧ ∃ q : M.P.disk.graph.Walk (M.P.B k) v,
      ∀ u ∈ q.support, u ∈ M.P.disk.vertices ∧ u ∉ (M.path i).support
  have start : Good x := fun h => (hx h).elim
  clear hx
  induction w with
  | nil =>
    intro v hv h
    rw [List.mem_singleton.mp hv] at h
    obtain ⟨k, h₁, h₂, q, hq⟩ := start (Finset.mem_filter.mp h).1
    exact fresh_from_top hi h₁ h₂ q hq h
  | @cons a b z e w ih =>
    have sub : ∀ u ∈ w.support, u ∈ (Walk.cons e w).support :=
      fun _ hu => List.mem_cons_of_mem _ hu
    have next : Good b := by
      intro h
      have hn := hw b (sub b w.start_mem_support)
      by_cases hm : b ∈ rim M.P
      · obtain ⟨k, hk, hk', rfl⟩ := hb b (sub b w.start_mem_support) hm
        exact ⟨k, hk, hk', .nil, by simpa using And.intro h hn⟩
      obtain ⟨ha, ha'⟩ := interior_step h hm e.symm
      obtain ⟨k, hk, hk', q, hq⟩ := start ha'
      refine ⟨k, hk, hk', q.concat ha.symm, fun u hu => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hq u hu
      · exact ⟨h, hn⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · intro h
      obtain ⟨k, h₁, h₂, q, hq⟩ := start (Finset.mem_filter.mp h).1
      exact fresh_from_top hi h₁ h₂ q hq h
    · exact ih (fun u hu => hw u (sub u hu)) (fun u hu => hb u (sub u hu)) next v hv

/-! ## The two vertical strips -/

def axis (c : Bool) (r : ℝ) := if c then 45*r/100 else -(45*r/100)

theorem axis_abs (c : Bool) (hr : 0 ≤ r) : |axis c r| = 45*r/100 := by
  cases c <;> simp [axis] <;> positivity

/-- A connected strip covering both padded rectangles, leaving space
to the side reveals even at the bottom. -/
def band (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool) (z : T.V) : Prop :=
  |X T o z - axis c r| ≤ 33*r/100 ∧ -(8*r/10) ≤ Y T o z ∧ Y T o z ≤ 45*r/10

theorem band_abs (hz : band T o r c z) (hr : 0 ≤ r) : |X T o z| ≤ 78*r/100 := by
  have ht := abs_add_le (X T o z - axis c r) (axis c r)
  rw [sub_add_cancel, axis_abs c hr] at ht
  linarith [hz.1]

theorem band_near (hz : band T o r c z) (hr : 0 ≤ r) : ‖T.pos z-o‖ ≤ 53*r/10 := by
  have hv : |Y T o z| ≤ 45*r/10 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
  have h := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (band_abs hz hr) hv)
  linarith

theorem band_apart (hr : 0 < r) (h : band T o r true z) (h' : band T o r false z) :
    False := by
  have h₁ := (abs_le.mp h.1).1
  have h₂ := (abs_le.mp h'.1).2
  simp [axis] at h₁ h₂
  linarith

/-- The vertical test runs from -0.75r to 4.4r. The bar is centered at
height 4r. No coloring beyond the first hit on the vertical test survives. -/
def boxes (o : ℂ) (r : ℝ) (c : Bool) : List Box :=
  [horizontal o (axis c r - 32*r/100) (axis c r + 32*r/100) (392*r/100) (408*r/100),
   vertical o (axis c r - r/5) (axis c r + r/5) (-(3*r/4)) (44*r/10)]

theorem boxes_fit {b : Budget} (hk : 13 ≤ b.aspect) (hs : b.scale * b.aspect ≤ 1/2)
    (hr : 0 ≤ r) : ∀ B ∈ boxes o r c, Fits b r B := by
  intro B hB
  have h := mul_le_mul_of_nonneg_right hs hr
  have h' := mul_le_mul_of_nonneg_right hk hr
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl <;>
    simp only [Fits, horizontal, vertical, le_div_iff₀ b.aspect_pos, div_le_iff₀ b.aspect_pos] <;>
    constructor <;> linarith

/-- Position of the middle patch. Within the two central strips the
boundary consists of top and bottom. The top edge is above the central
rectangle, the white bottom below. -/
structure MiddleFit (M : Basin T) (o : ℂ) (r : ℝ) : Prop where
  left : X T o (M.P.B M.h) ≤ -(8*r/10)
  right : 8*r/10 ≤ X T o (M.P.B 0)
  low : ∀ z ∈ M.P.disk.vertices, -(7*r/10) ≤ Y T o z
  high : ∀ z ∈ M.P.disk.vertices, Y T o z ≤ r/5
  central : ∀ z, (∃ w, T.G.Adj z w) → |X T o z| ≤ 78*r/100 →
    |Y T o z| ≤ r/10 → z ∈ M.P.disk.vertices
  base : ∀ z ∈ M.bottom, Y T o z ≤ -(4*r/10)
  top : ∀ k ≤ M.h, |X T o (M.P.B k)| ≤ 78*r/100 → r/10 ≤ Y T o (M.P.B k)

def accessible (M : Basin T) (i : M.Index) (z : T.V) : Prop :=
  ∃ k, 0 < k ∧ k < M.h ∧ ∃ q : M.P.disk.graph.Walk (M.P.B k) z,
    ∀ u ∈ q.support, u ∈ M.P.disk.vertices ∧ u ∉ (M.path i).support

theorem accessible.unseen {i : M.Index} (h : accessible M i z)
    (hi : ω ∈ (M.record i).event) : z ∉ (M.record i).seen := by
  obtain ⟨_, hk, hk', q, hq⟩ := h
  exact fresh_from_top hi hk hk' q hq

theorem accessible.step {i : M.Index} (h : accessible M i z)
    (e : M.P.disk.graph.Adj z x) (hx : x ∈ M.P.disk.vertices) (hn : x ∉ (M.path i).support) :
    accessible M i x := by
  obtain ⟨k, hk, hk', q, hq⟩ := h
  refine ⟨k, hk, hk', q.concat e, fun u hu => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact hq u hu
  · exact ⟨hx, hn⟩

namespace MiddleFit

variable (g : MiddleFit M o r) {i : M.Index}

include g

theorem boundary (hr : 0 < r) (hz : band T o r c z) (hm : z ∈ rim M.P) :
    z ∈ M.bottom ∨ (r/10 ≤ Y T o z ∧ ∃ k, 0 < k ∧ k < M.h ∧ M.P.B k = z) := by
  obtain ⟨k, hk, rfl⟩ := hm
  rcases le_or_gt k M.h with h | h
  · have h₁ := band_abs hz hr.le
    refine .inr ⟨g.top k h h₁, k, ?_, ?_, rfl⟩
    · by_contra! hu
      have he : k = 0 := by omega
      rw [he] at h₁
      linarith [g.right, (abs_le.mp h₁).2]
    · apply lt_of_le_of_ne h
      rintro rfl
      linarith [g.left, (abs_le.mp h₁).1]
  · exact .inl ⟨k, ⟨h, by omega⟩, rfl⟩

/-- Crossing an edge from an accessible site cannot jump to the outside
below the bottom. An outside approach can enter only through the top.
The second case in the invariant allows repeated top contacts. -/
theorem advance (hr : 100*T.dMax ≤ r) (hi : ω ∈ (M.record i).event)
    (e : T.G.Adj x y) (hx : band T o r c x) (hy : band T o r c y)
    (hn : y ∉ (M.path i).support)
    (h : accessible M i x ∨ (x ∉ M.P.disk.vertices ∧ r/10 ≤ Y T o x)) :
    accessible M i y ∨ (y ∉ M.P.disk.vertices ∧ r/10 ≤ Y T o y) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  have hd : Y T o x - Y T o y ≤ T.dMax := by
    have hdist := (Complex.abs_im_le_norm _).trans (T.edge_dist_le_dMax e)
    simp only [Y, Complex.sub_im] at *
    linarith [(abs_le.mp hdist).2]
  by_cases hm : M.P.disk.graph.Adj x y ∧ y ∈ M.P.disk.vertices ∧ accessible M i x
  · exact .inl (hm.2.2.step hm.1 hm.2.1 hn)
  have above : r/10 ≤ Y T o x := by
    rcases h with ha | ⟨_, ha⟩
    · have hx' : x ∈ M.P.disk.vertices := by
        obtain ⟨_, _, _, p, hp⟩ := ha
        exact (hp _ p.end_mem_support).1
      by_cases ho : x ∈ rim M.P
      · rcases g.boundary hp hx ho with hb | hb
        · exact (ha.unseen hi (Finset.mem_filter.mpr ⟨hx', .inl hb⟩)).elim
        · exact hb.1
      · obtain ⟨hedge, hin⟩ := interior_step hx' ho e
        exact (hm ⟨hedge, hin, ha⟩).elim
    · exact ha
  by_cases hy' : y ∈ M.P.disk.vertices
  · by_cases ho : y ∈ rim M.P
    · rcases g.boundary hp hy ho with hb | ⟨_, k, hk, hk', rfl⟩
      · linarith [g.base _ hb]
      · exact .inl ⟨k, hk, hk', .nil, by simpa using And.intro hy' hn⟩
    · obtain ⟨hedge, hin⟩ := interior_step hy' ho e.symm
      exact .inl ((h.resolve_right (fun h => h.1 hin)).step hedge.symm hy' hn)
  · refine .inr ⟨hy', ?_⟩
    by_contra! hlt
    exact hy' (g.central y ⟨_, e.symm⟩ (band_abs hy hp.le) (abs_le.mpr ⟨by linarith, hlt.le⟩))

theorem unseen (hr : 100*T.dMax ≤ r) (hi : ω ∈ (M.record i).event)
    (w : T.G.Walk x y) (start : r ≤ Y T o x)
    (h : ∀ z ∈ w.support, band T o r c z ∧ z ∉ (M.path i).support) :
    ∀ z ∈ w.support, z ∉ (M.record i).seen := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  have init : accessible M i x ∨ (x ∉ M.P.disk.vertices ∧ r/10 ≤ Y T o x) :=
    .inr ⟨fun hx => by linarith [g.high _ hx], by linarith⟩
  clear start
  have clean (z) (h : accessible M i z ∨ (z ∉ M.P.disk.vertices ∧ r/10 ≤ Y T o z)) :
      z ∉ (M.record i).seen :=
    h.elim (fun a => a.unseen hi) (fun a hs => a.1 (Finset.mem_filter.mp hs).1)
  induction w with
  | nil =>
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact clean _ init
  | @cons a b z e w ih =>
    intro u hu
    rcases List.mem_cons.mp hu with hu | hu
    · rw [hu]; exact clean _ init
    have sub (u) (hu : u ∈ w.support) := h u (List.mem_cons_of_mem _ hu)
    exact ih sub (g.advance hr hi e (h _ (List.mem_cons_self ..)).1
      (sub _ w.start_mem_support).1 (sub _ w.start_mem_support).2 init) _ hu

end MiddleFit

/-! ## Cutting both walks on the actual upper patch -/

def inside (P : Patch T) (z : T.V) := z ∈ P.disk.vertices ∧ z ∉ rim P

/-- Follow an ambient walk as long as it remains in the patch interior.
This proves that its first exit occurs at a boundary vertex, with the
last edge in the edge set of the patch. -/
theorem first_boundary (p : T.G.Walk x y) (hx : inside P x)
    (hh : ∃ z ∈ p.support, ¬ inside P z) :
    ∃ a ∈ p.support, a ∈ rim P ∧ ∃ v, P.disk.graph.Adj v a ∧
      ∃ w : P.disk.graph.Walk x v, ∀ z ∈ w.support, z ∈ p.support ∧ inside P z := by
  induction p with
  | nil =>
    obtain ⟨z, hz, h⟩ := hh
    exact (h ((List.mem_singleton.mp hz).symm ▸ hx)).elim
  | @cons x u y e p ih =>
    have ⟨h₁, h₂⟩ := interior_step hx.1 hx.2 e
    by_cases hu : u ∈ rim P
    · refine ⟨u, List.mem_cons_of_mem _ p.start_mem_support, hu, x, h₁, .nil, ?_⟩
      simpa using hx
    obtain ⟨a, ha, hb, v, hv, w, hw⟩ := ih ⟨h₂, hu⟩ (by
      obtain ⟨z, hz, h⟩ := hh
      exact ⟨z, (List.mem_cons.mp hz).resolve_left (by rintro rfl; exact h hx), h⟩)
    refine ⟨a, List.mem_cons_of_mem _ ha, hb, v, hv, .cons h₁ w, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨List.mem_cons_self .., hx⟩
    · exact ⟨List.mem_cons_of_mem _ (hw _ hz).1, (hw _ hz).2⟩

theorem not_cut {m : ℕ} (hm : m ≤ P.n) (hz : z ∉ rim P) :
    z ∉ P.arc 0 (m-1) := by
  rintro ⟨j, ⟨_, hj⟩, rfl⟩
  have hn : 3 ≤ P.n := P.simple.1
  exact hz ⟨j, by omega, rfl⟩

/-- Forward data from a landing mouth. Only the initial part has to
stay in a thin column. -/
structure Lead (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (c : Bool)
    (ω : T.V → Bool) where
  start : T.V
  stop : T.V
  w : T.G.Walk start stop
  color : ∀ z ∈ w.support, ω z = c
  low : Y T o start ≤ 36*r/10
  high : 48*r/10 ≤ ‖T.pos stop-o‖
  channel : ∀ z ∈ w.support, ‖T.pos z-o‖ < 48*r/10 →
    |X T o z - axis c r| ≤ r/5 ∧ 0 ≤ Y T o z

structure Approach (P : Patch T) (S : Set T.V) (o : ℂ) (r : ℝ) (c : Bool)
    (ω : T.V → Bool) extends Lead T o r c ω where
  outside : ¬ inside P stop
  land : ∀ z ∈ w.support, z ∈ rim P → z ∈ S

variable {S : Set T.V}

/-- The long arm cannot turn out of the prescribed channel before
reaching the transverse bar. We stop one edge before radius 4.8r. -/
theorem Lead.through (a : Lead T o r c ω)
    (hr : 100*T.dMax ≤ r) (ho : ‖T.pos a.start-o‖ < 48*r/10) :
    ∃ v, ∃ q : T.G.Walk a.start v, 41*r/10 ≤ Y T o v ∧
      ∀ z ∈ q.support, z ∈ a.w.support ∧ |X T o z - axis c r| ≤ r/5 := by
  let far := {z : T.V | 48*r/10 ≤ ‖T.pos z-o‖}
  obtain ⟨z, hz, v, q, e, p, he, hq⟩ :=
    first_entry a.w (B := far) (not_le.mpr ho) ⟨_, a.w.end_mem_support, a.high⟩
  have sub (u) (hu : u ∈ q.support) : u ∈ a.w.support := by
    rw [he, Walk.mem_support_append_iff]
    exact .inl hu
  have bound (u) (hu : u ∈ q.support) := a.channel u (sub u hu) (lt_of_not_ge (hq u hu))
  refine ⟨v, q, ?_, fun u hu => ⟨sub u hu, (bound u hu).1⟩⟩
  have hp : 0 ≤ r := by linarith [T.dMax_pos]
  obtain ⟨hx, hy⟩ := bound v q.end_mem_support
  have ht := abs_add_le (X T o v - axis c r) (axis c r)
  rw [sub_add_cancel, axis_abs c hp] at ht
  have hn : ‖T.pos v-o‖ ≤ |X T o v| + |Y T o v| := Complex.norm_le_abs_re_add_abs_im _
  rw [abs_of_nonneg hy] at hn
  have hdist := norm_add_le (T.pos z-T.pos v) (T.pos v-o)
  rw [sub_add_sub_cancel] at hdist
  change 48*r/10 ≤ ‖T.pos z-o‖ at hz
  linarith [T.edge_dist_le_dMax e.symm]

namespace Approach

variable (a : Approach P S o r c ω)

theorem arrive {m : ℕ} (hm : m ≤ P.n) (off : ∀ z ∈ S, z ∉ P.arc 0 (m-1))
    (hx : x ∈ a.w.support) (hin : inside P x) :
    ∃ s ∈ S, ∃ q : P.disk.graph.Walk s x,
      ∀ z ∈ q.support, z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1) ∧ ω z = c := by
  let w := a.w.dropUntil x hx
  obtain ⟨s, hs, hb, u, e, p, hp⟩ := first_boundary w hin
    ⟨_, w.end_mem_support, a.outside⟩
  have sub : ∀ z ∈ w.support, z ∈ a.w.support :=
    fun _ h => a.w.support_dropUntil_subset_support hx h
  have hz := a.land s (sub _ hs) hb
  refine ⟨s, hz, .cons e.symm p.reverse, fun z hz' => ?_⟩
  rcases List.mem_cons.mp hz' with rfl | hz'
  · refine ⟨?_, off _ hz, a.color _ (sub _ hs)⟩
    obtain ⟨k, _, rfl⟩ := hb
    exact P.inside k
  · rw [Walk.support_reverse, List.mem_reverse] at hz'
    obtain ⟨ht, hv, hn⟩ := hp _ hz'
    exact ⟨hv, not_cut hm hn, a.color _ (sub _ ht)⟩

end Approach

/-- The fresh set used by the two moves, determined before the upper
patch and either of the two upper paths are chosen. -/
def sites (M : Basin T) (i : M.Index) (o : ℂ) (r : ℝ) (c : Bool) : Finset T.V :=
  (T.ballVertsFinset o (6*r)).filter fun z => band T o r c z ∧ z ∉ (M.record i).seen

theorem sites_apart (M : Basin T) (i : M.Index) (o : ℂ) (hr : 0 < r) :
    Disjoint (sites M i o r true) (sites M i o r false) :=
  Finset.disjoint_left.mpr fun _ h h' =>
    band_apart hr (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h').2.1

theorem sites_fresh {H : Trace T} (M : Basin T) (i : M.Index)
    (avoid : ∀ z ∈ H.seen, ¬band T o r c z) :
    Disjoint (H.add (M.record i)).seen (sites M i o r c) := by
  refine Finset.disjoint_left.mpr fun z hz h => ?_
  obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp h
  exact (Finset.mem_union.mp hz).elim (fun he => avoid z he h₁) h₂

/-- Only incidence of the upper patch with the band. The bar is in the
interior. The only rim visible in this strip is the portion of the
middle frontier retained on the cut. -/
structure FitsWindow (P : Patch T) (m lo hi : ℕ) (M : Basin T) (i : M.Index)
    (o : ℂ) (r : ℝ) (c : Bool) : Prop where
  length : m ≤ P.n
  bar : ∀ z, (∃ u, T.G.Adj z u) → band T o r c z →
    39*r/10 ≤ Y T o z → Y T o z ≤ 41*r/10 → inside P z
  only_cut : ∀ z, band T o r c z → z ∈ rim P →
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ k < m ∧ P.B k = z
  retained : ∀ z ∈ (M.path i).support, band T o r c z → z ∈ rim P

theorem neighbor (p : T.G.Walk x y) (hne : x ≠ y) (hz : z ∈ p.support) :
    ∃ u, T.G.Adj z u := by
  have h : 2 ≤ p.support.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons => simp [Walk.length_support]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hs := isVertexWalk_of_walk p
  by_cases hl : j+1 < p.support.length
  · exact ⟨_, hs j hl⟩
  · have he := hs (j-1) (by omega)
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
    exact ⟨_, he.symm⟩

/-- The last vertex before the first hit is retained even if it is
outside the middle disk. Its adjacency in the upper patch is proved. -/
theorem cut_arrival {m lo hi : ℕ} {i : M.Index}
    (hr : 100*T.dMax ≤ r) (hm : MiddleFit M o r) (obs : ω ∈ (M.record i).event)
    (fit : FitsWindow P m lo hi M i o r c)
    (a : Approach P S o r c ω) (off : ∀ z ∈ S, z ∉ P.arc 0 (m-1))
    (hx : x ∈ a.w.support) (hin : inside P x) (hstart : r ≤ Y T o x)
    (p : T.G.Walk x y) (hw : ∀ z ∈ p.support, band T o r c z ∧ ξ z = c)
    (hit : ∃ z ∈ p.support, z ∈ (M.path i).support) :
    Arrival P m lo hi S c (sites M i o r c) ω ξ := by
  obtain ⟨s, hs, e, he⟩ := a.arrive fit.length off hx hin
  obtain ⟨z, hz, hz'⟩ := hit
  obtain ⟨v, hv, hv', u, hadj, w, hw'⟩ := first_boundary p hin
    ⟨z, hz, fun h => h.2 (fit.retained _ hz' (hw z hz).1)⟩
  obtain ⟨k, hk, hk', _, hk''⟩ := fit.only_cut v (hw v hv).1 hv'
  subst v
  have hsub : ∀ z ∈ (w.mapLe P.disk.primal).support,
      band T o r c z ∧ z ∉ (M.path i).support := by
    rw [Walk.support_mapLe_eq_support]
    intro z h
    have hb := (hw z (hw' z h).1).1
    exact ⟨hb, fun hz => (hw' z h).2.2 (fit.retained _ hz hb)⟩
  have fresh := hm.unseen hr obs _ hstart hsub
  rw [Walk.support_mapLe_eq_support] at fresh
  refine ⟨_, hs, _, e, he, k, hk, hk', u, hadj, w, fun j hj => ?_⟩
  obtain ⟨hp, hd, hn⟩ := hw' j hj
  obtain ⟨hb, hc⟩ := hw j hp
  refine ⟨hd, not_cut fit.length hn, Finset.mem_filter.mpr ⟨?_, hb, fresh j hj⟩, hc⟩
  obtain ⟨f, _, l, heq⟩ := (T.mem_vertsOfFaces_iff P.faces _).mp hd
  have hn' : ‖T.pos j-o‖ ≤ 6*r := by
    linarith [band_near hb (by linarith [T.dMax_pos]), T.dMax_pos]
  exact T.mem_ballVertsFinset_of_triVert _ _ heq hn'

/-! ## The two crossings give an arrival -/

theorem within (p : T.G.Walk x y) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : T.G.Walk u v, ∀ z ∈ q.support, z ∈ p.support := by
  refine ⟨(p.takeUntil u hu).reverse.append (p.takeUntil v hv), fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (fun h => p.support_takeUntil_subset_support hu h)
    (fun h => p.support_takeUntil_subset_support hv h)

theorem box_walk {i : M.Index}
    (hr : 100*T.dMax ≤ r) (hm : MiddleFit M o r) (obs : ω ∈ (M.record i).event)
    (a : Lead T o r c ω)
    (ho : ‖T.pos a.start-o‖ < 48*r/10)
    (hξ : ξ ∈ rectangles T c (boxes o r c)) :
    ∃ z ∈ a.w.support, (∃ u, T.G.Adj z u) ∧ 39*r/10 ≤ Y T o z ∧ Y T o z ≤ 41*r/10 ∧
      ∃ y, ∃ p : T.G.Walk z y, (∀ v ∈ p.support, band T o r c v ∧ ξ v = c) ∧
        ∃ f ∈ p.support, f ∈ (M.path i).support := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨left, right, bar, hl, hh, hbar⟩ := horizontal_walk
    (o := o) (l := axis c r - 32*r/100) (h := axis c r + 32*r/100)
    (b := 392*r/100) (t := 408*r/100) (by linarith) (by linarith)
    (hξ _ (List.mem_cons_self ..))
  obtain ⟨bottom, top, vert, hb, ht, hvert⟩ := vertical_walk
    (o := o) (l := axis c r - r/5) (h := axis c r + r/5)
    (b := -(3*r/4)) (t := 44*r/10) (by linarith) (by linarith)
    (hξ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have ybar (z) (hz : z ∈ bar.support) : 39*r/10 ≤ Y T o z ∧ Y T o z ≤ 41*r/10 := by
    obtain ⟨_, _, h₁, h₂⟩ := (hbar z hz).1
    constructor <;> linarith
  have hstrip (z) (hz : z ∈ bar.support) : band T o r c z := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hbar z hz).1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have xvert (z) (hz : z ∈ vert.support) :
      axis c r - 21*r/100 ≤ X T o z ∧ X T o z ≤ axis c r + 21*r/100 := by
    obtain ⟨h₁, h₂, _, _⟩ := (hvert z hz).1
    constructor <;> linarith
  have vstrip (z) (hz : z ∈ vert.support) : band T o r c z := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hvert z hz).1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- Extract the initial part of the actual exterior arm, then intersect
  -- both vertical walks with the same bar in the auxiliary sample.
  obtain ⟨v, q, hy, hq⟩ := a.through hr ho
  obtain ⟨z, hz, hz'⟩ := meet bar q
    (l := axis c r - r/5) (h := axis c r + r/5) (b := 39*r/10) (t := 41*r/10)
    (o := o) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith [a.low]) hy ybar (by
      intro u hu
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hq u hu).2
      constructor <;> linarith)
  obtain ⟨u, hu, hu'⟩ := meet bar vert
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ybar xvert
  obtain ⟨w, hw⟩ := within bar hz hu
  -- The lower portion is a full transverse crossing of the middle path.
  let down := vert.takeUntil u hu'
  have hs (j) (hj : j ∈ down.support) : j ∈ vert.support :=
    vert.support_takeUntil_subset_support hu' hj
  obtain ⟨f, hf, hf'⟩ := meet ((M.path i).reverse.mapLe M.P.disk.primal) down
    (o := o) (l := -(8*r/10)) (h := 8*r/10) (b := -(7*r/10)) (t := r/5)
    (by linarith) (by linarith) hm.left hm.right (by linarith)
    (by linarith [(ybar u hu).1])
    (by
      rw [Walk.support_mapLe_eq_support, Walk.support_reverse]
      intro j hj
      have h := (M.path_spec obs j (List.mem_reverse.mp hj)).1
      exact ⟨hm.low _ h, hm.high _ h⟩)
    (by
      intro j hj
      obtain ⟨h₁, h₂⟩ := abs_le.mp (band_abs (vstrip j (hs j hj)) hr'.le)
      constructor <;> linarith)
  rw [Walk.support_mapLe_eq_support, Walk.support_reverse, List.mem_reverse] at hf
  have hne : left ≠ right := by rintro rfl; linarith
  refine ⟨z, (hq z hz').1, neighbor bar hne hz, (ybar z hz).1, (ybar z hz).2,
    _, w.append down.reverse, ?_, f, ?_, hf⟩
  · intro j hj
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hj
    rcases hj with hj | hj
    · exact ⟨hstrip j (hw _ hj), (hbar j (hw _ hj)).2⟩
    · exact ⟨vstrip j (hs _ hj), (hvert j (hs _ hj)).2⟩
  · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    exact .inr hf'

theorem boxes_arrival {m lo hi : ℕ} {i : M.Index}
    (hr : 100*T.dMax ≤ r) (hm : MiddleFit M o r) (obs : ω ∈ (M.record i).event)
    (fit : FitsWindow P m lo hi M i o r c)
    (a : Approach P S o r c ω) (off : ∀ z ∈ S, z ∉ P.arc 0 (m-1))
    (ho : ‖T.pos a.start-o‖ < 48*r/10)
    (hξ : ξ ∈ rectangles T c (boxes o r c)) :
    Arrival P m lo hi S c (sites M i o r c) ω ξ := by
  obtain ⟨z, hz, hn, hl, hh, y, p, hw, hit⟩ := box_walk hr hm obs a.toLead ho hξ
  exact cut_arrival hr hm obs fit a off hz (fit.bar z hn (hw _ p.start_mem_support).1 hl hh)
    (by linarith [T.dMax_pos]) p hw hit

/-! ## Explicit inner directions for the five exterior routes -/

open Real FiveQuad

/-- Use the 17-144-145 triangle so the two upper arms start near the
centers of the vertical strips and stay in them across the bar. -/
def beta : ℝ := (⟨17,144⟩ : ℂ).arg

theorem trig : cos beta = 17/145 ∧ sin beta = 144/145 := by
  let u : ℂ := ⟨17,144⟩
  have hn : ‖u‖ = 145 := by
    have h : ‖u‖^2 = 145^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [u]
    nlinarith [norm_nonneg u]
  have hc := Complex.norm_mul_cos_arg u
  have hs := Complex.norm_mul_sin_arg u
  rw [hn] at hc hs
  change 145 * cos beta = 17 at hc
  change 145 * sin beta = 144 at hs
  constructor <;> linarith

theorem beta_bounds : 1/2 ≤ beta ∧ beta ≤ π/2 - 1/10 := by
  have h₀ : 0 ≤ beta := Complex.arg_nonneg_iff.mpr (by norm_num)
  have h₁ : beta < π/2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by norm_num))
  have hs := abs_sin_sub_sin_le beta 0
  have hc := abs_cos_sub_cos_le (π/2) beta
  rw [sin_zero, sub_zero, sub_zero, abs_of_nonneg h₀, trig.2] at hs
  rw [cos_pi_div_two, zero_sub, abs_neg, abs_of_pos (sub_pos.mpr h₁)] at hc
  constructor <;> linarith [(abs_le.mp hs).2, (abs_le.mp hc).2, trig.1]

def direction : Fin 5 → ℝ := ![beta, π-beta, π, π/2 + π, 2*π]
def dx : Fin 5 → ℝ := ![17/145, -(17/145), -1, 0, 1]
def dy : Fin 5 → ℝ := ![144/145, 144/145, 0, -1, 0]

theorem direction_spec (j : Fin 5) : cos (direction j) = dx j ∧ sin (direction j) = dy j := by
  fin_cases j <;> norm_num [direction, dx, dy, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_sub, Real.sin_pi_sub, trig.1, trig.2]

def angle (j : Fin 5) := if j = 4 then direction j - 1/1024 else direction j

theorem angle_spec (j : Fin 5) : 0 ≤ angle j ∧ angle j + 1/1024 ≤ 2*π := by
  obtain ⟨h, h'⟩ := beta_bounds
  fin_cases j <;> norm_num [angle, direction] <;> first
    | linarith [pi_gt_three]
    | (constructor <;> linarith [pi_gt_three])

/-- The argument of Aim.exterior. The last arc ends at the cut in
posAngle. Indices 0,1 are the black and white upper approaches. -/
def inner (j : Fin 5) : AngleArc :=
  ⟨angle j, angle j + 1/1024, (angle_spec j).1, (angle_spec j).2, by linarith⟩

theorem separated : IsSeparatedArcs (1/1024) inner := by
  obtain ⟨h, h'⟩ := beta_bounds
  refine ⟨by norm_num, fun j => ?_, ?_, ?_⟩
  · simp [inner]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | (norm_num [inner, angle, direction]; linarith [pi_gt_three])
  · intro _
    norm_num [inner, angle, direction]
    linarith

/-- Coordinates of all sites of an exterior walk inside the circular
collar. These estimates are relative to the actual shifted center. -/
theorem cone {j : Fin 5} (hz : T.pos z ∈ RadialArm.sector o (inner j))
    (hd : ‖T.pos z-o‖ ≤ 54*r/10) :
    |X T o z - ‖T.pos z-o‖ * dx j| ≤ r/100 ∧
    |Y T o z - ‖T.pos z-o‖ * dy j| ≤ r/100 := by
  have h : |posAngle (T.pos z-o) - direction j| ≤ 1/1024 := by
    change angle j < posAngle (T.pos z-o) ∧ posAngle (T.pos z-o) < angle j + 1/1024 at hz
    unfold angle at hz
    split at hz <;> rw [abs_le] <;> constructor <;> linarith
  have aux (u v : ℝ) (h : |u-v| ≤ 1/1024) :
      |‖T.pos z-o‖*u - ‖T.pos z-o‖*v| ≤ r/100 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (T.pos z-o)), norm_nonneg (T.pos z-o)]
  have h₁ := aux _ _ ((abs_cos_sub_cos_le _ _).trans h)
  have h₂ := aux _ _ ((abs_sin_sub_sin_le _ _).trans h)
  rw [(direction_spec j).1] at h₁
  rw [(direction_spec j).2] at h₂
  unfold X Y
  unfold posAngle at h₁ h₂
  split at h₁ <;> simp_all only [ite_true, ite_false, cos_add_two_pi, sin_add_two_pi,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, and_self]

/-- Spatial bounds in the quadrilateral indexing (angle index shifted by one). -/
def ports (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (j : Fin 5) (z : T.V) : Prop :=
  ![35*r/10 ≤ X T o z ∧ |Y T o z| ≤ r/100,
    |X T o z - axis true r| ≤ r/5 ∧ 35*r/10 ≤ Y T o z,
    |X T o z - axis false r| ≤ r/5 ∧ 35*r/10 ≤ Y T o z,
    X T o z ≤ -(35*r/10) ∧ |Y T o z| ≤ r/100,
    |X T o z| ≤ r/100 ∧ Y T o z ≤ -(35*r/10)] j

theorem lane_ports {j : Fin 5} (hr : 100*T.dMax ≤ r)
    (hz : z ∈ Aim.lane T (18*r/5) o (inner (j-1)))
    (hd : ‖T.pos z-o‖ ≤ 54*r/10) : ports T o r j z := by
  obtain ⟨h₀, ha⟩ := hz
  obtain ⟨hx, hy⟩ := cone (ha (by linarith)) hd
  have hp := T.dMax_pos
  fin_cases j <;> norm_num [ports, axis, dx, dy, abs_le] at hx hy ⊢ <;>
    constructor <;> first | linarith | (constructor <;> linarith)

def slot (c : Bool) : Fin 5 := if c then 1 else 2

theorem slot_color (c : Bool) : word5Poly (slot c) = c := by cases c <;> rfl

theorem lane_unique {j : Fin 5} (hr : 100*T.dMax ≤ r)
    (hz : z ∈ Aim.lane T (18*r/5) o (inner (j-1)))
    (hb : band T o r c z) : j = slot c := by
  have hp := T.dMax_pos
  have hl := lane_ports hr hz (by linarith [band_near hb (by linarith)])
  obtain ⟨h₁, h₂, h₃⟩ := hb
  cases c <;> fin_cases j <;> first
    | rfl
    | (norm_num [ports, axis, abs_le] at hl h₁; linarith)

theorem lane_channel (hr : 100*T.dMax ≤ r)
    (hz : z ∈ Aim.lane T (18*r/5) o (inner (slot c - 1)))
    (hd : ‖T.pos z-o‖ < 48*r/10) :
    |X T o z - axis c r| ≤ r/5 ∧ 0 ≤ Y T o z := by
  have hp := T.dMax_pos
  have h := lane_ports hr hz (by linarith)
  cases c <;> exact ⟨h.1, (show 0 ≤ 35*r/10 by linarith).trans h.2⟩

/-- Incidence for the exterior arm. Endpoint contact with
the patch and intermediate rim touches are both allowed. -/
def Enters (P : Patch T) (S : Set T.V) (k : List T.V) : Prop :=
  (∀ z ∈ k.getLast?, ¬ inside P z) ∧ ∀ z ∈ k, z ∈ rim P → z ∈ S

theorem of_route {R : ℝ} {k : List T.V} (hr : 100*T.dMax ≤ r) (hR : 5*r ≤ R)
    (h : Aim.Route T ω (18*r/5) R o (inner (slot c - 1)) (slot c) k)
    (ent : Enters P S k) :
    ∃ a : Approach P S o r c ω, ‖T.pos a.start-o‖ < 48*r/10 := by
  have hn := h.length
  have hne := List.ne_nil_of_length_pos (show 0 < k.length by omega)
  obtain ⟨w, hw⟩ := walk_of_isVertexWalk k hne h.walk
  have hs : ‖T.pos (k.head hne)-o‖ < 18*r/5 := by rw [List.head_eq_getElem]; exact h.start.2
  have he : 48*r/10 ≤ ‖T.pos (k.getLast hne)-o‖ := by
    rw [List.getLast_eq_getElem]
    linarith [h.reaches, T.dMax_pos]
  have hy := Complex.abs_im_le_norm (T.pos (k.head hne)-o)
  refine ⟨⟨⟨_, _, w, ?_, (le_abs_self _).trans (hy.trans (by linarith)), he,
    ?_⟩, ent.1 _ (List.getLast?_eq_some_getLast hne), ?_⟩, ?_⟩
  · rw [hw]
    exact fun z hz => (h.inside z hz).2.2.trans (slot_color c)
  · rw [hw]
    exact fun z hz => lane_channel hr (h.inside z hz).2.1
  · rw [hw]
    exact ent.2
  · change ‖T.pos (k.head hne)-o‖ < 48*r/10
    linarith [T.dMax_pos]

/-! ## Supplying the upper moves in the construction -/

open Garban.Grid.QuadDisk

variable {R : ℝ} {i : M.Index} {H : SwitchProbability.Trace T} {B : Budget}
  {e : Exterior (domain T R) (ends T R)}

theorem end_outside (hz : z ∈ ends T R (slot c))
    (hsub : ∀ z ∈ P.disk.vertices, z ∈ (domain T R).vertices) : ¬ inside P z := by
  intro hin
  have keep (u) (hu : T.G.Adj z u) : u ∈ disk T (2*R) :=
    hsub u (interior_step hin.1 hin.2 hu).2
  cases c
  · change z ∈ side T (2*R) (Escape T (2*R) 1) at hz
    obtain ⟨_, u, hu, hzu⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_filter.mp (keep u hzu)).2.2.2.2 hu
  · have h : z ∈ side T (2*R) (east T (2*R)) := hz.1
    obtain ⟨_, u, hu, hzu⟩ := Finset.mem_filter.mp h
    have hx := (Finset.mem_filter.mp (keep u hzu)).2.2.1
    exact not_lt_of_ge (le_trans (le_abs_self _) hx) hu

/-- Directly from a route of Aim.approaches. The last vertex cannot be
in the interior since its next edge would leave the whole quadrilateral. -/
theorem route_arrival {m lo hi : ℕ} {k : List T.V}
    (hr : 100*T.dMax ≤ r) (hR : 5*r ≤ R)
    (hm : MiddleFit M o r) (obs : ω ∈ (M.record i).event)
    (fit : FitsWindow P m lo hi M i o r c)
    (sub : ∀ z ∈ P.disk.vertices, z ∈ (domain T R).vertices)
    (h : Aim.Route T ω (18*r/5) R o (inner (slot c - 1)) (slot c) k)
    (hit : ∀ z ∈ k, z ∈ rim P → z ∈ S)
    (off : ∀ z ∈ S, z ∉ P.arc 0 (m-1))
    (hξ : ξ ∈ rectangles T c (boxes o r c)) :
    Arrival P m lo hi S c (sites M i o r c) ω ξ := by
  have ent : Enters P S k := by
    refine ⟨?_, hit⟩
    intro z hz
    have hn := h.length
    have hn' := List.ne_nil_of_length_pos (show 0 < k.length by omega)
    have he : k.getLast hn' = z :=
      Option.some.inj ((List.getLast?_eq_some_getLast hn').symm.trans hz)
    subst z
    rw [List.getLast_eq_getElem]
    exact end_outside (c := c) h.finish.1 sub
  obtain ⟨a, ha⟩ := of_route hr hR h ent
  exact boxes_arrival hr hm obs fit a off ha hξ

/-- A budget allowing the two test rectangles. Larger budgets may be
shared by the other three tests. -/
structure Room (B : Budget) : Prop where
  aspect : 13 ≤ B.aspect
  scale : B.scale * B.aspect ≤ 1/2
  count : 2 ≤ B.count

def trial (M : Basin T) (i : M.Index) (o : ℂ) (c : Bool)
    (hb : Room B) (hr : 0 < r) : Trial T B r where
  fresh := sites M i o r c
  boxes := boxes o r c
  count := hb.count
  fit := boxes_fit hb.aspect hb.scale hr.le

/-- Only the lanes in the inner collar are used for compatibility. -/
def Directed (e : Exterior (domain T R) (ends T R)) (o : ℂ) (r : ℝ) : Prop :=
  ∀ j, ∀ z ∈ e.lane j, ‖T.pos z-o‖ ≤ 54*r/10 →
    z ∈ Aim.lane T (18*r/5) o (inner (j-1))

def Clear (H : SwitchProbability.Trace T) (o : ℂ) (r : ℝ) : Prop :=
  ∀ c, ∀ z ∈ H.seen, ¬band T o r c z

def move (M : Basin T) (i : M.Index) (c : Bool)
    (hr : 100*T.dMax ≤ r) (hb : Room B) (dir : Directed e o r) (clear : Clear H o r) :
    Move e (H.add (M.record i)) B r c where
  toTrial := trial M i o c hb (by linarith [T.dMax_pos])
  untouched := sites_fresh M i (clear c)
  compatible := by
    intro j z hz hz'
    have h : band T o r c z := (Finset.mem_filter.mp hz).2.1
    have hu := lane_unique (j := j) hr (dir j z hz'
      (by linarith [band_near h (by linarith [T.dMax_pos]), T.dMax_pos])) h
    rw [hu, slot_color]

variable {D : Region T} {I : Fin 5 → Set T.V}

def target (W : Window D I) (c : Bool) :=
  if c then W.P.arc W.a W.corner else W.P.arc W.corner W.z

theorem target_free (W : Window D I) (c : Bool) :
    ∀ z ∈ target W c, z ∉ W.P.arc 0 (W.m-1) := by
  have hm := W.ma
  have ha := W.ac
  have hb := W.cz
  have hz := W.last
  have hh := W.hhi
  intro z h
  have h' : z ∈ W.P.arc W.a W.z := by
    unfold target at h
    split at h
    · obtain ⟨k, ⟨hk, hk'⟩, rfl⟩ := h
      exact ⟨k, ⟨hk, hk'.trans hb⟩, rfl⟩
    · obtain ⟨k, ⟨hk, hk'⟩, rfl⟩ := h
      exact ⟨k, ⟨ha.trans hk, hk'⟩, rfl⟩
  obtain ⟨k, ⟨hk, hk'⟩, rfl⟩ := h'
  rintro ⟨j, ⟨_, hj⟩, he⟩
  have := W.P.boundary.inj j (by omega) k (by omega) he
  omega

/-- This variant uses adjacent real target arcs directly. No prescribed
color on either target arc or its corner is required. -/
def direct (W : Window D I) (hc : ∀ x ∈ W.P.arc 0 (W.m-1), ω x = true)
    (he : W.P.arc W.a W.corner ⊆ I 1) (hn : W.P.arc W.corner W.z ⊆ I 2) :
    Roof D I ω where
  toWindow := W
  black := hc
  east z hz h := by
    have free := target_free W true z hz
    have target_mem := he hz
    obtain ⟨k, _, rfl⟩ := hz
    exact Reaches.here (W.inside _ (W.P.inside _)) ⟨W.P.inside _, free⟩ h target_mem
  north z hz h := by
    have free := target_free W false z hz
    have target_mem := hn hz
    obtain ⟨k, _, rfl⟩ := hz
    exact Reaches.here (W.inside _ (W.P.inside _)) ⟨W.P.inside _, free⟩ h target_mem

/-- Upper construction in terms of exterior arms and disk incidence.
In particular the upper disk can depend on the existing witnesses,
but the two trials and their fresh sites do not. -/
structure Top (M : Basin T) (i : M.Index) (o : ℂ) (r R : ℝ) (ω : T.V → Bool) where
  roof : Roof (domain T R) (ends T R) ω
  base : ∀ z ∈ roof.P.arc roof.lo roof.hi, z ∈ (M.path i).support
  fit : ∀ c, FitsWindow roof.P roof.m roof.lo roof.hi M i o r c
  paths : ∀ c, ∃ k, Aim.Route T ω (18*r/5) R o (inner (slot c - 1)) (slot c) k ∧
    ∀ z ∈ k, z ∈ rim roof.P → z ∈ target roof.toWindow c

theorem Top.arrival (F : Top M i o r R ω)
    (hr : 100*T.dMax ≤ r) (hR : 5*r ≤ R) (hm : MiddleFit M o r)
    (obs : ω ∈ (M.record i).event) (hξ : ξ ∈ rectangles T c (boxes o r c)) :
    Arrival F.roof.P F.roof.m F.roof.lo F.roof.hi (target F.roof.toWindow c)
      c (sites M i o r c) ω ξ := by
  obtain ⟨k, hk, hit⟩ := F.paths c
  exact route_arrival hr hR hm obs (F.fit c) F.roof.inside hk hit
    (target_free F.roof.toWindow c) hξ

/-- A constructor for the exact Upper used by Horizontal.gain. Both
moves, both arrivals and disjointness are proved from the rectangle
geometry. No trimming of a vertical test is required as input. -/
def upper (hr : 100*T.dMax ≤ r) (hR : 5*r ≤ R) (hb : Room B)
    (dir : Directed e o r) (clear : Clear H o r) (hm : MiddleFit M o r)
    (patch : ∀ ω ∈ e.atTrace (H.add (M.record i)), Nonempty (Top M i o r R ω)) :
    Upper e H B r M i where
  black := move M i true hr hb dir clear
  white := move M i false hr hb dir clear
  apart := sites_apart M i o (by linarith [T.dMax_pos])
  roof ω hw ξ hξ _ := by
    obtain ⟨F⟩ := patch ω hw
    exact ⟨F.roof, F.base, F.arrival (c := true) hr hR hm hw.2.2 hξ,
      fun σ hσ _ => F.arrival (c := false) hr hR hm hw.2.2 hσ⟩

end
end PercolationRSW.SwitchArrival
