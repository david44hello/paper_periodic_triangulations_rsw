-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.QuadDisk

@[expose] public section

/-!
# Four disjoint exterior continuations of a pivotal square

Extend the side exits far into four narrow strips. In an end strip the
first part of the extension stays in its escape component. A vertical
continuation may go around a corner of the square only once it is above
all the horizontal continuations. These walks are geometric witnesses.
Their colors can be assigned outside the observed annulus.
-/

namespace PercolationRSW.Garban.Grid.QuadDisk

open SimpleGraph PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {a s R : ℝ} {u v : T.V}

lemma common_height (T : PeriodicTriangulation) (z : ℂ) (s : ℝ) :
    ∃ v, Common T z v ∧ s * (T.pos v).im ≤ s * z.im := by
  obtain ⟨t, ht⟩ := T.closedTri_cover z
  rcases mem_closedTriangle_iff_open_or_edge_or_vert (T.triPos t) ht with ho | ⟨k, he⟩ | ⟨k, hk⟩
  · have hc (j : Fin 3) : Common T z (T.triVerts t j) := by
      intro t' ht'
      rw [← T.eq_of_mem_openTriangle_mem_closedTriangle ho ht']
      exact ⟨j, rfl⟩
    by_contra! hn
    have h0 := hn _ (hc 0)
    have h1 := hn _ (hc 1)
    have h2 := hn _ (hc 2)
    obtain ⟨b, c, d, hb, hc', hd, hs, he⟩ := ho
    have hr := congrArg Complex.im he
    simp only [triPos, Complex.add_im, Complex.im_ofReal_mul] at hr
    linarith only [mul_lt_mul_of_pos_left h0 hb, mul_lt_mul_of_pos_left h1 hc',
      mul_lt_mul_of_pos_left h2 hd, congrArg (s * ·) hr, congrArg (· * (s * z.im)) hs]
  · have hh := edge_common (T.tri_adj t _ _
      (show k + 1 ≠ k + 2 by fin_cases k <;> decide)) he
    by_contra! hn
    have h0 := hn _ hh.1
    have h1 := hn _ hh.2
    obtain ⟨r, hr, hr', he⟩ := he
    have hre := congrArg Complex.im he
    simp only [triPos, Complex.add_im, Complex.im_ofReal_mul] at hre
    linarith only [mul_lt_mul_of_pos_left h0 (sub_pos.mpr hr'),
      mul_lt_mul_of_pos_left h1 hr, congrArg (s * ·) hre]
  · rw [hk]
    exact ⟨_, vertex_common (t := t) (j := k) rfl, le_rfl⟩

/-- A connected curve covered by allowed sites of the smallest incident
simplices can be followed along edges without leaving the allowed set. -/
theorem follow {f : ℝ → ℂ} (hf : Continuous f) (h₀ : f 0 = T.pos v)
    (hn : ∃ z, T.G.Adj v z) (P : T.V → Prop) (hv : P v)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ z, Common T (f t) z ∧ P z) :
    ∃ z, Common T (f 1) z ∧ ∃ p : T.G.Walk v z, ∀ w ∈ p.support, P w := by
  let A (z : T.V) := ∃ p : T.G.Walk v z, ∀ w ∈ p.support, P w
  let B (z : T.V) := P z ∧ ¬ A z
  have sep : Apart T A B := by
    rintro b d h ⟨hd, ha⟩ (rfl | hbd)
    · exact ha h
    obtain ⟨w, hw⟩ := h
    apply ha
    refine ⟨w.append (.cons hbd .nil), fun z hz => ?_⟩
    simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · exact hw z hz
    · exact hw _ w.end_mem_support
    · exact hd
  have cover : f '' Set.Icc 0 1 ⊆ patch T A ∪ patch T B := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hp⟩ := hc t ht
    by_cases h : A z
    · exact Or.inl (hz.mem h)
    · exact Or.inr (hz.mem (P := B) ⟨hp, h⟩)
  have hstart : f 0 ∈ patch T A := by
    obtain ⟨z, hz⟩ := hn
    obtain ⟨t, j, ht⟩ := T.mem_triVerts_of_adj hz
    rw [h₀]
    exact (vertex_common ht).mem (P := A) ⟨.nil, by simpa using hv⟩
  obtain ⟨z, hz, hp⟩ := hc 1 (Set.right_mem_Icc.mpr zero_le_one)
  refine ⟨z, hz, ?_⟩
  by_contra h
  have hstop : f 1 ∈ patch T B := hz.mem (P := B) ⟨hp, h⟩
  have conn : IsPreconnected (f '' Set.Icc 0 1) := isPreconnected_Icc.image f hf.continuousOn
  obtain ⟨y, _, ha, hb⟩ := conn _ _ (patch_open T A) (patch_open T B) cover
    ⟨f 0, ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩, hstart⟩
    ⟨f 1, ⟨1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩, hstop⟩
  exact Set.disjoint_left.mp sep.disjoint ha hb

def lateral (T : PeriodicTriangulation) (a s : ℝ) (v : T.V) : Prop :=
  a < s * (T.pos v).re ∧ |(T.pos v).im| ≤ a + 3*T.dMax

def axial (T : PeriodicTriangulation) (a s : ℝ) (v : T.V) : Prop :=
  Escape T a s v ∨ (a + 3*T.dMax < s * (T.pos v).im ∧ |(T.pos v).re| ≤ a + T.dMax)

lemma escape_end (h : Escape T a s v) : EndSite T a s v := by
  obtain ⟨w, _, p, hp⟩ := h
  exact hp _ p.start_mem_support

lemma lateral_axial (hs : s = -1 ∨ s = 1) {t : ℝ} (ht : t = -1 ∨ t = 1)
    (hu : lateral T a s u) (hv : axial T a t u) : False := by
  rcases hv with h | h
  · obtain ⟨hx, _⟩ := escape_end h
    rw [abs_le] at hx
    rcases hs with rfl | rfl <;> linarith [hu.1]
  · obtain ⟨_, hi⟩ := hu
    rw [abs_le] at hi
    rcases ht with rfl | rfl <;> linarith [h.1]

/-- Follow a horizontal outward ray, choosing a site on the outward
side in each incident simplex. -/
theorem horizontal_ray (hs : s = -1 ∨ s = 1) (hv : a < s * (T.pos v).re)
    (hy : |(T.pos v).im| ≤ a + 2*T.dMax) (hn : ∃ z, T.G.Adj v z) (b : ℝ) :
    ∃ z, b ≤ s * (T.pos z).re ∧ ∃ w : T.G.Walk v z, ∀ y ∈ w.support, lateral T a s y := by
  let m := max 0 (b + T.dMax - s * (T.pos v).re)
  let f (t : ℝ) : ℂ := T.pos v + ((s * (t*m) : ℝ) : ℂ)
  have hm : 0 ≤ m := le_max_left _ _
  have fx (t : ℝ) : s * (f t).re = s * (T.pos v).re + t*m := by
    simp only [f, Complex.add_re, Complex.ofReal_re]
    rcases hs with rfl | rfl <;> ring
  have hc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ z, Common T (f t) z ∧ lateral T a s z := by
    obtain ⟨z, hz, hx⟩ := common_extreme T (f t) (-s)
    have hi := (Complex.abs_im_le_norm _).trans hz.near
    simp only [f, Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero, abs_le] at hi
    have hm' := mul_nonneg ht.1 hm
    exact ⟨z, hz, by linarith [fx t], abs_le.mpr (by
      constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2, T.dMax_pos])⟩
  obtain ⟨z, hz, w, hw⟩ := follow (f := f) (by unfold f; fun_prop) (by simp [f]) hn
    (lateral T a s) ⟨hv, by linarith [T.dMax_pos]⟩ hc
  refine ⟨z, ?_, w, hw⟩
  have hx := (Complex.abs_re_le_norm _).trans hz.near
  rw [Complex.sub_re, abs_le] at hx
  have hmx : b + T.dMax - s * (T.pos v).re ≤ m := le_max_right _ _
  have hx' := fx 1
  rcases hs with rfl | rfl <;> linarith

theorem vertical_ray (hs : s = -1 ∨ s = 1) (hv : Escape T a s v) (hv' : ∃ z, T.G.Adj v z) (b : ℝ) :
    ∃ z, b ≤ s * (T.pos z).im ∧ ∃ w : T.G.Walk v z, ∀ y ∈ w.support, axial T a s y := by
  obtain ⟨u, hu, p, hp⟩ := hv
  have hx := (hp _ p.end_mem_support).1
  have hn : ∃ z, T.G.Adj u z := by
    by_cases he : u = v
    · subst u
      exact hv'
    · have aux {i j : T.V} (p : T.G.Walk i j) (h : i ≠ j) : ∃ z, T.G.Adj i z := by
        cases p with
        | nil => exact (h rfl).elim
        | cons e _ => exact ⟨_, e⟩
      exact aux p.reverse he
  let m := max 1 (b + T.dMax - s * (T.pos u).im)
  let f (t : ℝ) : ℂ := T.pos u + ((s * (t*m) : ℝ) : ℂ) * Complex.I
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  have fy (t : ℝ) : s * (f t).im = s * (T.pos u).im + t*m := by
    simp only [f, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rcases hs with rfl | rfl <;> ring
  have hc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ z, Common T (f t) z ∧ axial T a s z := by
    rcases ht.1.eq_or_lt with he | ht
    · subst t
      obtain ⟨w, hw⟩ := hn
      obtain ⟨g, i, hi⟩ := T.mem_triVerts_of_adj hw
      exact ⟨u, by simpa [f] using vertex_common hi, Or.inl (Escape.suffix hu hp p.end_mem_support)⟩
    obtain ⟨z, hz, hy⟩ := common_height T (f t) (-s)
    have hi := (Complex.abs_re_le_norm _).trans hz.near
    simp only [f, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, abs_le] at hi
    exact ⟨z, hz, Or.inr ⟨by linarith [fy t, mul_pos ht hm], abs_le.mpr (by
      constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2])⟩⟩
  obtain ⟨z, hz, w, hw⟩ := follow (f := f) (by unfold f; fun_prop) (by simp [f]) hn
    (axial T a s) (Or.inl (Escape.suffix hu hp p.end_mem_support)) hc
  refine ⟨z, ?_, p.append w, ?_⟩
  · have hy := (Complex.abs_im_le_norm _).trans hz.near
    rw [Complex.sub_im, abs_le] at hy
    have hmy : b + T.dMax - s * (T.pos u).im ≤ m := le_max_right _ _
    have hy' := fy 1
    rcases hs with rfl | rfl <;> linarith
  · intro y hy
    exact (Walk.mem_support_append_iff p w).mp hy |>.elim
      (fun h => Or.inl (Escape.suffix hu hp h)) (hw _)

/-- Index the continuations in the order of Quad.arc. -/
def outlet (T : PeriodicTriangulation) (a : ℝ) : Fin 4 → T.V → Prop :=
  ![lateral T a (-1), axial T a (-1), lateral T a 1, axial T a 1]

theorem axial_far (h : axial T a s v) : a < s * (T.pos v).im ∧ |(T.pos v).re| ≤ a + T.dMax := by
  rcases h with h | h
  · obtain ⟨hx, hy⟩ := escape_end h
    exact ⟨hy, by linarith [T.dMax_pos]⟩
  · exact ⟨by linarith [h.1, T.dMax_pos], h.2⟩

theorem outlet_disjoint (ha : 0 ≤ a) {i j : Fin 4} (hij : i ≠ j)
    (h : outlet T a i v) (g : outlet T a j v) : False := by
  have hor (h : lateral T a (-1) v) (g : lateral T a 1 v) : False := by
    linarith [h.1, g.1]
  have vert (h : axial T a (-1) v) (g : axial T a 1 v) : False := by
    linarith [(axial_far h).1, (axial_far g).1]
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | exact hor h g
    | exact hor g h
    | exact vert h g
    | exact vert g h
    | exact lateral_axial (s := -1) (t := -1) (Or.inl rfl) (Or.inl rfl) h g
    | exact lateral_axial (s := -1) (t := 1) (Or.inl rfl) (Or.inr rfl) h g
    | exact lateral_axial (s := 1) (t := -1) (Or.inr rfl) (Or.inl rfl) h g
    | exact lateral_axial (s := 1) (t := 1) (Or.inr rfl) (Or.inr rfl) h g
    | exact lateral_axial (s := -1) (t := -1) (Or.inl rfl) (Or.inl rfl) g h
    | exact lateral_axial (s := -1) (t := 1) (Or.inl rfl) (Or.inr rfl) g h
    | exact lateral_axial (s := 1) (t := -1) (Or.inr rfl) (Or.inl rfl) g h
    | exact lateral_axial (s := 1) (t := 1) (Or.inr rfl) (Or.inr rfl) g h

theorem outlet_far {i : Fin 4} (h : outlet T a i v) :
    a < |(T.pos v).re| ∨ a < |(T.pos v).im| := by
  fin_cases i
  · left
    exact (show lateral T a (-1) v from h).1.trans_le (by simpa using neg_le_abs (T.pos v).re)
  · right
    exact (axial_far (s := -1) h).1.trans_le (by simpa using neg_le_abs (T.pos v).im)
  · left
    exact (show lateral T a 1 v from h).1.trans_le (by simpa using le_abs_self (T.pos v).re)
  · right
    exact (axial_far (s := 1) h).1.trans_le (by simpa using le_abs_self (T.pos v).im)

theorem outlet_not_mem (ha : T.dMax ≤ a) {i : Fin 4} (h : outlet T a i v) : v ∉ disk T a := by
  intro hv
  obtain ⟨hx, hy⟩ := disk_bounds ha hv
  have hz (s : ℝ) (hs : s = -1 ∨ s = 1) (h : axial T a s v) : False := by
    rcases h with h | h
    · exact escape_out hs h hv
    · rw [abs_le] at hy
      rcases hs with rfl | rfl <;> linarith [h.1, T.dMax_pos]
  rw [abs_le] at hx
  fin_cases i
  · linarith [(show lateral T a (-1) v from h).1]
  · exact hz _ (Or.inl rfl) h
  · linarith [(show lateral T a 1 v from h).1]
  · exact hz _ (Or.inr rfl) h

/-- Continue an arbitrary exit to a site as far away as desired.
The source site in the disk is the only allowed exception. -/
theorem outlet_walk (hR : 2*T.dMax ≤ R) {i : Fin 4} (hv : v ∈ (quad T hR).arc i) (b : ℝ) :
    ∃ z, b ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z, ∀ y ∈ w.support, y = v ∨ outlet T (R/2) i y := by
  have xray (s : ℝ) (hs : s = -1 ∨ s = 1) (u : T.V) (ha : v ∈ disk T (R/2))
      (e : T.G.Adj v u) (hu : R/2 < s * (T.pos u).re) :
      ∃ z, b ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z, ∀ y ∈ w.support, y = v ∨ lateral T (R/2) s y := by
    have hy := (disk_bounds (by linarith) ha).2
    have hu' : |(T.pos u).im| ≤ R/2 + 2*T.dMax := by
      rw [abs_le] at hy ⊢
      constructor <;> linarith [edge_y (Or.inr e)]
    obtain ⟨z, hz, p, hp⟩ := horizontal_ray hs hu hu' ⟨_, e.symm⟩ b
    refine ⟨z, ?_, .cons e p, fun y h => (List.mem_cons.mp h).imp_right (hp _)⟩
    refine hz.trans (le_trans ?_ (Complex.abs_re_le_norm _))
    rcases hs with rfl | rfl <;> simp [neg_le_abs, le_abs_self]
  have yray (s : ℝ) (hs : s = -1 ∨ s = 1) (u : T.V) (e : T.G.Adj v u)
      (hu : Escape T (R/2) s u) :
      ∃ z, b ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z, ∀ y ∈ w.support, y = v ∨ axial T (R/2) s y := by
    obtain ⟨z, hz, p, hp⟩ := vertical_ray hs hu ⟨_, e.symm⟩ b
    refine ⟨z, ?_, .cons e p, fun y h => (List.mem_cons.mp h).imp_right (hp _)⟩
    refine hz.trans (le_trans ?_ (Complex.abs_im_le_norm _))
    rcases hs with rfl | rfl <;> simp [neg_le_abs, le_abs_self]
  fin_cases i <;> obtain ⟨h, u, hu, e⟩ := Finset.mem_filter.mp hv
  · exact xray _ (Or.inl rfl) u h e (by unfold west at hu; linarith)
  · exact yray _ (Or.inl rfl) u e hu
  · exact xray _ (Or.inr rfl) u h e (by unfold east at hu; linarith)
  · exact yray _ (Or.inr rfl) u e hu

end
end PercolationRSW.Garban.Grid.QuadDisk
