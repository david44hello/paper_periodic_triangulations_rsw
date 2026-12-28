-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FourArmGrid
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# A complete quadrilateral on the induced primal graph

Take the vertical strip of half-width a = R/2. Mark its left and right
exits using the sites with a neighbor strictly beyond that side. At each
end of the strip remove the sites which can reach height a + 3 dMax in
that direction while staying in the end, strictly beyond the square.
Their neighbors in the domain give the bottom and top sides. This
convention handles edges going diagonally out through a corner.

For coverage, label each black site by whether it is connected to the
left side and each white site by whether it is connected to the bottom.
Give the exterior sites the corresponding side labels. If both crossings
fail, opposite labels cannot be adjacent. Open patches around the labels
and Poincaré–Miranda rule this out. For exclusion, extend each crossing
into its own exterior and use straight-edge planarity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.Garban.Grid.QuadDisk

open PeriodicTriangulation SimpleGraph
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {a : ℝ} {v u : T.V}

/-- The vertices of the smallest simplex containing a point occur in
every incident closed triangle. -/
def Common (T : PeriodicTriangulation) (z : ℂ) (v : T.V) : Prop :=
  ∀ t : T.F, z ∈ closedTriangle (T.triPos t) → ∃ j, T.triVerts t j = v

lemma vertex_common {t : T.F} {j : Fin 3} (hv : T.triVerts t j = v) :
    Common T (T.pos v) v := by
  have h : T.pos v ∈ closedTriangle (T.triPos t) := by
    rw [← hv]
    fin_cases j
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [triPos]⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [triPos]⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp [triPos]⟩
  intro t' h'
  rcases mem_closedTriangle_iff_open_or_edge_or_vert _ h' with ho | ⟨k, he⟩ | ⟨k, hk⟩
  · rw [T.eq_of_mem_openTriangle_mem_closedTriangle ho h]
    exact ⟨j, hv⟩
  · exact (T.vertex_not_mem_openSeg hv (T.tri_adj t' _ _
      (show k + 1 ≠ k + 2 by fin_cases k <;> decide)) he).elim
  · exact ⟨k, T.pos_injective hk.symm⟩

lemma edge_common {z : ℂ} (h : T.G.Adj u v)
    (hz : z ∈ openSeg (T.pos u) (T.pos v)) : Common T z u ∧ Common T z v := by
  constructor
  all_goals
    intro t ht
    rcases mem_closedTriangle_iff_open_or_edge_or_vert _ ht with ho | ⟨k, he⟩ | ⟨k, hk⟩
    · obtain ⟨r, hr, hr', he⟩ := hz
      exact (Set.disjoint_left.mp (T.openTriangle_disjoint_closedSeg t h) ho
        ⟨r, hr.le, hr'.le, he⟩).elim
    · have hk := T.tri_adj t _ _ (show k + 1 ≠ k + 2 by fin_cases k <;> decide)
      have heq : s(u, v) = s(T.triVerts t (k + 1), T.triVerts t (k + 2)) := by
        by_contra ne
        exact Set.disjoint_left.mp (T.edges_planar h hk ne) hz he
      rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        first | exact ⟨_, hu.symm⟩ | exact ⟨_, hv.symm⟩
    · rw [hk] at hz
      exact (T.vertex_not_mem_openSeg (t := t) (jv := k) rfl h hz).elim

lemma common_extreme (T : PeriodicTriangulation) (z : ℂ) (s : ℝ) :
    ∃ v, Common T z v ∧ s * (T.pos v).re ≤ s * z.re := by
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
    have hr := congrArg Complex.re he
    simp only [triPos, Complex.add_re, Complex.re_ofReal_mul] at hr
    linarith only [mul_lt_mul_of_pos_left h0 hb, mul_lt_mul_of_pos_left h1 hc',
      mul_lt_mul_of_pos_left h2 hd, congrArg (s * ·) hr, congrArg (· * (s * z.re)) hs]
  · have hh := edge_common (T.tri_adj t _ _
      (show k + 1 ≠ k + 2 by fin_cases k <;> decide)) he
    by_contra! hn
    have h0 := hn _ hh.1
    have h1 := hn _ hh.2
    obtain ⟨r, hr, hr', he⟩ := he
    have hre := congrArg Complex.re he
    simp only [triPos, Complex.add_re, Complex.re_ofReal_mul] at hre
    linarith only [mul_lt_mul_of_pos_left h0 (sub_pos.mpr hr'),
      mul_lt_mul_of_pos_left h1 hr, congrArg (s * ·) hre]
  · rw [hk]
    exact ⟨_, vertex_common (t := t) (j := k) rfl, le_rfl⟩

lemma Common.near {z : ℂ} (h : Common T z v) : ‖T.pos v - z‖ ≤ T.dMax := by
  obtain ⟨t, ht⟩ := T.closedTri_cover z
  obtain ⟨j, rfl⟩ := h t ht
  exact T.dist_vert_le_dMax_of_mem_closedTriangle t ht j

private lemma common_strip (ha : T.dMax ≤ a) {z : ℂ} (hz : |z.re| ≤ a) :
    ∃ v, Common T z v ∧ |(T.pos v).re| ≤ a := by
  rw [abs_le] at hz
  rcases le_total 0 z.re with h | h
  · obtain ⟨v, hv, hx⟩ := common_extreme T z 1
    have h' := (Complex.abs_re_le_norm _).trans hv.near
    rw [Complex.sub_re, abs_le] at h'
    exact ⟨v, hv, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨v, hv, hx⟩ := common_extreme T z (-1)
    have h' := (Complex.abs_re_le_norm _).trans hv.near
    rw [Complex.sub_re, abs_le] at h'
    exact ⟨v, hv, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Points whose every incident face has a vertex with property P. -/
def patch (T : PeriodicTriangulation) (P : T.V → Prop) : Set ℂ :=
  {z | ∀ t, z ∈ closedTriangle (T.triPos t) → ∃ j, P (T.triVerts t j)}

lemma Common.mem {z : ℂ} (h : Common T z v) {P : T.V → Prop} (hp : P v) :
    z ∈ patch T P := by
  intro t ht
  obtain ⟨j, rfl⟩ := h t ht
  exact ⟨j, hp⟩

lemma patch_open (T : PeriodicTriangulation) (P : T.V → Prop) :
    IsOpen (patch T P) := by
  rw [Metric.isOpen_iff]
  intro z hz
  let F := (T.ballFacesFinset z (T.dMax + 1)).filter fun t => ¬ ∃ j, P (T.triVerts t j)
  let K := ⋃ t ∈ (F : Set T.F), closedTriangle (T.triPos t)
  have hK : IsClosed K :=
    F.finite_toSet.isClosed_biUnion fun t _ => isClosed_closedTriangle (T.triPos t)
  have hn : z ∉ K := by
    intro h
    simp only [K, Set.mem_iUnion, Finset.mem_coe] at h
    obtain ⟨t, ht, he⟩ := h
    exact (Finset.mem_filter.mp ht).2 (hz t he)
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hn
  refine ⟨min 1 r, lt_min one_pos hr, ?_⟩
  intro y hy t ht
  rw [Metric.mem_ball, lt_min_iff] at hy
  by_contra h
  apply hs (Metric.mem_ball.mpr hy.2)
  have hf : t ∈ T.ballFacesFinset z (T.dMax + 1) := by
    refine T.mem_ballFacesFinset_of_verts_le _ _ fun j => ?_
    rw [← dist_eq_norm]
    refine (dist_triangle _ y _).trans (add_le_add ?_ hy.1.le)
    rw [dist_eq_norm]
    exact T.dist_vert_le_dMax_of_mem_closedTriangle t ht j
  exact Set.mem_biUnion (show t ∈ (F : Set T.F) from Finset.mem_filter.mpr ⟨hf, h⟩) ht

def Apart (T : PeriodicTriangulation) (P Q : T.V → Prop) : Prop :=
  ∀ ⦃u v⦄, P u → Q v → u = v ∨ T.G.Adj u v → False

lemma Apart.disjoint {P Q : T.V → Prop} (h : Apart T P Q) :
    Disjoint (patch T P) (patch T Q) := by
  apply Set.disjoint_left.mpr
  intro z hp hq
  obtain ⟨t, ht⟩ := T.closedTri_cover z
  obtain ⟨i, hi⟩ := hp t ht
  obtain ⟨j, hj⟩ := hq t ht
  exact h hi hj (if e : i = j then Or.inl (congrArg _ e) else Or.inr (T.tri_adj _ _ _ e))

/-- A continuous function detecting each open patch. -/
private lemma detector (T : PeriodicTriangulation) (P : T.V → Prop) :
    ∃ f : ℂ → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, z ∈ patch T P ↔ 0 < f z) := by
  rcases (patch T P)ᶜ.eq_empty_or_nonempty with h | h
  · have he : patch T P = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      by_contra hm
      have hz : z ∈ (patch T P)ᶜ := hm
      simp [h] at hz
    exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, by simp [he]⟩
  · refine ⟨(Metric.infDist · (patch T P)ᶜ), Metric.continuous_infDist_pt _,
      fun _ => Metric.infDist_nonneg, fun z => ?_⟩
    rw [← (patch_open T P).isClosed_compl.notMem_iff_infDist_pos h]
    simp

private lemma continuous_xy {X : Type*} [TopologicalSpace X] {p : X → ℂ}
    (hx : Continuous fun x => (p x).re) (hy : Continuous fun x => (p x).im) :
    Continuous p := by
  have h : Continuous fun x => ((p x).re : ℂ) + ((p x).im : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp hx).add
      ((Complex.continuous_ofReal.comp hy).mul continuous_const)
  simpa using h

/-- At every point some label occurs on every incident face. Two opposite
labels cannot both do this. Interpolating gives a continuous vector with
no zero, impossible if the labels satisfy the four boundary conditions. -/
private lemma four_labels (T : PeriodicTriangulation) (L R B U : T.V → Prop)
    (cover : ∀ v, (∃ w, T.G.Adj v w) → L v ∨ R v ∨ B v ∨ U v)
    (horizontal : Apart T L R) (vertical : Apart T B U)
    (A : ℝ) (hL : ∀ v, (T.pos v).re ≤ -A + T.dMax → L v)
    (hR : ∀ v, A - T.dMax ≤ (T.pos v).re → R v)
    (hB : ∀ v, (T.pos v).im ≤ -A + T.dMax → ¬ U v)
    (hU : ∀ v, A - T.dMax ≤ (T.pos v).im → ¬ B v) : False := by
  obtain ⟨l, hl, hl₀, el⟩ := detector T L
  obtain ⟨r, hr, hr₀, er⟩ := detector T R
  obtain ⟨b, hb, hb₀, eb⟩ := detector T B
  obtain ⟨u, hu, hu₀, eu⟩ := detector T U
  let p : ℝ × ℝ → ℂ := fun t => ⟨(2*t.1 - 1)*A, (2*t.2 - 1)*A⟩
  have hp : Continuous p := by apply continuous_xy <;> dsimp [p] <;> fun_prop
  have left (y : ℝ) : r (p (0,y)) - l (p (0,y)) ≤ 0 := by
    obtain ⟨v, hv, _⟩ := common_extreme T (p (0,y)) 1
    have hx := (Complex.abs_re_le_norm _).trans hv.near
    rw [Complex.sub_re, abs_le] at hx
    have hl' := hv.mem (P := L) (hL v (by dsimp [p] at hx; linarith))
    exact sub_nonpos.mpr ((not_lt.mp (fun ht =>
      Set.disjoint_left.mp horizontal.disjoint hl' ((er _).mpr ht))).trans (hl₀ _))
  have right (y : ℝ) : 0 ≤ r (p (1,y)) - l (p (1,y)) := by
    obtain ⟨v, hv, _⟩ := common_extreme T (p (1,y)) 1
    have hx := (Complex.abs_re_le_norm _).trans hv.near
    rw [Complex.sub_re, abs_le] at hx
    have hr' := hv.mem (P := R) (hR v (by dsimp [p] at hx; linarith))
    exact sub_nonneg.mpr ((not_lt.mp (fun ht =>
      Set.disjoint_left.mp horizontal.disjoint ((el _).mpr ht) hr')).trans (hr₀ _))
  have bottom (x : ℝ) : u (p (x,0)) - b (p (x,0)) ≤ 0 := by
    refine sub_nonpos.mpr ((not_lt.mp ?_).trans (hb₀ _))
    intro h
    obtain ⟨t, ht⟩ := T.closedTri_cover (p (x,0))
    obtain ⟨j, hj⟩ := (eu _).mpr h t ht
    have hx := (Complex.abs_im_le_norm _).trans (T.dist_vert_le_dMax_of_mem_closedTriangle t ht j)
    rw [Complex.sub_im, abs_le] at hx
    exact hB _ (by dsimp [p] at hx; linarith) hj
  have top (x : ℝ) : 0 ≤ u (p (x,1)) - b (p (x,1)) := by
    refine sub_nonneg.mpr ((not_lt.mp ?_).trans (hu₀ _))
    intro h
    obtain ⟨t, ht⟩ := T.closedTri_cover (p (x,1))
    obtain ⟨j, hj⟩ := (eb _).mpr h t ht
    have hx := (Complex.abs_im_le_norm _).trans (T.dist_vert_le_dMax_of_mem_closedTriangle t ht j)
    rw [Complex.sub_im, abs_le] at hx
    exact hU _ (by dsimp [p] at hx; linarith) hj
  obtain ⟨t, _, h, k⟩ := poincare_miranda_2d
    (fun t => r (p t) - l (p t)) (fun t => u (p t) - b (p t))
    ((hr.comp hp).sub (hl.comp hp)).continuousOn ((hu.comp hp).sub (hb.comp hp)).continuousOn
    (fun y _ => left y) (fun y _ => right y) (fun x _ => bottom x) (fun x _ => top x)
  have H : p t ∈ patch T R ↔ p t ∈ patch T L := by rw [er, el, sub_eq_zero.mp h]
  have V : p t ∈ patch T U ↔ p t ∈ patch T B := by rw [eu, eb, sub_eq_zero.mp k]
  obtain ⟨v, hv, _⟩ := common_extreme T (p t) 1
  obtain ⟨f, hf⟩ := T.closedTri_cover (p t)
  obtain ⟨i, rfl⟩ := hv f hf
  rcases cover _ ⟨_, T.tri_adj f i (i + 1) (by fin_cases i <;> decide)⟩ with hl' | hr' | hb' | hu'
  · exact Set.disjoint_left.mp horizontal.disjoint (hv.mem hl') (H.mpr (hv.mem hl'))
  · exact Set.disjoint_left.mp horizontal.disjoint (H.mp (hv.mem hr')) (hv.mem hr')
  · exact Set.disjoint_left.mp vertical.disjoint (hv.mem hb') (V.mpr (hv.mem hb'))
  · exact Set.disjoint_left.mp vertical.disjoint (V.mp (hv.mem hu')) (hv.mem hu')

/-! ### The two ends of the strip -/

/-- The end of the strip above (s = 1) or below (s = -1) the square. -/
def EndSite (T : PeriodicTriangulation) (a s : ℝ) (v : T.V) : Prop :=
  |(T.pos v).re| ≤ a ∧ a < s * (T.pos v).im

/-- The part of an end which connects to the distant line in that end. -/
def Escape (T : PeriodicTriangulation) (a s : ℝ) (v : T.V) : Prop :=
  ∃ w, a + 3 * T.dMax ≤ s * (T.pos w).im ∧
    ∃ p : T.G.Walk v w, ∀ z ∈ p.support, EndSite T a s z

variable {s : ℝ}

private lemma Escape.start (h : Escape T a s v) : EndSite T a s v := by
  obtain ⟨w, _, p, hp⟩ := h
  exact hp v p.start_mem_support

private lemma Escape.step (h : Escape T a s v) (hu : EndSite T a s u)
    (e : T.G.Adj u v) : Escape T a s u := by
  obtain ⟨w, hw, p, hp⟩ := h
  refine ⟨w, hw, .cons e p, fun z hz => ?_⟩
  rcases List.mem_cons.mp hz with rfl | h'
  · exact hu
  · exact hp z h'

lemma Escape.suffix {w : T.V} (hw : a + 3 * T.dMax ≤ s * (T.pos w).im)
    {p : T.G.Walk v w} (hp : ∀ z ∈ p.support, EndSite T a s z)
    (hu : u ∈ p.support) : Escape T a s u :=
  ⟨w, hw, p.dropUntil u hu, fun z hz => hp z (p.support_dropUntil_subset_support hu hz)⟩

private lemma escape_far (hx : |(T.pos v).re| ≤ a)
    (hy : a + 3 * T.dMax ≤ s * (T.pos v).im) : Escape T a s v := by
  refine ⟨v, hy, .nil, fun z hz => ?_⟩
  simp only [Walk.support_nil, List.mem_singleton] at hz
  subst z
  exact ⟨hx, by linarith [T.dMax_pos]⟩

private lemma im_near {z w : ℂ} (hs : s = -1 ∨ s = 1) (hn : ‖z - w‖ ≤ T.dMax) :
    s * w.im - T.dMax ≤ s * z.im ∧ s * z.im ≤ s * w.im + T.dMax := by
  have h := (Complex.abs_im_le_norm _).trans hn
  rw [Complex.sub_im, abs_le] at h
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-- Reachability is constant along an arbitrary connected set in the
strip with clearance from the horizontal cut. The witnesses at the
strip edges can be chosen on the correct side by convexity. -/
private lemma escape_patch (ha : T.dMax ≤ a) (hs : s = -1 ∨ s = 1)
    {S : Set ℂ} (hc : IsPreconnected S)
    (hS : ∀ z ∈ S, |z.re| ≤ a ∧ a + T.dMax < s * z.im)
    (hv : T.pos v ∈ S) (hx : |(T.pos v).re| ≤ a) (hn : ∃ w, T.G.Adj v w)
    {z : ℂ} (hz : z ∈ S) (hy : a + 4 * T.dMax ≤ s * z.im) : Escape T a s v := by
  let P := Escape T a s
  let Q := fun u => EndSite T a s u ∧ ¬ P u
  have sep : Apart T P Q := by
    rintro i j hi ⟨hj, h⟩ (rfl | e)
    · exact h hi
    · exact h (Escape.step hi hj e.symm)
  have cover : S ⊆ patch T P ∪ patch T Q := by
    intro w hw
    obtain ⟨wx, wy⟩ := hS w hw
    obtain ⟨u, hu, ux⟩ := common_strip ha wx
    by_cases h : P u
    · exact Or.inl (hu.mem h)
    · exact Or.inr (hu.mem (P := Q) ⟨⟨ux, by linarith [(im_near hs hu.near).1]⟩, h⟩)
  obtain ⟨u, hu, ux⟩ := common_strip ha (hS z hz).1
  have hp : z ∈ patch T P := hu.mem (P := P)
    (escape_far ux (by linarith [(im_near hs hu.near).1]))
  by_contra h
  obtain ⟨w, hw⟩ := hn
  obtain ⟨t, j, ht⟩ := T.mem_triVerts_of_adj hw
  have hq : T.pos v ∈ patch T Q := (vertex_common ht).mem (P := Q)
    ⟨⟨hx, by linarith [(hS _ hv).2, T.dMax_pos]⟩, h⟩
  obtain ⟨y, _, hp', hq'⟩ := hc _ _ (patch_open T P) (patch_open T Q) cover
    ⟨z, hz, hp⟩ ⟨T.pos v, hv, hq⟩
  exact Set.disjoint_left.mp sep.disjoint hp' hq'

private lemma escape_high (ha : T.dMax ≤ a) (hs : s = -1 ∨ s = 1)
    (hn : ∃ w, T.G.Adj v w) (hx : |(T.pos v).re| ≤ a)
    (hy : a + T.dMax < s * (T.pos v).im) : Escape T a s v := by
  let γ : ℝ → ℂ := fun r => ⟨(T.pos v).re, (T.pos v).im + r * s * (3 * T.dMax)⟩
  have hc : Continuous γ := by apply continuous_xy <;> dsimp [γ] <;> fun_prop
  apply escape_patch ha hs (isPreconnected_Icc.image γ hc.continuousOn
    (s := Set.Icc (0 : ℝ) 1)) _ _ hx hn (Set.mem_image_of_mem γ (Set.right_mem_Icc.mpr zero_le_one))
  · dsimp [γ]
    rcases hs with rfl | rfl <;> linarith
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨hx, ?_⟩
    dsimp [γ]
    rcases hs with rfl | rfl <;> linarith [mul_nonneg hr.1 T.dMax_nonneg]
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩

/-! ### The finite domain and its four sides -/

/-- The nonisolated sites of the strip left after cutting off both ends.
Here a is the half side length. -/
def disk (T : PeriodicTriangulation) (a : ℝ) : Finset T.V :=
  (T.ballVertsFinset 0 (2*a + T.dMax)).filter fun v =>
    (∃ w, T.G.Adj v w) ∧ |(T.pos v).re| ≤ a ∧ ¬ Escape T a (-1) v ∧ ¬ Escape T a 1 v

/-- Neighbors inside the domain of the specified exterior sites. -/
def side (T : PeriodicTriangulation) (a : ℝ) (P : T.V → Prop) : Finset T.V :=
  (disk T a).filter fun v => ∃ u, P u ∧ T.G.Adj v u

def west (T : PeriodicTriangulation) (a : ℝ) (v : T.V) : Prop := (T.pos v).re < -a
def east (T : PeriodicTriangulation) (a : ℝ) (v : T.V) : Prop := a < (T.pos v).re

private lemma height (ha : T.dMax ≤ a)
    (hn : ∃ w, T.G.Adj v w) (hx : |(T.pos v).re| ≤ a)
    (hb : ¬ Escape T a (-1) v) (ht : ¬ Escape T a 1 v) :
    |(T.pos v).im| ≤ a + T.dMax := by
  have h₁ := not_lt.mp fun h => hb (escape_high ha (Or.inl rfl) hn hx h)
  have h₂ := not_lt.mp fun h => ht (escape_high ha (Or.inr rfl) hn hx h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mem_disk (ha : T.dMax ≤ a) :
    v ∈ disk T a ↔ (∃ w, T.G.Adj v w) ∧ |(T.pos v).re| ≤ a ∧
      ¬ Escape T a (-1) v ∧ ¬ Escape T a 1 v := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨⟨w, hw⟩, hx, hb, ht⟩ := h
  have hy := height ha ⟨w, hw⟩ hx hb ht
  apply T.mem_ballVertsFinset_of_adj _ _ hw
  rw [sub_zero]
  linarith [Complex.norm_le_abs_re_add_abs_im (T.pos v)]

theorem square_subset (ha : T.dMax ≤ a) (hn : ∃ w, T.G.Adj v w)
    (hx : |(T.pos v).re| ≤ a) (hy : |(T.pos v).im| ≤ a) : v ∈ disk T a := by
  rw [abs_le] at hy
  exact (mem_disk ha).mpr ⟨hn, hx, fun h => by linarith [h.start.2],
    fun h => by linarith [h.start.2]⟩

theorem disk_bounds (ha : T.dMax ≤ a) (hv : v ∈ disk T a) :
    |(T.pos v).re| ≤ a ∧ |(T.pos v).im| ≤ a + T.dMax := by
  obtain ⟨hn, hx, hb, ht⟩ := (mem_disk ha).mp hv
  exact ⟨hx, height ha hn hx hb ht⟩

lemma escape_out (hs : s = -1 ∨ s = 1) (h : Escape T a s v) :
    v ∉ disk T a := by
  intro hv
  obtain ⟨_, _, _, hb, ht⟩ := Finset.mem_filter.mp hv
  rcases hs with rfl | rfl
  · exact hb h
  · exact ht h

lemma edge_x (h : u = v ∨ T.G.Adj u v) :
    -T.dMax ≤ (T.pos u).re - (T.pos v).re ∧ (T.pos u).re - (T.pos v).re ≤ T.dMax := by
  rw [← abs_le, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases h with rfl | h
  · simpa using T.dMax_nonneg
  · exact T.edge_dist_le_dMax h

lemma edge_y (h : u = v ∨ T.G.Adj u v) :
    -T.dMax ≤ (T.pos u).im - (T.pos v).im ∧ (T.pos u).im - (T.pos v).im ≤ T.dMax := by
  rw [← abs_le, ← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  rcases h with rfl | h
  · simpa using T.dMax_nonneg
  · exact T.edge_dist_le_dMax h

/-! ### Coverage by the crossings -/

variable {P Q : T.V → Prop} {ω : T.V → Bool}

/-- One color has two labels. A site in the disk receives the first
label exactly if connected to the source side in that color. -/
private def firstLabel (T : PeriodicTriangulation) (a : ℝ) (ω : T.V → Bool)
    (P : T.V → Prop) (v : T.V) : Prop :=
  P v ∨ Cluster.Connected T.G (disk T a) (side T a P) ω v

private def secondLabel (T : PeriodicTriangulation) (a : ℝ) (ω : T.V → Bool)
    (P Q : T.V → Prop) (v : T.V) : Prop :=
  Q v ∨ v ∈ disk T a ∧ ω v = true ∧ ¬ Cluster.Connected T.G (disk T a) (side T a P) ω v

private lemma labels_apart (h : ω ∉ Cluster.crossing T.G (disk T a) (side T a P) (side T a Q))
    (hP : ∀ v, P v → v ∉ disk T a) (hQ : ∀ v, Q v → v ∉ disk T a)
    (hPQ : Apart T P Q) :
    Apart T (firstLabel T a ω P) (secondLabel T a ω P Q) := by
  intro x y hx hy e
  rcases hx with hx | hx <;> rcases hy with hy | ⟨hd, hw, hn⟩
  · exact hPQ hx hy e
  · rcases e with rfl | e
    · exact hP _ hx hd
    apply hn
    refine ⟨y, Finset.mem_filter.mpr ⟨hd, x, hx, e.symm⟩, .nil, ?_⟩
    simpa using And.intro hd hw
  · have hd : x ∈ disk T a := by
      obtain ⟨z, _, p, hp⟩ := hx
      exact (hp _ p.start_mem_support).1
    rcases e with rfl | e
    · exact hQ _ hy hd
    exact h ⟨x, Finset.mem_filter.mpr ⟨hd, y, hy, e⟩, hx⟩
  · apply hn
    rcases e with rfl | e
    · exact hx
    obtain ⟨z, hz, p, hp⟩ := hx
    refine ⟨z, hz, .cons e.symm p, fun w hw' => ?_⟩
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact ⟨hd, hw⟩
    · exact hp _ hw'

private lemma covered (ha : T.dMax ≤ a) (ω : T.V → Bool) :
    ω ∈ Cluster.crossing T.G (disk T a) (side T a (west T a)) (side T a (east T a)) ∨
    flipConfig ω ∈ Cluster.crossing T.G (disk T a)
      (side T a (Escape T a (-1))) (side T a (Escape T a 1)) := by
  by_contra! hn
  have hW (v : T.V) (h : west T a v) (hd : v ∈ disk T a) : False :=
    not_lt.mpr (abs_le.mp (disk_bounds ha hd).1).1 h
  have hE (v : T.V) (h : east T a v) (hd : v ∈ disk T a) : False :=
    not_lt.mpr (abs_le.mp (disk_bounds ha hd).1).2 h
  have hH : Apart T (west T a) (east T a) := by
    intro u v hu hv e
    unfold west at hu
    unfold east at hv
    linarith [edge_x e, T.dMax_pos]
  have hV : Apart T (Escape T a (-1)) (Escape T a 1) := by
    intro u v hu hv e
    linarith [hu.start.2, hv.start.2, edge_y e, T.dMax_pos]
  refine four_labels T _ _ _ _ ?_ (labels_apart hn.1 hW hE hH)
    (labels_apart hn.2 (fun _ => escape_out (Or.inl rfl)) (fun _ => escape_out (Or.inr rfl)) hV)
    (a + 4 * T.dMax) ?_ ?_ ?_ ?_
  · intro v hadj
    by_cases hw : west T a v
    · exact Or.inl (Or.inl hw)
    by_cases he : east T a v
    · exact Or.inr (Or.inl (Or.inl he))
    by_cases hb : Escape T a (-1) v
    · exact Or.inr (Or.inr (Or.inl (Or.inl hb)))
    by_cases ht : Escape T a 1 v
    · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
    have hd : v ∈ disk T a := (mem_disk ha).mpr
      ⟨hadj, abs_le.mpr ⟨not_lt.mp hw, not_lt.mp he⟩, hb, ht⟩
    cases hc : ω v with
    | true =>
      by_cases h : Cluster.Connected T.G (disk T a) (side T a (west T a)) ω v
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr ⟨hd, hc, h⟩))
    | false =>
      right; right
      by_cases h : Cluster.Connected T.G (disk T a) (side T a (Escape T a (-1))) (flipConfig ω) v
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr ⟨hd, by simp [flipConfig, hc], h⟩)
  · intro v hv
    exact Or.inl (by unfold west; linarith [T.dMax_pos])
  · intro v hv
    exact Or.inl (by unfold east; linarith [T.dMax_pos])
  · rintro v hv (h | ⟨hd, _⟩)
    · linarith [h.start.2, T.dMax_pos]
    · linarith [(abs_le.mp (disk_bounds ha hd).2).1, T.dMax_pos]
  · rintro v hv (h | ⟨w, _, p, hp⟩)
    · linarith [h.start.2, T.dMax_pos]
    · have hd := (hp v p.start_mem_support).1
      linarith [(abs_le.mp (disk_bounds ha hd).2).2, T.dMax_pos]

/-! ### Excluding simultaneous crossings -/

private lemma curve {x y : T.V} (p : T.G.Walk x y) (hne : x ≠ y) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = T.pos x ∧ γ 1 = T.pos y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ p.support, ∃ v ∈ p.support,
        T.G.Adj u v ∧ γ t ∈ closedSeg (T.pos u) (T.pos v) := by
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
  · intro t ht
    obtain ⟨i, hi, he⟩ := plCurve_mem_seg pts hn ht
    have hi' : i + 1 < p.support.length := by simpa [pts] using hi
    refine ⟨_, List.getElem_mem (show i < p.support.length by omega),
      _, List.getElem_mem hi', (List.isChain_iff_getElem.mp p.isChain_adj_support) i hi', ?_⟩
    simpa [pts] using he

private lemma interval_combo {x y a t : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : -a ≤ (1-t)*x + t*y ∧ (1-t)*x + t*y ≤ a := by
  rw [abs_le] at hx hy
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hy.1 ht]
  · linarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hy.2 ht]

/-- A version of the rectangle crossing lemma for actual graph walks.
Only the transverse coordinate needs to stay in the specified interval. -/
theorem strip_walks_meet {x y z w : T.V} {b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : T.G.Walk x y) (q : T.G.Walk z w)
    (hx : (T.pos x).re ≤ -a) (hy : a ≤ (T.pos y).re)
    (hz : (T.pos z).im ≤ -b) (hw : b ≤ (T.pos w).im)
    (hp : ∀ u ∈ p.support, |(T.pos u).im| ≤ b)
    (hq : ∀ u ∈ q.support, |(T.pos u).re| ≤ a) :
    ∃ v ∈ p.support, v ∈ q.support := by
  obtain ⟨f, hf, hf₀, hf₁, hpf⟩ := curve p (by rintro rfl; linarith)
  obtain ⟨g, hg, hg₀, hg₁, hqg⟩ := curve q (by rintro rfl; linarith)
  have hH (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : -b ≤ (f s).im ∧ (f s).im ≤ b := by
    obtain ⟨u, hu, v, hv, _, t, ht, ht', e⟩ := hpf s hs
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact interval_combo (hp _ hu) (hp _ hv) ht ht'
  have hV (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : -a ≤ (g s).re ∧ (g s).re ≤ a := by
    obtain ⟨u, hu, v, hv, _, t, ht, ht', e⟩ := hqg s hs
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact interval_combo (hq _ hu) (hq _ hv) ht ht'
  obtain ⟨s, hs, t, ht, e⟩ := continuous_crossings_intersect hf hg hH
    (by rwa [hf₀] : (f 0).re ≤ -a) (by rwa [hf₁] : a ≤ (f 1).re)
    hV (by rwa [hg₀]) (by rwa [hg₁])
  obtain ⟨i, hi, j, hj, hij, h₁⟩ := hpf s hs
  obtain ⟨k, hk, l, hl, hkl, h₂⟩ := hqg t ht
  by_contra! h
  have ne {i j} (hi : i ∈ p.support) (hj : j ∈ q.support) : i ≠ j :=
    fun eq => h i hi (eq.symm ▸ hj)
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints hij hkl
    (ne hi hk) (ne hi hl) (ne hj hk) (ne hj hl)) (e ▸ h₁) h₂

private lemma extend_horiz (ha : T.dMax ≤ a) {x y : T.V}
    (hx : x ∈ side T a (west T a)) (hy : y ∈ side T a (east T a))
    (p : T.G.Walk x y) (hp : ∀ v ∈ p.support, v ∈ disk T a) :
    ∃ x' y', (T.pos x').re ≤ -a ∧ a ≤ (T.pos y').re ∧
      ∃ p' : T.G.Walk x' y', (∀ v ∈ p'.support, |(T.pos v).im| ≤ a + 2 * T.dMax) ∧
        ∀ v ∈ p'.support, |(T.pos v).re| ≤ a → v ∈ p.support := by
  obtain ⟨hdx, x', hx', ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨hdy, y', hy', ey⟩ := Finset.mem_filter.mp hy
  unfold west at hx'
  unfold east at hy'
  let p' := Walk.cons ex.symm (p.append (Walk.cons ey .nil))
  have cases' (v : T.V) (h : v ∈ p'.support) : v = x' ∨ v = y' ∨ v ∈ p.support := by
    simp only [p', Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
      Walk.support_nil, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr p.end_mem_support)
    · exact Or.inr (Or.inl rfl)
  have outer {i j : T.V} (e : T.G.Adj i j) (hi : i ∈ disk T a) :
      |(T.pos j).im| ≤ a + 2 * T.dMax := by
    have hi' := abs_le.mp (disk_bounds ha hi).2
    exact abs_le.mpr ⟨by linarith [edge_y (.inr e)], by linarith [edge_y (.inr e)]⟩
  refine ⟨x', y', hx'.le, hy'.le, p', ?_, ?_⟩
  · intro v hv
    rcases cases' v hv with rfl | rfl | h
    · exact outer ex hdx
    · exact outer ey hdy
    · exact (disk_bounds ha (hp v h)).2.trans (by linarith [T.dMax_nonneg])
  · intro v hv h
    rw [abs_le] at h
    rcases cases' v hv with rfl | rfl | he
    · linarith
    · linarith
    · exact he

private lemma extend_vert (ha : T.dMax ≤ a) {z w : T.V}
    (hz : z ∈ side T a (Escape T a (-1))) (hw : w ∈ side T a (Escape T a 1))
    (q : T.G.Walk z w) (hq : ∀ v ∈ q.support, v ∈ disk T a) :
    ∃ z' w', (T.pos z').im ≤ -(a + 2 * T.dMax) ∧ a + 2 * T.dMax ≤ (T.pos w').im ∧
      ∃ q' : T.G.Walk z' w', (∀ v ∈ q'.support, |(T.pos v).re| ≤ a) ∧
        ∀ v ∈ q'.support, v ∈ disk T a → v ∈ q.support := by
  obtain ⟨_, i, ⟨z', hz', p, hp⟩, ez⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, j, ⟨w', hw', r, hr⟩, ew⟩ := Finset.mem_filter.mp hw
  let q' := (Walk.cons ez p).reverse.append (q.append (Walk.cons ew r))
  have cases' (v : T.V) (h : v ∈ q'.support) : v ∈ p.support ∨ v ∈ r.support ∨ v ∈ q.support := by
    simp only [q', Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse, Walk.support_cons, List.mem_cons] at h
    rcases h with (rfl | h) | h | rfl | h
    · exact Or.inr (Or.inr q.start_mem_support)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr q.end_mem_support)
    · exact Or.inr (Or.inl h)
  refine ⟨z', w', by linarith [T.dMax_pos], by linarith [T.dMax_pos], q', ?_, ?_⟩
  · intro v hv
    rcases cases' v hv with h | h | h
    · exact (hp v h).1
    · exact (hr v h).1
    · exact (disk_bounds ha (hq v h)).1
  · intro v hv hd
    rcases cases' v hv with h | h | h
    · exact (escape_out (Or.inl rfl) (Escape.suffix hz' hp h) hd).elim
    · exact (escape_out (Or.inr rfl) (Escape.suffix hw' hr h) hd).elim
    · exact h

/-- The two walks meet in the induced domain. In particular, either walk
may use any primal edge between two boundary sites. -/
theorem paths_meet (ha : T.dMax ≤ a) {x y z w : T.V}
    (hx : x ∈ side T a (west T a)) (hy : y ∈ side T a (east T a))
    (hz : z ∈ side T a (Escape T a (-1))) (hw : w ∈ side T a (Escape T a 1))
    (p : T.G.Walk x y) (q : T.G.Walk z w)
    (hp : ∀ v ∈ p.support, v ∈ disk T a) (hq : ∀ v ∈ q.support, v ∈ disk T a) :
    ∃ v ∈ p.support, v ∈ q.support := by
  obtain ⟨x', y', hx', hy', p', hp', h₁⟩ := extend_horiz ha hx hy p hp
  obtain ⟨z', w', hz', hw', q', hq', h₂⟩ := extend_vert ha hz hw q hq
  obtain ⟨v, hv, hv'⟩ := strip_walks_meet (T.dMax_pos.trans_le ha) (by linarith [T.dMax_pos])
    p' q' hx' hy' hz' hw' hp' hq'
  have h := h₁ v hv (hq' v hv')
  exact ⟨v, h, h₂ v hv' (hp v h)⟩

theorem exclude (ha : T.dMax ≤ a) :
    Disjoint (Cluster.crossing T.G (disk T a) (side T a (west T a)) (side T a (east T a)))
      (flipConfig ⁻¹' Cluster.crossing T.G (disk T a)
        (side T a (Escape T a (-1))) (side T a (Escape T a 1))) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨y, hy, x, hx, p, hp⟩ ⟨w, hw, z, hz, q, hq⟩
  obtain ⟨v, hv, hv'⟩ := paths_meet ha hx hy hz hw p.reverse q.reverse
    (fun u hu => (hp u (by simpa using hu)).1) (fun u hu => (hq u (by simpa using hu)).1)
  have hb := (hp v (by simpa using hv)).2
  have hw' := (hq v (by simpa using hv')).2
  simp [flipConfig, hb] at hw'

/-- The induced quadrilateral, with the half side length R/2. -/
def quad (T : PeriodicTriangulation) {R : ℝ} (hR : 2 * T.dMax ≤ R) : Quad T R where
  disk := disk T (R/2)
  left := side T (R/2) (west T (R/2))
  right := side T (R/2) (east T (R/2))
  bottom := side T (R/2) (Escape T (R/2) (-1))
  top := side T (R/2) (Escape T (R/2) 1)
  left_side := by
    intro v hv
    obtain ⟨_, u, hu, e⟩ := Finset.mem_filter.mp hv
    unfold west at hu
    linarith [edge_x (.inr e), T.dMax_pos]
  right_side := by
    intro v hv
    obtain ⟨_, u, hu, e⟩ := Finset.mem_filter.mp hv
    unfold east at hu
    linarith [edge_x (.inr e), T.dMax_pos]
  bottom_side := by
    intro v hv
    obtain ⟨_, u, hu, e⟩ := Finset.mem_filter.mp hv
    linarith [hu.start.2, edge_y (.inr e), T.dMax_pos]
  top_side := by
    intro v hv
    obtain ⟨_, u, hu, e⟩ := Finset.mem_filter.mp hv
    linarith [hu.start.2, edge_y (.inr e), T.dMax_pos]
  exclude := exclude (by linarith)

variable {R : ℝ}

theorem quad_complete (hR : 2 * T.dMax ≤ R) : (quad T hR).Complete := by
  intro ω h
  exact (covered (T := T) (a := R/2) (by linarith) ω).resolve_left h

/-- Exact complementarity for the two colors on this domain. -/
theorem quad_hex (hR : 2 * T.dMax ≤ R) :
    (quad T hR).Hᶜ = flipConfig ⁻¹' Cluster.crossing T.G
      (quad T hR).disk (quad T hR).bottom (quad T hR).top :=
  Set.Subset.antisymm (quad_complete hR)
    (fun _ hv hh => Set.disjoint_left.mp (quad T hR).exclude hh hv)

theorem quad_bounds (hR : 2 * T.dMax ≤ R) (hv : v ∈ (quad T hR).disk) :
    |(T.pos v).re| ≤ R / 2 ∧ |(T.pos v).im| ≤ R / 2 + T.dMax :=
  disk_bounds (by linarith) hv

theorem quad_contains (hR : 2 * T.dMax ≤ R) (v : T.V) (hn : ∃ w, T.G.Adj v w)
    (hx : |(T.pos v).re| ≤ R/2) (hy : |(T.pos v).im| ≤ R/2) :
    v ∈ (quad T hR).disk :=
  square_subset (by linarith) hn hx hy

theorem quad_central (hR : 2 * T.dMax ≤ R) (v : T.V) (hn : ∃ w, T.G.Adj v w)
    (hx : |(T.pos v).re| ≤ R/4) (hy : |(T.pos v).im| ≤ R/4) :
    v ∈ (quad T hR).disk :=
  quad_contains hR v hn (by linarith [T.dMax_pos]) (by linarith [T.dMax_pos])

/-- The same domain works simultaneously for all protected squares. -/
theorem quad_full (hR : 2 * T.dMax ≤ R) {r δ : ℝ}
    (hr : 0 < r) (hscale : 6 * r ≤ R) (hδ : 0 < δ) (j : Fin (size r R)) :
    (quad T hR).Full r δ j :=
  (quad T hR).full_of_central hr hscale hδ (quad_central hR) j

end

end PercolationRSW.Garban.Grid.QuadDisk

namespace PercolationRSW.Garban.Grid.Quad

/-- An actual finite induced domain satisfying both directions of Hex,
with the central inclusion needed in `full_of_central`. -/
theorem exists_complete (T : PeriodicTriangulation) {R : ℝ} (hR : 20 * T.dMax ≤ R) :
    ∃ Q : Quad T R, Q.Complete ∧ ∀ v, (∃ w, T.G.Adj v w) →
      |(T.pos v).re| ≤ R / 4 → |(T.pos v).im| ≤ R / 4 → v ∈ Q.disk := by
  have h : 2 * T.dMax ≤ R := by linarith [T.dMax_pos]
  exact ⟨QuadDisk.quad T h, QuadDisk.quad_complete h, QuadDisk.quad_central h⟩

end PercolationRSW.Garban.Grid.Quad
