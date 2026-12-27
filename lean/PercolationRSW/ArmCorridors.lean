-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PlanarGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Parallel corridors for the bounded-ratio case of Proposition 2.17

Use horizontal crossings of width R and height s, starting 2s to the right of x.
The centres are spaced 4s apart. After trimming, each arm stays within s of
its centre line. At the outer endpoints we compare the sines of the arguments,
allowing for the edge-length error in both radii.

Independence is applied to the trimmed arm events on disjoint finite sets of
vertices. No monotonicity in the colours or separation theorem is needed.
-/

namespace PercolationRSW

open MeasureTheory

variable {T : PeriodicTriangulation} {x : ℂ} {r R s : ℝ}
  {U : Set ℂ} {c : Bool} {ω : T.V → Bool} {l : List T.V}

private lemma radius_le_of_eq_or_adj {u v : T.V} (h : u = v ∨ T.G.Adj u v) (x : ℂ) :
    ‖T.pos u - x‖ ≤ ‖T.pos v - x‖ + T.dMax := by
  rcases h with rfl | h
  · exact le_add_of_nonneg_right T.dMax_nonneg
  · have ht := norm_add_le (T.pos u - T.pos v) (T.pos v - x)
    rw [sub_add_sub_cancel] at ht
    linarith [T.edge_dist_le_dMax h]

/-- Every arm vertex is incident to an edge and is at distance at most
`R + 2 * T.dMax`. For a two-vertex arm the penultimate vertex is the initial
vertex, which may itself be one edge away from the inner disk. -/
theorem IsArmIn.vertex_bound (h : IsArmIn T U c x r R ω l) (hrR : r ≤ R)
    {v : T.V} (hv : v ∈ l) :
    (∃ w, T.G.Adj v w) ∧ ‖T.pos v - x‖ ≤ R + 2 * T.dMax := by
  obtain ⟨hlen, _, hw, _, hint, ⟨u, hu, hu'⟩, _⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hd := T.dMax_nonneg
  have hfirst : ‖T.pos (l[0]'(by omega)) - x‖ ≤ R + T.dMax := by
    have hrev : l[0]'(by omega) = u ∨ T.G.Adj (l[0]'(by omega)) u :=
      hu.imp Eq.symm SimpleGraph.Adj.symm
    exact (radius_le_of_eq_or_adj hrev x).trans (by linarith)
  have hprev : ∀ j : ℕ, ∀ hj : j + 1 < l.length,
      ‖T.pos l[j] - x‖ ≤ R + T.dMax := by
    intro j hj
    by_cases h0 : j = 0
    · subst j
      exact hfirst
    · linarith [(hint j (by omega) hj).2]
  by_cases hnext : k + 1 < l.length
  · exact ⟨⟨_, hw k hnext⟩, by linarith [hprev k hnext]⟩
  · have hstep : k - 1 + 1 = k := by omega
    have hadj : T.G.Adj l[k] (l[k - 1]'(by omega)) := by
      simpa only [hstep] using (hw (k - 1) (by omega)).symm
    exact ⟨⟨_, hadj⟩, (radius_le_of_eq_or_adj (Or.inr hadj) x).trans
      (by linarith [hprev (k - 1) (by omega)])⟩

/-- The outer endpoint of any arm is between these two radii, including when
there is no internal vertex in the annulus. -/
theorem IsArmIn.outer_bounds (h : IsArmIn T U c x r R ω l) (hrR : r ≤ R)
    {v : T.V} (hv : v ∈ l.getLast?) :
    T.pos v ∈ U ∧ R - T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ R + 2 * T.dMax := by
  obtain ⟨hne, rfl⟩ := List.mem_getLast?_eq_getLast hv
  have hmem := List.getLast_mem hne
  have hub := (h.vertex_bound hrR hmem).2
  obtain ⟨hlen, _, _, hcol, _, _, w, hw, hR⟩ := h
  refine ⟨(hcol _ hmem).2, ?_, hub⟩
  rw [List.getLast_eq_getElem]
  linarith [radius_le_of_eq_or_adj hw x]

namespace ArmCorridors

/-- Height of the centre line above the horizontal through the centre x. -/
noncomputable def level (s : ℝ) (i : ℕ) : ℝ := (4 * (i : ℝ) + 2) * s

/-- The strip includes room for the two endpoint edges of a crossing. -/
def strip (x : ℂ) (s : ℝ) (i : ℕ) : Set ℂ :=
  {z | 0 < (z - x).re ∧ |(z - x).im - level s i| ≤ s}

/-- An arm confined to a single strip. -/
def stripArm (T : PeriodicTriangulation) (x : ℂ) (s r R : ℝ) (i : ℕ) (c : Bool) :
    Set (T.V → Bool) :=
  {ω | ∃ l, IsArmIn T (strip x s i) c x r R ω l}

private lemma level_lower (hs : 0 < s) (i : ℕ) : 2 * s ≤ level s i := by
  unfold level
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i]) hs.le

private lemma im_gap {i j : ℕ} (hs : 0 < s) (hij : i < j) {z w : ℂ}
    (hz : z ∈ strip x s i) (hw : w ∈ strip x s j) :
    (z - x).im + 2 * s ≤ (w - x).im := by
  have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hsep : level s i + 4 * s ≤ level s j := by
    unfold level
    nlinarith [mul_le_mul_of_nonneg_right hcast hs.le]
  linarith [(abs_le.mp hz.2).2, (abs_le.mp hw.2).1]

theorem strip_disjoint (x : ℂ) (hs : 0 < s) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (strip x s i) (strip x s j) := by
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [im_gap hs h hi hj]
  · linarith [im_gap hs h hj hi]

/-- For points in the first quadrant a vertical gap of 2s controls the angle
even with radial errors of s, provided the lower point is below height R - s. -/
private lemma angle_lt {z w : ℂ} (hs : 0 < s)
    (hz : 0 < z.re) (hw : 0 < w.re) (hy : 0 < z.im)
    (hgap : z.im + 2 * s ≤ w.im) (hfit : z.im < R - s)
    (hlo : R - s ≤ ‖z‖) (hhi : ‖w‖ ≤ R + s) :
    posAngle z < posAngle w := by
  have hzarg := Complex.arg_nonneg_iff.mpr hy.le
  have hwarg := Complex.arg_nonneg_iff.mpr (show 0 ≤ w.im by linarith)
  simp only [posAngle, hzarg, hwarg, ↓reduceIte]
  have hsin : Real.sin z.arg < Real.sin w.arg := by
    rw [Complex.sin_arg, Complex.sin_arg,
      div_lt_div_iff₀ (lt_of_lt_of_le hz (Complex.re_le_norm z))
        (lt_of_lt_of_le hw (Complex.re_le_norm w))]
    calc
      z.im * ‖w‖ ≤ z.im * (R + s) := mul_le_mul_of_nonneg_left hhi hy.le
      _ < (z.im + 2 * s) * (R - s) := by
        nlinarith [mul_lt_mul_of_pos_right hfit hs]
      _ ≤ w.im * ‖z‖ := mul_le_mul hgap hlo (by linarith) (by linarith)
  exact Real.strictMonoOn_sin.lt_iff_lt
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz.le))
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hw.le)) |>.mp hsin

/-- Combining the arms in increasing height order gives exactly the required
colour order, with shift zero. -/
theorem iInter_stripArm_subset {n : ℕ} [NeZero n] (word : Fin n → Bool)
    (hd : 2 * T.dMax ≤ s) (hrR : r ≤ R)
    (hfit : ∀ i : Fin n, level s i.val + 4 * s ≤ r) :
    (⋂ i : Fin n, stripArm T x s r R i.val (word i)) ⊆ armEvent T word x r R := by
  intro ω hω
  have hs : 0 < s := by linarith [T.dMax_pos]
  have hex : ∀ i : Fin n, ∃ l, IsArmIn T (strip x s i.val) (word i) x r R ω l :=
    Set.mem_iInter.mp hω
  choose arms harms using hex
  refine ⟨arms, 0, ?_, ?_, ?_⟩
  · intro i
    rw [add_zero]
    obtain ⟨hl, hn, hw, hc, hi, ha, hb⟩ := harms i
    exact ⟨hl, hn, hw, fun v hv => ⟨(hc v hv).1, Set.mem_univ _⟩, hi, ha, hb⟩
  · intro i j hij v hv hv'
    have hdisj := strip_disjoint x hs (show i.val ≠ j.val from fun h => hij (Fin.ext h))
    obtain ⟨_, _, _, hi, _⟩ := harms i
    obtain ⟨_, _, _, hj, _⟩ := harms j
    exact Set.disjoint_left.mp hdisj (hi v hv).2 (hj v hv').2
  · intro i j hij v hv w hw
    obtain ⟨hvi, hvlo, _⟩ := (harms i).outer_bounds hrR hv
    obtain ⟨hwj, _, hwhi⟩ := (harms j).outer_bounds hrR hw
    refine angle_lt (R := R) hs hvi.1 hwj.1 ?_ (im_gap hs hij hvi hwj) ?_ ?_ ?_
    · linarith [(abs_le.mp hvi.2).1, level_lower hs i.val]
    · linarith [(abs_le.mp hvi.2).2, hfit i]
    · linarith
    · linarith

/-- Each strip event only needs colours in the intersection of the strip
with the finite ball supporting all arms. -/
noncomputable def sites (T : PeriodicTriangulation) (x : ℂ) (s R : ℝ) (i : ℕ) :
    Finset T.V := by
  classical
  exact (T.ballVertsFinset x (R + 2 * T.dMax)).filter (fun v => T.pos v ∈ strip x s i)

theorem dependsOnFinset_stripArm (T : PeriodicTriangulation) (x : ℂ) (s : ℝ)
    (hrR : r ≤ R) (i : ℕ) (c : Bool) :
    DependsOnFinset (stripArm T x s r R i c) (sites T x s R i) := by
  classical
  have transfer : ∀ (ω ω' : T.V → Bool), (∀ v ∈ sites T x s R i, ω v = ω' v) →
      ω ∈ stripArm T x s r R i c → ω' ∈ stripArm T x s r R i c := by
    rintro ω ω' heq ⟨l, hl⟩
    have hbounds := fun {v} (hv : v ∈ l) => hl.vertex_bound hrR hv
    obtain ⟨hlen, hn, hw, hc, hi, ha, hb⟩ := hl
    refine ⟨l, hlen, hn, hw, ?_, hi, ha, hb⟩
    intro v hv
    obtain ⟨⟨w, hadj⟩, hdist⟩ := hbounds hv
    have hmem : v ∈ sites T x s R i := Finset.mem_filter.mpr
      ⟨T.mem_ballVertsFinset_of_adj x _ hadj hdist, (hc v hv).2⟩
    rw [← heq v hmem]
    exact hc v hv
  intro ω ω' heq
  exact ⟨transfer ω ω' heq, transfer ω' ω (fun v hv => (heq v hv).symm)⟩

theorem sites_disjoint (T : PeriodicTriangulation) (x : ℂ) (hs : 0 < s) (R : ℝ)
    {i j : ℕ} (hne : i ≠ j) : Disjoint (sites T x s R i) (sites T x s R j) := by
  classical
  refine Finset.disjoint_left.mpr fun v hi hj => ?_
  exact Set.disjoint_left.mp (strip_disjoint x hs hne)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- The vertical sides have horizontal offsets 2s and R + 2s from x. -/
noncomputable def center (x : ℂ) (s R : ℝ) (i : ℕ) : ℂ :=
  x + ⟨R / 2 + 2 * s, level s i⟩

/-- Horizontal crossing of a single rectangle in its prescribed colour. -/
noncomputable def crossing (T : PeriodicTriangulation) (x : ℂ) (s R : ℝ) (i : ℕ)
    (c : Bool) : Set (T.V → Bool) :=
  let y := center x s R i
  {ω | HasColorCrossing T c (rotatedRect 0 y R s)
    (rectLeftSide 0 y R s) (rectRightSide 0 y R s) ω}

private lemma seg_dist {u v : T.V} {z : ℂ} (hadj : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    ‖T.pos u - z‖ ≤ T.dMax ∧ ‖T.pos v - z‖ ≤ T.dMax := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hz
  have hed := T.edge_dist_le_dMax hadj
  constructor
  · have heq : T.pos u - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        (t : ℂ) * (T.pos u - T.pos v) := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hed
  · have heq : T.pos v - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        ((1 - t : ℝ) : ℂ) * (T.pos v - T.pos u) := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
      norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hed

private lemma in_strip_of_near_rect {z p : ℂ} {i : ℕ} (hs : 0 < s)
    (hd : ‖p - z‖ ≤ s / 2) (hre : -(R / 2) ≤ (z - center x s R i).re)
    (him : |(z - center x s R i).im| ≤ s / 2) :
    p ∈ strip x s i ∧
    |(p - x).re - ((z - center x s R i).re + (R / 2 + 2 * s))| ≤ s / 2 := by
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  have hz := abs_le.mp him
  simp only [center, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    at hx hy hz hre
  refine ⟨⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [center, Complex.sub_re, Complex.sub_im, Complex.add_re] <;>
    linarith

/-- A genuine crossing produces a simple arm in its strip. The first and
last vertices may be outside the rectangle, so we use both endpoint edges. -/
theorem crossing_subset_stripArm {i : ℕ} (hd : 2 * T.dMax ≤ s) (hrR : r < R)
    (hfit : level s i + 4 * s ≤ r) :
    crossing T x s R i c ⊆ stripArm T x s r R i c := by
  rintro ω ⟨l, hlen, hw, hc, hi, ⟨z, hz, hzL⟩, ⟨p, hp, hpR⟩⟩
  have hs : 0 < s := by linarith [T.dMax_pos]
  have hR : 0 < R := by linarith [level_lower hs i]
  have hdz : ‖T.pos (l[0]'(by omega)) - z‖ ≤ s / 2 :=
    (seg_dist (hw 0 (by omega)) hz).1.trans (by linarith)
  have hlast : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
    have heq : l.length - 2 + 1 = l.length - 1 := by omega
    simpa only [heq] using hw (l.length - 2) (by omega)
  have hdp : ‖T.pos (l[l.length - 1]'(by omega)) - p‖ ≤ s / 2 :=
    (seg_dist hlast hp).2.trans (by linarith)
  have hz' : (z - center x s R i).re = -(R / 2) ∧
      |(z - center x s R i).im| ≤ s / 2 := by simpa [rectLeftSide] using hzL
  have hp' : (p - center x s R i).re = R / 2 ∧
      |(p - center x s R i).im| ≤ s / 2 := by simpa [rectRightSide] using hpR
  obtain ⟨hzs, hzx⟩ := in_strip_of_near_rect hs hdz hz'.1.ge hz'.2
  obtain ⟨hps, hpx⟩ := in_strip_of_near_rect hs hdp
    (show -(R / 2) ≤ (p - center x s R i).re by linarith [hp'.1]) hp'.2
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, hsup⟩ := walk_of_isVertexWalk l hne hw
  apply exists_arm_of_monochromatic_walk T (strip x s i) c x hrR ω w
  · rw [hsup]
    intro v hv
    refine ⟨hc v hv, ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    by_cases h0 : k = 0
    · subst k
      exact hzs
    by_cases hk' : k + 1 < l.length
    · have hmid : |(T.pos l[k] - center x s R i).re| ≤ R / 2 ∧
          |(T.pos l[k] - center x s R i).im| ≤ s / 2 := by
        simpa [rotatedRect] using hi k (by omega) hk'
      exact (in_strip_of_near_rect hs (p := T.pos l[k]) (by rw [sub_self, norm_zero]; linarith)
        (abs_le.mp hmid.1).1 hmid.2).1
    · have heq : k = l.length - 1 := by omega
      subst k
      exact hps
  · rw [List.head_eq_getElem]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    have hy := abs_le.mp hzs.2
    have hy0 : (0 : ℝ) ≤ (T.pos (l[0]'(by omega)) - x).im := by
      linarith only [hy.1, level_lower hs i, hs]
    rw [abs_of_pos hzs.1, abs_of_nonneg hy0]
    linarith [(abs_le.mp hzx).2, hz'.1]
  · rw [List.getLast_eq_getElem]
    apply le_trans _ (Complex.re_le_norm _)
    linarith [(abs_le.mp hpx).1, hp'.1]

/-- Deterministic inclusion of the entire crossing configuration in the
ordered arm event. It applies even when a single edge spans the annulus. -/
theorem iInter_crossing_subset {n : ℕ} [NeZero n] (word : Fin n → Bool)
    (hd : 2 * T.dMax ≤ s) (hrR : r < R)
    (hfit : ∀ i : Fin n, level s i.val + 4 * s ≤ r) :
    (⋂ i : Fin n, crossing T x s R i.val (word i)) ⊆ armEvent T word x r R := by
  refine Set.Subset.trans ?_ (iInter_stripArm_subset word hd hrR.le hfit)
  intro ω hω
  exact Set.mem_iInter.mpr fun i =>
    crossing_subset_stripArm hd hrR (hfit i) (Set.mem_iInter.mp hω i)

private theorem prob_iInter_eq_prod {ι : Type*} (T : PeriodicTriangulation) (p : unitInterval)
    (E : ι → Set (T.V → Bool)) (S : ι → Finset T.V)
    (hd : ∀ i, DependsOnFinset (E i) (S i)) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (I : Finset ι) :
    (T.percMeasure p).real (⋂ i ∈ I, E i) = ∏ i ∈ I, (T.percMeasure p).real (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have : IsProbabilityMeasure (T.percMeasure p) := by
      unfold PeriodicTriangulation.percMeasure
      infer_instance
    simp [Measure.real]
  | @insert a I ha ih =>
    have hi : (⋂ i ∈ insert a I, E i) = E a ∩ (⋂ i ∈ I, E i) := by ext ω; simp
    have dis : Disjoint (S a) (I.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro i h
      exact hdis (fun e => ha (e ▸ h))
    have dep : DependsOnFinset (⋂ i ∈ I, E i) (I.biUnion S) := by
      intro ω ω' he
      simp only [Set.mem_iInter]
      exact forall₂_congr fun i h => hd i ω ω' fun v hv =>
        he v (Finset.mem_biUnion.mpr ⟨i, h, hv⟩)
    rw [hi, Finset.prod_insert ha, percMeasure_inter_eq_mul_of_disjoint T p dis (hd a) dep, ih]

/-- Lower bound at an arbitrary centre and parameter. Only the individual
rectangle probabilities are needed. The larger strip events are independent. -/
theorem armEvent_lower {n : ℕ} [NeZero n] (p : unitInterval) (word : Fin n → Bool)
    (hd : 2 * T.dMax ≤ s) (hrR : r < R)
    (hfit : ∀ i : Fin n, level s i.val + 4 * s ≤ r)
    {b : ℝ} (hb : 0 ≤ b)
    (hprob : ∀ i : Fin n, b ≤ (T.percMeasure p).real (crossing T x s R i.val (word i))) :
    b ^ n ≤ (T.percMeasure p).real (armEvent T word x r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  have hs : 0 < s := by linarith [T.dMax_pos]
  let E := fun i : Fin n => stripArm T x s r R i.val (word i)
  let S := fun i : Fin n => sites T x s R i.val
  have dep : ∀ i, DependsOnFinset (E i) (S i) :=
    fun i => dependsOnFinset_stripArm T x s hrR.le i.val (word i)
  have dis : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ h => sites_disjoint T x hs R (fun e => h (Fin.ext e))
  have he : ∀ i : Fin n, b ≤ (T.percMeasure p).real (E i) := fun i =>
    (hprob i).trans (measureReal_mono (crossing_subset_stripArm hd hrR (hfit i)))
  calc
    b ^ n = ∏ _i : Fin n, b := by simp
    _ ≤ ∏ i : Fin n, (T.percMeasure p).real (E i) :=
      Finset.prod_le_prod₀ (fun _ _ => hb) (fun i _ => he i)
    _ = (T.percMeasure p).real (⋂ i : Fin n, E i) := by
      simpa using (prob_iInter_eq_prod T p E S dep dis Finset.univ).symm
    _ ≤ _ := measureReal_mono (iInter_stripArm_subset word hd hrR.le hfit)

end ArmCorridors

/-- Five crossings give a uniform lower bound at *every* centre. At aspect
ratio 960, the fifth corridor still starts strictly inside the inner disk
even in the extreme case R = 40r. -/
theorem five_arm_event_lower_of_crossings (T : PeriodicTriangulation) (p : unitInterval)
    {b : ℝ} (hb : 0 ≤ b) (hd : 1920 * T.dMax ≤ R) (hrR : r < R) (hR : R ≤ 40 * r)
    (hcross : ∀ y : ℂ,
      b ≤ (T.percMeasure p).real (horizBlackCross T 0 y R (R / 960)) ∧
      b ≤ (T.percMeasure p).real (horizWhiteCross T 0 y R (R / 960)))
    (word : Fin 5 → Bool) (x : ℂ) :
    b ^ 5 ≤ (T.percMeasure p).real (armEvent T word x r R) := by
  have hs : 0 < R / 960 := by linarith [T.dMax_pos]
  have fit : ∀ i : Fin 5, ArmCorridors.level (R / 960) i.val + 4 * (R / 960) ≤ r := by
    intro i
    have hi : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
    unfold ArmCorridors.level
    linarith [mul_le_mul_of_nonneg_right hi hs.le]
  refine ArmCorridors.armEvent_lower p word (by linarith) hrR fit hb ?_
  intro i
  have h := hcross (ArmCorridors.center x (R / 960) R i.val)
  cases word i with
  | false => exact h.2
  | true => exact h.1

/-- A single aspect ratio suffices for the bulk lower bound at comparable
scales, for arbitrary colours. At equality we use the convention in `alphaArm`. -/
theorem five_arm_lower_of_crossings (T : PeriodicTriangulation) (p : unitInterval)
    {b : ℝ} (hb : 0 ≤ b) (hd : 1920 * T.dMax ≤ R) (hrR : r ≤ R) (hR : R ≤ 40 * r)
    (hcross : ∀ y : ℂ,
      b ≤ (T.percMeasure p).real (horizBlackCross T 0 y R (R / 960)) ∧
      b ≤ (T.percMeasure p).real (horizWhiteCross T 0 y R (R / 960)))
    (word : Fin 5 → Bool) :
    b ^ 5 * (r / R) ^ 2 ≤ alphaArm T p word r R := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  have hRp : 0 < R := by linarith [T.dMax_pos]
  have hr : 0 < r := by linarith
  have hsub : (r / R) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg hr.le hRp.le) ((div_le_one hRp).mpr hrR)
  refine (mul_le_of_le_one_right (pow_nonneg hb 5) hsub).trans ?_
  unfold alphaArm
  split
  · have h1 : b ≤ 1 :=
      (hcross 0).1.trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    exact pow_le_one₀ hb h1
  · rename_i hne
    have hbound : BddAbove (Set.range fun x : ℂ => (T.percMeasure p).real
        (armEvent T word x r R)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact (five_arm_event_lower_of_crossings T p hb hd (lt_of_not_ge hne) hR
      hcross word 0).trans (le_ciSup hbound 0)

/-- Finite-scale version of the corridor bound. The constant depends only on
the RSW function. Both side lengths are at most `L₀`. -/
theorem five_arm_lower_comparable_of_uniform_rsw (T : PeriodicTriangulation)
    (p : unitInterval) {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}
    (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hr : 960 * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 40 * r) (hL : R ≤ L₀)
    (word : Fin 5 → Bool) :
    cRSW 960 ^ 5 * (r / R) ^ 2 ≤ alphaArm T p word r R := by
  obtain ⟨hstar, hc, hrect⟩ := hRSW
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hd : 1920 * T.dMax ≤ R := by linarith [T.dMax_pos]
  have hs : rStar ≤ R / 960 := by linarith
  have hRpos : 0 < R := by linarith [T.dMax_pos]
  have heq : 960 * (R / 960) = R := by ring
  refine five_arm_lower_of_crossings T p (hc 960 (by norm_num)).1.le hd hrR hR ?_ word
  intro y
  have h := hrect 960 (R / 960) 0 y (by norm_num) hs (by linarith)
    (by linarith) (by linarith)
  rw [heq] at h
  exact ⟨h.1, h.2.2.1⟩

/-- At criticality the black horizontal crossing bound at aspect ratio 960
alone gives the same lower estimate for every five-letter colour word. -/
theorem critical_five_arm_lower_of_black_crossings (T : PeriodicTriangulation)
    {b r₀ : ℝ} (hb : 0 ≤ b) (hd : 2 * T.dMax ≤ r₀)
    (hblack : ∀ (s : ℝ) (y : ℂ), r₀ ≤ s →
      b ≤ T.critMeasure.real (horizBlackCross T 0 y (960 * s) s))
    (hr : 960 * r₀ ≤ r) (hrR : r ≤ R) (hR : R ≤ 40 * r) (word : Fin 5 → Bool) :
    b ^ 5 * (r / R) ^ 2 ≤ alphaArm T PeriodicTriangulation.halfParam word r R := by
  refine five_arm_lower_of_crossings T _ hb (by linarith) hrR hR ?_ word
  intro y
  have h := hblack (R / 960) y (by linarith)
  rw [show 960 * (R / 960) = R by ring] at h
  refine ⟨h, ?_⟩
  change b ≤ T.critMeasure.real (horizWhiteCross T 0 y R (R / 960))
  rw [critMeasure_horizWhite_eq_horizBlack]
  exact h

private lemma arm_sup_le_one {ι : Type*} [Nonempty ι] (T : PeriodicTriangulation)
    (p : unitInterval) (E : ι → Set (T.V → Bool)) :
    (⨆ i, (T.percMeasure p).real (E i)) ≤ 1 := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  exact ciSup_le fun i => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma comparable_ratio (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 40 * r) :
    1 ≤ 1600 * (r / R) ^ 2 ∧ 1 ≤ 1600 * (r / R) := by
  have h : (1 : ℝ) / 40 ≤ r / R := by
    rw [div_le_div_iff₀ (by norm_num) (hr.trans_le hrR)]
    linarith
  exact ⟨by linarith [pow_le_pow_left₀ (by norm_num) h 2], by linarith⟩

/-- The elementary upper estimate for any bulk arm word in the same range. -/
theorem ArmCorridors.bulk_upper (T : PeriodicTriangulation) (p : unitInterval)
    (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 40 * r) {n : ℕ} (word : Fin n → Bool) :
    alphaArm T p word r R ≤ 1600 * (r / R) ^ 2 := by
  refine le_trans ?_ (comparable_ratio hr hrR hR).1
  unfold alphaArm
  split
  · exact le_rfl
  · exact arm_sup_le_one T p (fun x => armEvent T word x r R)

/-- The corresponding upper estimates hold uniformly over all half-planes. -/
theorem ArmCorridors.halfPlane_upper (T : PeriodicTriangulation) (p : unitInterval)
    (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 40 * r) (φ : ℝ) {n : ℕ} (word : Fin n → Bool) :
    alphaHalfPlane T p φ word r R ≤ 1600 * (r / R) ^ 2 ∧
    alphaHalfPlane T p φ word r R ≤ 1600 * (r / R) := by
  have h : alphaHalfPlane T p φ word r R ≤ 1 := by
    unfold alphaHalfPlane
    split
    · exact le_rfl
    · exact arm_sup_le_one T p (fun t : ℝ =>
        halfPlaneArmEvent T φ word (Complex.exp (φ * Complex.I) * (t : ℂ)) r R)
  exact (comparable_ratio hr hrR hR).imp h.trans h.trans

/-- Proposition 2.17 at criticality for r ≤ R ≤ 40r, with the same hypothesis
as `AllScalesRSWStatement T` written out to avoid importing MainStatements.
The lower constant is the fifth power of the RSW bound at aspect ratio 960.
All upper bounds in this range follow from the probability bound by one. -/
theorem critical_five_arm_comparable_of_rsw (T : PeriodicTriangulation)
    (hRSW :
      ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
        (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
        (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
        (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
          cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
          (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
          cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
          (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
          cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
          (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
          cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
          (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
        0 < c_circ ∧ c_circ < 1 ∧
        ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
          c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r))) :
    ∃ c₅ C₅ r₅ : ℝ, 0 < c₅ ∧ c₅ ≤ C₅ ∧ 1 ≤ r₅ ∧
      ∀ {r R : ℝ}, r₅ ≤ r → r ≤ R → R ≤ 40 * r →
        c₅ * (r / R) ^ 2 ≤ alphaArm T PeriodicTriangulation.halfParam word5Poly r R ∧
        alphaArm T PeriodicTriangulation.halfParam word5Poly r R ≤ C₅ * (r / R) ^ 2 ∧
        c₅ * (r / R) ^ 2 ≤ alphaArm T PeriodicTriangulation.halfParam word5PolyDual r R ∧
        alphaArm T PeriodicTriangulation.halfParam word5PolyDual r R ≤ C₅ * (r / R) ^ 2 ∧
        ∀ φ : ℝ,
          alphaHalfPlane T PeriodicTriangulation.halfParam φ word2BW r R ≤ C₅ * (r / R) ∧
          alphaHalfPlane T PeriodicTriangulation.halfParam φ word2WB r R ≤ C₅ * (r / R) ∧
          alphaHalfPlane T PeriodicTriangulation.halfParam φ word3BWB r R ≤ C₅ * (r / R) ^ 2 ∧
          alphaHalfPlane T PeriodicTriangulation.halfParam φ word3WBW r R ≤ C₅ * (r / R) ^ 2 := by
  obtain ⟨cRSW, r₀, _, hc, hs, hrect, _⟩ := hRSW
  obtain ⟨hb, hb'⟩ := hc 960 (by norm_num)
  have hd : 2 * T.dMax ≤ r₀ 960 := by
    have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
    linarith [hs 960 (by norm_num), T.dMax_pos]
  have hblack : ∀ (s : ℝ) (y : ℂ), r₀ 960 ≤ s →
      cRSW 960 ≤ T.critMeasure.real (horizBlackCross T 0 y (960 * s) s) :=
    fun s y hs' => (hrect 960 0 s y (by norm_num) hs').1
  refine ⟨cRSW 960 ^ 5, 1600, max 1 (960 * r₀ 960), pow_pos hb 5,
    ?_, le_max_left _ _, ?_⟩
  · exact (pow_le_one₀ hb.le (by linarith) (n := 5)).trans (by norm_num)
  intro r R hr hrR hR
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)
  have lower := critical_five_arm_lower_of_black_crossings T hb.le hd hblack
    (le_trans (le_max_right _ _) hr) hrR hR
  have bulk := ArmCorridors.bulk_upper T PeriodicTriangulation.halfParam hr' hrR hR (n := 5)
  refine ⟨lower word5Poly, bulk word5Poly, lower word5PolyDual, bulk word5PolyDual, ?_⟩
  intro φ
  have half := fun {n : ℕ} (w : Fin n → Bool) =>
    ArmCorridors.halfPlane_upper T PeriodicTriangulation.halfParam hr' hrR hR φ w
  exact ⟨(half word2BW).2, (half word2WB).2, (half word3BWB).1, (half word3WBW).1⟩

end PercolationRSW
