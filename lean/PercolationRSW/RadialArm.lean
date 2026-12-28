-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PlanarGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Radial crossings with both ends in one prescribed angular window

We keep the actual first vertex inside the inner disk and the actual last
vertex outside the outer disk. The angular restriction holds along the entire
arm. One horizontal crossing in the frame of the midpoint of the arc suffices.
The rectangle has length R, so a finite RSW cutoff at R suffices as well.
-/

namespace PercolationRSW.RadialArm

open MeasureTheory

variable {T : PeriodicTriangulation} {U : Set ℂ} {x : ℂ} {c : Bool}
  {r R η φ : ℝ} {I : AngleArc} {ω σ : T.V → Bool}

/-- A simple arm in U with the endpoint inequalities witnessed by the endpoints
themselves. Both options are populated because `IsArmIn` requires length ≥ 2. -/
def event (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool) (x : ℂ) (r R : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ l : List T.V, IsArmIn T U c x r R ω l ∧
    (∀ v ∈ l.head?, ‖T.pos v - x‖ < r) ∧
    (∀ v ∈ l.getLast?, R ≤ ‖T.pos v - x‖)}

/-- Open angular window relative to x, in the same branch as the bulk landing arcs. -/
def sector (x : ℂ) (I : AngleArc) : Set ℂ :=
  {z | I.lo < posAngle (z - x) ∧ posAngle (z - x) < I.hi}

/-- The half-plane uses absolute positions for membership and displacements
from x for angular order. -/
noncomputable def halfSector (φ : ℝ) (x : ℂ) (I : AngleArc) : Set ℂ :=
  rotHalfPlane φ ∩ {z | I.lo < posAngle (Complex.exp (-(φ * Complex.I)) * (z - x)) ∧
    posAngle (Complex.exp (-(φ * Complex.I)) * (z - x)) < I.hi}

/-- Trim a walk, retaining the exact endpoint inequalities and all vertex
restrictions. This strengthens the conclusion of `exists_arm_of_monochromatic_walk`. -/
theorem of_walk {u v : T.V} (w : T.G.Walk u v) (hrR : r ≤ R)
    (hcol : ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ U)
    (hu : ‖T.pos u - x‖ < r) (hv : R ≤ ‖T.pos v - x‖) :
    ω ∈ event T U c x r R := by
  classical
  let b := w.bypass.support
  have hn : b.Nodup := w.bypass_isPath.support_nodup
  have hw : IsVertexWalk T.G b := isVertexWalk_of_walk w.bypass
  have hb : 0 < b.length := List.length_pos_of_ne_nil w.bypass.support_ne_nil
  have hf : b[0] = u := by simp [b]
  have hl : b[b.length - 1] = v := by
    have h := w.bypass.getLast_support
    rw [List.getLast_eq_getElem] at h
    exact h
  let d (i : Fin b.length) := ‖T.pos b[i.val] - x‖
  let A := Finset.univ.filter fun i => d i < r
  have hA : A.Nonempty := by
    refine ⟨⟨0, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [d, hf] using hu
  let a := A.max' hA
  have ha : d a < r := (Finset.mem_filter.mp (A.max'_mem hA)).2
  let B := Finset.univ.filter fun i => a < i ∧ R ≤ d i
  have hB : B.Nonempty := by
    let e : Fin b.length := ⟨b.length - 1, by omega⟩
    have he : R ≤ d e := by simpa [d, e, hl] using hv
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, he⟩⟩
    have hne : a ≠ e := by rintro h; rw [h] at ha; linarith
    exact lt_of_le_of_ne (show a.val ≤ e.val by simp only [e]; omega) hne
  let f := B.min' hB
  obtain ⟨haf, hR⟩ : a < f ∧ R ≤ d f := (Finset.mem_filter.mp (B.min'_mem hB)).2
  have haf' : a.val < f.val := haf
  let l := (b.drop a.val).take (f.val - a.val + 1)
  have hlen : l.length = f.val - a.val + 1 := by
    simp only [l, List.length_take, List.length_drop]
    omega
  have get (k : ℕ) (hk : k < l.length) : l[k] = b[a.val + k]'(by omega) := by
    simp only [l, List.getElem_take, List.getElem_drop]
  have hfirst : ‖T.pos (l[0]'(by omega)) - x‖ < r := by
    rw [get 0 (by omega)]
    exact ha
  have hlast : R ≤ ‖T.pos (l[l.length - 1]'(by omega)) - x‖ := by
    rw [get _ (by omega)]
    simpa only [show a.val + (l.length - 1) = f.val by omega] using
      (show R ≤ ‖T.pos b[f.val] - x‖ from hR)
  refine ⟨l, ⟨by omega, hn.drop.take, ?_, ?_, ?_, ⟨_, Or.inl rfl, hfirst⟩,
    ⟨_, Or.inl rfl, hlast⟩⟩, ?_, ?_⟩
  · intro k hk
    rw [get k (by omega), get (k + 1) hk]
    simpa only [Nat.add_assoc] using hw (a.val + k) (by omega)
  · intro z hz
    exact hcol z (w.support_bypass_subset_support
      (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
  · intro k hk0 hk
    rw [get k (by omega)]
    let j : Fin b.length := ⟨a.val + k, by omega⟩
    have haj : a < j := show a.val < a.val + k by omega
    have hjf : j < f := show a.val + k < f.val by omega
    change r ≤ d j ∧ d j < R
    exact ⟨le_of_not_gt fun h => haj.not_ge
      (Finset.le_max' A j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
      lt_of_not_ge fun h => hjf.not_ge
      (Finset.min'_le B j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, h⟩))⟩
  · intro z hz
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_eq_some_head hne] at hz
    obtain rfl : l.head hne = z := Option.some.inj hz
    rw [List.head_eq_getElem]
    exact hfirst
  · intro z hz
    obtain ⟨hne, rfl⟩ := List.mem_getLast?_eq_getLast hz
    rw [List.getLast_eq_getElem]
    exact hlast

/-- Extract a witness with indexed endpoints, useful when splicing at a circuit. -/
theorem witness (h : ω ∈ event T U c x r R) :
    ∃ (l : List T.V) (hlen : 2 ≤ l.length), IsArmIn T U c x r R ω l ∧
      ‖T.pos (l[0]'(by omega)) - x‖ < r ∧
      R ≤ ‖T.pos (l[l.length - 1]'(by omega)) - x‖ := by
  obtain ⟨l, hl, h₀, h₁⟩ := h
  have hlen : 2 ≤ l.length := hl.choose
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨l, hlen, hl, ?_, ?_⟩
  · simpa only [List.head_eq_getElem] using h₀ _ (List.head?_eq_some_head hne)
  · simpa only [List.getLast_eq_getElem] using h₁ _ (List.getLast?_eq_some_getLast hne)

/-- A wider radial crossing restricts to each intermediate annulus, with
the actual endpoint inequalities still in force. -/
theorem restrict {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    event T U c x r R ⊆ event T U c x a b := by
  intro ω h
  obtain ⟨l, hlen, ⟨_, _, hw, hc, _⟩, h₀, h₁⟩ := witness h
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, he⟩ := walk_of_isVertexWalk l hne hw
  apply of_walk w hab
  · rwa [he]
  · rw [List.head_eq_getElem]
    exact h₀.trans_le ha
  · rw [List.getLast_eq_getElem]
    exact hb.trans h₁

/-- Enlarging the domain preserves the same witness. -/
theorem mono_domain {V : Set ℂ} (hU : U ⊆ V) :
    event T U c x r R ⊆ event T V c x r R := by
  rintro ω ⟨l, ⟨n, hn, hw, hc, hi, hs, he⟩, h₀, h₁⟩
  exact ⟨l, ⟨n, hn, hw, fun v hv => ⟨(hc v hv).1, hU (hc v hv).2⟩,
    hi, hs, he⟩, h₀, h₁⟩

/-- The event is preserved under any change retaining all sites of its colour. -/
theorem preserves (he : ∀ v, ω v = c → σ v = c) (h : ω ∈ event T U c x r R) :
    σ ∈ event T U c x r R := by
  obtain ⟨l, ⟨n, hn, hw, hc, hi, hs, hend⟩, h₀, h₁⟩ := h
  exact ⟨l, ⟨n, hn, hw, fun v hv => ⟨he v (hc v hv).1, (hc v hv).2⟩,
    hi, hs, hend⟩, h₀, h₁⟩

theorem upper : IsUpperSet (event T U true x r R) := by
  intro ω σ h
  exact preserves fun v hv => Bool.eq_true_of_true_le (hv ▸ h v : true ≤ σ v)

theorem lower : IsLowerSet (event T U false x r R) := by
  intro ω σ h
  exact preserves fun v hv => Bool.eq_false_of_le_false (hv ▸ h v : σ v ≤ false)

/-- Only the part of the padded annulus in U is needed. -/
noncomputable def sites (T : PeriodicTriangulation) (U : Set ℂ) (x : ℂ) (r R : ℝ) :
    Finset T.V := by
  classical
  exact (T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)).filter fun v => T.pos v ∈ U

private lemma step {a b : T.V} (h : T.G.Adj a b) (x : ℂ) :
    ‖T.pos a - x‖ ≤ ‖T.pos b - x‖ + T.dMax := by
  have ht := norm_add_le (T.pos a - T.pos b) (T.pos b - x)
  rw [sub_add_sub_cancel] at ht
  linarith [T.edge_dist_le_dMax h]

/-- No width lower bound is needed, even when a single edge spans both circles. -/
theorem depends (hrR : r ≤ R) :
    DependsOnFinset (event T U c x r R) (sites T U x r R) := by
  classical
  have transfer (ω σ : T.V → Bool) (he : ∀ v ∈ sites T U x r R, ω v = σ v)
      (h : ω ∈ event T U c x r R) : σ ∈ event T U c x r R := by
    obtain ⟨l, ⟨n, hn, hw, hc, hi, hs, hend⟩, h₀, h₁⟩ := h
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have first := h₀ _ (List.head?_eq_some_head hne)
    have last := h₁ _ (List.getLast?_eq_some_getLast hne)
    rw [List.head_eq_getElem] at first
    rw [List.getLast_eq_getElem] at last
    have left (i : ℕ) (h : i + 1 < l.length) : ‖T.pos l[i] - x‖ < R := by
      by_cases h0 : i = 0
      · subst i
        exact first.trans_le hrR
      exact (hi i (by omega) h).2
    have right (i : ℕ) (h : i + 1 < l.length) : r ≤ ‖T.pos l[i + 1] - x‖ := by
      by_cases h' : i + 1 + 1 < l.length
      · exact (hi (i + 1) (by omega) h').1
      simpa only [show i + 1 = l.length - 1 by omega] using hrR.trans last
    refine ⟨l, ⟨n, hn, hw, ?_, hi, hs, hend⟩, h₀, h₁⟩
    intro v hv
    suffices hm : v ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax) by
      rw [← he v (Finset.mem_filter.mpr ⟨hm, (hc v hv).2⟩)]
      exact hc v hv
    have mem {a b : T.V} (hadj : T.G.Adj a b) (hlo : r - T.dMax ≤ ‖T.pos a - x‖)
        (hhi : ‖T.pos a - x‖ < R + T.dMax) :
        a ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax) :=
      Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj x _ hadj hhi.le, hlo, hhi⟩
    have hd := T.dMax_nonneg
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
    cases i with
    | zero =>
      have hadj := hw 0 (by omega)
      exact mem hadj (by linarith [right 0 (by omega), step hadj.symm x]) (by linarith)
    | succ i =>
      have hadj := (hw i hi').symm
      exact mem hadj (by linarith [right i hi']) (by linarith [left i hi', step hadj x])
  intro ω σ he
  exact ⟨transfer ω σ he, transfer σ ω (fun v hv => (he v hv).symm)⟩

theorem disjoint_sites {V : Set ℂ} (h : Disjoint U V) :
    Disjoint (sites T U x r R) (sites T V x r R) := by
  classical
  exact Finset.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp h
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2

/-! ## An oriented rectangle with room for the two endpoint edges -/

variable {θ s : ℝ}

/-- Coordinates obtained by rotating the displacement z by −θ. -/
noncomputable def coord (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(θ * Complex.I)) * z

theorem norm_coord (θ : ℝ) (z : ℂ) : ‖coord θ z‖ = ‖z‖ := by
  rw [coord, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
    one_mul]

/-- A semi-infinite strip pointing along θ, away from x. -/
def tube (θ : ℝ) (x : ℂ) (r s : ℝ) : Set ℂ :=
  {z | r / 4 ≤ (coord θ (z - x)).re ∧ |(coord θ (z - x)).im| ≤ s}

/-- The two side midpoints are at radial distances r/2 and R + r/2. -/
noncomputable def center (θ : ℝ) (x : ℂ) (r R : ℝ) : ℂ :=
  x + Complex.exp (θ * Complex.I) * ((r / 2 + R / 2 : ℝ) : ℂ)

/-- Horizontal crossing in the frame θ with the requested colour. -/
noncomputable def crossing (T : PeriodicTriangulation) (c : Bool) (θ : ℝ) (x : ℂ) (r R s : ℝ) :
    Set (T.V → Bool) :=
  let y := center θ x r R
  {ω | HasColorCrossing T c (rotatedRect θ y R s)
    (rectLeftSide θ y R s) (rectRightSide θ y R s) ω}

private lemma edge_dist {u v : T.V} {z : ℂ} (ha : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    ‖T.pos u - z‖ ≤ T.dMax ∧ ‖T.pos v - z‖ ≤ T.dMax := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  constructor
  · rw [show T.pos u - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        (t : ℂ) * (T.pos u - T.pos v) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (T.edge_dist_le_dMax ha)
  · rw [show T.pos v - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        ((1 - t : ℝ) : ℂ) * (T.pos v - T.pos u) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht')]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      (T.edge_dist_le_dMax ha.symm)

private lemma near_rect {p z : ℂ} (hs : s ≤ r / 16)
    (hd : ‖p - z‖ ≤ s / 2)
    (hre : -(R / 2) ≤ (coord θ (z - center θ x r R)).re)
    (him : |(coord θ (z - center θ x r R)).im| ≤ s / 2) :
    p ∈ tube θ x r s ∧
      |(coord θ (p - x)).re - ((coord θ (z - center θ x r R)).re + (r / 2 + R / 2))|
        ≤ s / 2 := by
  have hzero : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have heq : coord θ (p - x) = coord θ (p - z) + coord θ (z - center θ x r R) +
      ((r / 2 + R / 2 : ℝ) : ℂ) := by
    unfold coord center
    linear_combination ((r / 2 + R / 2 : ℝ) : ℂ) * hzero
  rw [← norm_coord θ (p - z)] at hd
  have hd₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  have hd₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  have hz := abs_le.mp him
  have hs' := (abs_nonneg _).trans him
  change (_ ∧ |(coord θ (p - x)).im| ≤ s) ∧ _
  rw [heq]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- All crossing vertices, including the two allowed outside the rectangle,
stay in the tube. The inner and outer endpoint margins absorb the edge error. -/
theorem crossing_subset_tube (hd : 2 * T.dMax ≤ s) (hs : s ≤ r / 16) (hrR : r ≤ R) :
    crossing T c θ x r R s ⊆ event T (tube θ x r s) c x r R := by
  rintro ω ⟨l, n, hw, hc, hi, ⟨z, hz, hzL⟩, ⟨p, hp, hpR⟩⟩
  have hr : 0 < r := by linarith [T.dMax_pos]
  have hadj : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
    simpa only [show l.length - 2 + 1 = l.length - 1 by omega] using
      hw (l.length - 2) (by omega)
  have hdz : ‖T.pos (l[0]'(by omega)) - z‖ ≤ s / 2 :=
    (edge_dist (hw 0 (by omega)) hz).1.trans (by linarith)
  have hdp : ‖T.pos (l[l.length - 1]'(by omega)) - p‖ ≤ s / 2 :=
    (edge_dist hadj hp).2.trans (by linarith)
  change (coord θ (z - center θ x r R)).re = -(R / 2) ∧
    |(coord θ (z - center θ x r R)).im| ≤ s / 2 at hzL
  change (coord θ (p - center θ x r R)).re = R / 2 ∧
    |(coord θ (p - center θ x r R)).im| ≤ s / 2 at hpR
  obtain ⟨ht₀, h₀⟩ := near_rect hs hdz hzL.1.ge hzL.2
  obtain ⟨ht₁, h₁⟩ := near_rect hs hdp
    (show -(R / 2) ≤ (coord θ (p - center θ x r R)).re by linarith [hpR.1]) hpR.2
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, he⟩ := walk_of_isVertexWalk l hne hw
  apply of_walk w hrR
  · rw [he]
    intro v hv
    refine ⟨hc v hv, ?_⟩
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
    by_cases h0 : i = 0
    · subst i
      exact ht₀
    by_cases hnext : i + 1 < l.length
    · have hm : |(coord θ (T.pos l[i] - center θ x r R)).re| ≤ R / 2 ∧
          |(coord θ (T.pos l[i] - center θ x r R)).im| ≤ s / 2 := hi i (by omega) hnext
      exact (near_rect hs (p := T.pos l[i]) (by rw [sub_self, norm_zero]; linarith [T.dMax_pos])
        (abs_le.mp hm.1).1 hm.2).1
    · have heq : i = l.length - 1 := by omega
      subst i
      exact ht₁
  · rw [List.head_eq_getElem, ← norm_coord θ]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [abs_of_nonneg ((div_pos hr (by norm_num : (0 : ℝ) < 4)).le.trans ht₀.1)]
    linarith [ht₀.2, (abs_le.mp h₀).2, hzL.1]
  · rw [List.getLast_eq_getElem, ← norm_coord θ]
    exact le_trans (by linarith [(abs_le.mp h₁).1, hpR.1]) (Complex.re_le_norm _)

/-! ## Angular estimates

The direction of the strip is measured from the midpoint of the prescribed
window. We use the principal argument only for a vector with positive real
part and then return to the landing convention in [0, 2π).
-/

noncomputable def mid (I : AngleArc) : ℝ := (I.lo + I.hi) / 2

private lemma polar_angle {d α : ℝ} (hd : 0 < d) (h₀ : 0 ≤ α) (h₁ : α < 2 * Real.pi) :
    posAngle ((d : ℂ) * Complex.exp (α * Complex.I)) = α := by
  unfold posAngle
  rw [Complex.arg_ofReal_mul hd]
  by_cases h : α ≤ Real.pi
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
      ⟨by linarith [Real.pi_pos], h⟩]
    simp [h₀]
  · have he : Complex.exp (α * Complex.I) =
        Complex.exp (((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show (((α - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (α : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [he, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
      ⟨by linarith, by linarith [Real.pi_pos]⟩]
    split <;> linarith

private lemma rotate_angle {w : ℂ} {α : ℝ} (hw : 0 < w.re)
    (h₀ : 0 ≤ α + w.arg) (h₁ : α + w.arg < 2 * Real.pi) :
    posAngle (Complex.exp (α * Complex.I) * w) = α + w.arg := by
  have he : Complex.exp (α * Complex.I) * w =
      (‖w‖ : ℂ) * Complex.exp (((α + w.arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm,
      Complex.norm_mul_exp_arg_mul_I]
  rw [he]
  exact polar_angle (hw.trans_le (Complex.re_le_norm _)) h₀ h₁

/-- The actual angle has margin at least η/4 on each side of the window. -/
theorem angle_bounds {z : ℂ} (hr : 0 < r) (hs : s ≤ η * r / 16)
    (hI : η ≤ I.hi - I.lo) (hη : 0 < η) (hz : z ∈ tube (φ + mid I) x r s) :
    I.lo + η / 4 ≤ posAngle (coord φ (z - x)) ∧
      posAngle (coord φ (z - x)) ≤ I.hi - η / 4 := by
  let w := coord (φ + mid I) (z - x)
  have hw : r / 4 ≤ w.re := hz.1
  have hre : 0 < w.re := by linarith
  have him : |w.im| ≤ s := hz.2
  have ha : |w.arg| ≤ η / 4 := by
    have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
    rw [← Real.arctan_tan hb.1 hb.2, Complex.tan_arg]
    apply Real.abs_arctan_le_abs.trans
    rw [abs_div, abs_of_pos hre, div_le_iff₀ hre]
    linarith [mul_le_mul_of_nonneg_left hw hη.le]
  have h₀ : I.lo + η / 4 ≤ mid I + w.arg := by
    unfold mid
    linarith [(abs_le.mp ha).1]
  have h₁ : mid I + w.arg ≤ I.hi - η / 4 := by
    unfold mid
    linarith [(abs_le.mp ha).2]
  have he : coord φ (z - x) = Complex.exp (mid I * Complex.I) * w := by
    unfold w coord
    rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  rw [he, rotate_angle hre (by linarith [I.lo_nonneg]) (by linarith [I.hi_le])]
  exact ⟨h₀, h₁⟩

theorem tube_subset_sector (hr : 0 < r) (hs : s ≤ η * r / 16)
    (hI : η ≤ I.hi - I.lo) (hη : 0 < η) :
    tube (mid I) x r s ⊆ sector x I := by
  intro z hz
  have h := angle_bounds (φ := 0) (z := z) (x := x) hr hs hI hη (by simpa using hz)
  simp only [coord, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma im_pos {w : ℂ} (h₀ : 0 < posAngle w) (h₁ : posAngle w < Real.pi) :
    0 < w.im := by
  unfold posAngle at h₀ h₁
  split_ifs at h₀ h₁
  · have h := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
    rw [Complex.sin_arg] at h
    exact (div_pos_iff.mp h).elim And.left (fun h' => absurd h'.2 (norm_nonneg _).not_gt)
  · linarith [Complex.neg_pi_lt_arg w]

theorem tube_subset_halfSector (hr : 0 < r) (hs : s ≤ η * r / 16)
    (hI : η ≤ I.hi - I.lo) (hη : 0 < η) (hπ : I.hi ≤ Real.pi)
    (hx : 0 ≤ (coord φ x).im) :
    tube (φ + mid I) x r s ⊆ halfSector φ x I := by
  intro z hz
  obtain ⟨ha, hb⟩ := angle_bounds hr hs hI hη hz
  have him : 0 < (coord φ (z - x)).im := im_pos
    (by linarith [I.lo_nonneg]) (by linarith)
  refine ⟨?_, by change I.lo < posAngle (coord φ (z - x)); linarith,
    by change posAngle (coord φ (z - x)) < I.hi; linarith⟩
  change 0 < (coord φ z).im
  unfold coord at hx him ⊢
  rw [mul_sub, Complex.sub_im] at him
  linarith

theorem on_boundary (φ t : ℝ) :
    (coord φ (Complex.exp (φ * Complex.I) * (t : ℂ))).im = 0 := by
  rw [coord, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
    Complex.ofReal_im]

/-! ## RSW in a prescribed window -/

/-- One fixed aspect ratio for the entire range r ≤ R ≤ 256r. -/
noncomputable def aspect (η : ℝ) : ℝ := 4096 / min η 1

theorem aspect_ge_one (hη : 0 < η) : 1 ≤ aspect η := by
  rw [aspect, le_div_iff₀ (lt_min hη zero_lt_one)]
  linarith [min_le_right η 1]

theorem aspect_pos (hη : 0 < η) : 0 < aspect η :=
  zero_lt_one.trans_le (aspect_ge_one hη)

private theorem thin (hη : 0 < η) (hr : 0 < r) (hR : R ≤ 256 * r) :
    R / aspect η ≤ r / 16 ∧ R / aspect η ≤ η * r / 16 := by
  rw [aspect, div_div_eq_mul_div]
  have h := mul_le_mul_of_nonneg_right hR (lt_min hη zero_lt_one).le
  constructor
  · linarith [mul_le_mul_of_nonneg_left (min_le_right η 1) hr.le]
  · linarith [mul_le_mul_of_nonneg_left (min_le_left η 1) hr.le]

theorem crossing_subset_bulk (hη : 0 < η) (hI : η ≤ I.hi - I.lo)
    (hd : 2 * T.dMax ≤ R / aspect η) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 256 * r) :
    crossing T c (mid I) x r R (R / aspect η) ⊆ event T (sector x I) c x r R :=
  let hs := thin hη hr hR
  (crossing_subset_tube hd hs.1 hrR).trans (mono_domain (tube_subset_sector hr hs.2 hI hη))

theorem crossing_subset_half (hη : 0 < η) (hI : η ≤ I.hi - I.lo)
    (hd : 2 * T.dMax ≤ R / aspect η) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 256 * r)
    (hπ : I.hi ≤ Real.pi) (hx : 0 ≤ (coord φ x).im) :
    crossing T c (φ + mid I) x r R (R / aspect η) ⊆ event T (halfSector φ x I) c x r R :=
  let hs := thin hη hr hR
  (crossing_subset_tube hd hs.1 hrR).trans
    (mono_domain (tube_subset_halfSector hr hs.2 hI hη hπ hx))

/-- Only horizontal lower bounds, at the one chosen size, in all orientations
and at arbitrary centres, are used. -/
theorem lower_of_crossings (p : unitInterval) (c : Bool) (x : ℂ) {q : ℝ}
    (hη : 0 < η) (hI : η ≤ I.hi - I.lo) (hd : 2 * T.dMax ≤ R / aspect η)
    (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 256 * r)
    (hcross : ∀ (θ : ℝ) (y : ℂ),
      q ≤ (T.percMeasure p).real (horizBlackCross T θ y R (R / aspect η)) ∧
      q ≤ (T.percMeasure p).real (horizWhiteCross T θ y R (R / aspect η))) :
    q ≤ (T.percMeasure p).real (event T (sector x I) c x r R) ∧
    ∀ φ : ℝ, I.hi ≤ Real.pi → 0 ≤ (coord φ x).im →
      q ≤ (T.percMeasure p).real (event T (halfSector φ x I) c x r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  have h (θ : ℝ) : q ≤ (T.percMeasure p).real (crossing T c θ x r R (R / aspect η)) := by
    obtain ⟨hb, hw⟩ := hcross θ (center θ x r R)
    cases c
    · exact hw
    · exact hb
  refine ⟨(h _).trans (measureReal_mono (crossing_subset_bulk hη hI hd hr hrR hR)), ?_⟩
  intro φ hπ hx
  exact (h _).trans (measureReal_mono (crossing_subset_half hη hI hd hr hrR hR hπ hx))

/-- The uniform finite-cutoff bound, with constants independent of p and L₀. -/
theorem lower_of_uniform_rsw {p : unitInterval} {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}
    (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (c : Bool) (x : ℂ) (hη : 0 < η) (hI : η ≤ I.hi - I.lo)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ≤ (T.percMeasure p).real (event T (sector x I) c x r R) ∧
    ∀ φ : ℝ, I.hi ≤ Real.pi → 0 ≤ (coord φ x).im →
      cRSW (aspect η) ≤ (T.percMeasure p).real (event T (halfSector φ x I) c x r R) := by
  obtain ⟨hstar, _, hbox⟩ := hRSW
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hd : 2 * T.dMax ≤ rStar := by linarith [T.dMax_pos]
  have hpos : 0 < rStar := by linarith [T.dMax_pos]
  have hρ := aspect_pos hη
  have hr' : rStar ≤ r := (le_mul_of_one_le_left hpos.le (aspect_ge_one hη)).trans hr
  have hs : rStar ≤ R / aspect η := (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact hr.trans hrR)
  have he : aspect η * (R / aspect η) = R := by field_simp
  have hs' : R / aspect η ≤ R := div_le_self (hpos.le.trans (hr'.trans hrR)) (aspect_ge_one hη)
  refine lower_of_crossings p c x hη hI (hd.trans hs) (hpos.trans_le hr') hrR hR ?_
  intro θ y
  have h := hbox (aspect η) (R / aspect η) θ y hρ hs (hs'.trans hL)
    (by rw [he]; exact hr'.trans hrR) (by rwa [he])
  rw [he] at h
  exact ⟨h.1, h.2.2.1⟩

/-- At criticality only the black horizontal lower bound of the all-scales
statement is needed. The same constants work in bulk and every half-plane. -/
theorem critical_lower (T : PeriodicTriangulation)
    (hblack : ∀ ρ : ℝ, 0 < ρ → ∃ q s₀ : ℝ, 0 < q ∧
      ∀ (θ s : ℝ) (y : ℂ), s₀ ≤ s → q ≤ T.critMeasure.real (horizBlackCross T θ y (ρ * s) s))
    (hη : 0 < η) :
    ∃ q r₀ : ℝ, 0 < q ∧ 1 ≤ r₀ ∧
      ∀ (c : Bool) (x : ℂ) (I : AngleArc) {r R : ℝ}, η ≤ I.hi - I.lo →
        r₀ ≤ r → r ≤ R → R ≤ 256 * r →
        q ≤ T.critMeasure.real (event T (sector x I) c x r R) ∧
        ∀ φ : ℝ, I.hi ≤ Real.pi → 0 ≤ (coord φ x).im →
          q ≤ T.critMeasure.real (event T (halfSector φ x I) c x r R) := by
  have hρ := aspect_pos hη
  obtain ⟨q, s₀, hq, hrect⟩ := hblack (aspect η) hρ
  refine ⟨q, max 1 (aspect η * max s₀ (2 * T.dMax)), hq, le_max_left _ _, ?_⟩
  intro c x I r R hI hr hrR hR
  have hr' := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hs : max s₀ (2 * T.dMax) ≤ R / aspect η := by
    rw [le_div_iff₀ hρ, mul_comm]
    exact (le_max_right _ _).trans (hr.trans hrR)
  refine lower_of_crossings PeriodicTriangulation.halfParam c x hη hI
    ((le_max_right _ _).trans hs) hr' hrR hR ?_
  intro θ y
  have h := hrect θ _ y ((le_max_left _ _).trans hs)
  rw [show aspect η * (R / aspect η) = R by field_simp] at h
  refine ⟨h, ?_⟩
  change q ≤ T.critMeasure.real (horizWhiteCross T θ y R (R / aspect η))
  rwa [critMeasure_horizWhite_eq_horizBlack]

end PercolationRSW.RadialArm
