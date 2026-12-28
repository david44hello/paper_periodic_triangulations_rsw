-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatBelt
public import PercolationRSW.ReimerArms

@[expose] public section

/-!
# Overflow of a sweep in a flat strip

A single opposite-color vertical crossing through the middle of the
strip rules out every monochromatic crossing of the given color.
The witnesses for Reimer consist only of the paths in the sweep.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open MeasureTheory PeriodicTriangulation Reroute ReimerArms

variable {T : PeriodicTriangulation} {D : Strip T} {h : ℝ}
  {ω : T.V → Bool} {c : Bool} {l : List T.V}

/-- The color on a proper crossing is certified on its list of vertices. -/
def monoCrossing (D : Strip T) (c : Bool) (ω : T.V → Bool) (l : List T.V) : Prop :=
  Crossing D.domain l ∧ ∀ v ∈ l, ω v = c

theorem Catalogue.overflow_subset (K : D.Catalogue) (m : ℕ) :
    K.family.overflow m ⊆ manyPaths D.monoCrossing m := by
  rintro σ ⟨f, hf⟩
  exact ⟨fun i => σ (K.family.tip (f i).1), fun i => K.family.path (f i).1,
    fun i => ⟨K.drawing.proper _, (hf i).1.1⟩, hf.disjoint⟩

def blockerCenter (D : Strip T) : ℂ := ⟨(D.a + D.b) / 2, D.M / 2⟩

private theorem crossing_curve (hc : Crossing D.domain l) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Set.Icc 0 1) ∧
      (f 0).re < D.a + T.dMax ∧ D.b - T.dMax < (f 1).re ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, D.c ≤ (f t).im ∧ (f t).im ≤ D.d) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ l, ∃ v ∈ l,
        T.G.Adj u v ∧ f t ∈ closedSeg (T.pos u) (T.pos v) := by
  obtain ⟨x, hx, h₀⟩ := hc.start
  obtain ⟨y, hy, h₁⟩ := hc.finish
  have hne : x ≠ y := fun e => Set.disjoint_left.mp D.domain.separate hx (e.symm ▸ hy)
  have hn : 2 ≤ l.length := by
    match l with
    | [] => contradiction
    | [_] => exact (hne ((Option.some.inj h₀).symm.trans (Option.some.inj h₁))).elim
    | _ :: _ :: _ => simp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h₀
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h₁
  have hn' : 2 ≤ (l.map T.pos).length := by simpa using hn
  have edge (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ u ∈ l, ∃ v ∈ l, T.G.Adj u v ∧
        plCurve (l.map T.pos) t ∈ closedSeg (T.pos u) (T.pos v) := by
    obtain ⟨i, hi, he⟩ := plCurve_mem_seg _ hn' ht
    have hi' : i + 1 < l.length := by simpa using hi
    refine ⟨_, List.getElem_mem (show i < l.length by omega),
      _, List.getElem_mem hi', (hc.walk i hi').1, ?_⟩
    simpa only [List.getElem_map] using he
  refine ⟨_, plCurve_continuousOn _ hn', ?_, ?_, ?_, edge⟩
  · rw [plCurve_zero _ hn', List.getElem_map, Option.some.inj h₀]
    exact D.entry_bound hx
  · simp only [plCurve_one _ hn', List.length_map, List.getElem_map, Option.some.inj h₁]
    exact D.exit_bound hy
  · intro t ht
    obtain ⟨u, hu, v, hv, _, a, ha, ha', e⟩ := edge t ht
    obtain ⟨hu₀, hu₁⟩ := (hc.inside u hu).2.2
    obtain ⟨hv₀, hv₁⟩ := (hc.inside v hv).2.2
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu₀.le (sub_nonneg.mpr ha'),
        mul_le_mul_of_nonneg_left hv₀.le ha]
    · linarith [mul_le_mul_of_nonneg_left hu₁.le (sub_nonneg.mpr ha'),
        mul_le_mul_of_nonneg_left hv₁.le ha]

/-- The clearance at each end of the strip covers the possible loss
of one edge in passing from a boundary stub to its incident vertex. -/
theorem monoCrossing.excludes_vertical (hc : D.monoCrossing c ω l)
    (hw : 4*h*D.M ≤ D.b - D.a) :
    ω ∉ vertical T (!c) 0 D.blockerCenter (h*D.M) (2*D.M) := by
  rintro ⟨k, hn, hk, hcol, hi, hb, ht⟩
  obtain ⟨f, hf, hf₀, hf₁, hfy, hedge⟩ := crossing_curve hc.1
  have hM := D.pos
  obtain ⟨g, hg, hg₀, hg₁, hgR, hgE⟩ := crossing_trimmed_curve T
    (θ := 0) (x := D.blockerCenter) (a := h*D.M) (b := 2*D.M)
    (S₁ := rectBottomSide 0 D.blockerCenter (h*D.M) (2*D.M))
    (S₂ := rectTopSide 0 D.blockerCenter (h*D.M) (2*D.M))
    (fun _ hz => ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by positivity)]⟩)
    (fun _ hz => ⟨hz.1, by rw [hz.2, abs_of_nonneg (by positivity)]⟩) hn hi hb ht
  have hdeep : D.a + 20*T.dMax ≤ D.b := D.deep
  have hgx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      D.a + T.dMax ≤ (g t).re ∧ (g t).re ≤ D.b - T.dMax := by
    have hx := (hgR t ht).1
    simp [blockerCenter, abs_le] at hx
    constructor <;> linarith [T.dMax_nonneg]
  simp [rectBottomSide, rectTopSide, blockerCenter] at hg₀ hg₁
  obtain ⟨s, hs, t, ht', e⟩ := continuous_crossings_intersect
    hf hg hfy hf₀.le hf₁.le hgx (by linarith [hg₀.2, D.bottom]) (by linarith [hg₁.2, D.top])
  obtain ⟨u, hu, v, hv, huv, hseg⟩ := hedge s hs
  obtain ⟨i, hi', hseg'⟩ := hgE t ht'
  have ne {x y : T.V} (hx : x ∈ l) (hy : y ∈ k) : x ≠ y := by
    rintro rfl
    have h := (hc.2 x hx).symm.trans (hcol x hy)
    cases c <;> contradiction
  rw [e] at hseg
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints huv (hk i hi')
    (ne hu (List.getElem_mem _)) (ne hu (List.getElem_mem _))
    (ne hv (List.getElem_mem _)) (ne hv (List.getElem_mem _))) hseg hseg'

variable {p : unitInterval} {s L : ℝ} {profile : ℝ → ℝ}

private theorem measurable_of_dep {A : Set (T.V → Bool)} {S : Finset T.V}
    (h : DependsOnFinset A S) : MeasurableSet A := by
  have he : A = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ A} := by
    ext ω
    exact h ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [he]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

/-- Even when the colors are chosen after sampling, each path rules out
the opposite crossing for every recoloring of the off-path sites. -/
theorem manyCrossings_le (hReimer : ReimerInequality T p) (hw : 4*h*D.M ≤ D.b - D.a)
    {q : ℝ} (hq : 0 ≤ q) (hrect : rectLower T p q (2*D.M) (h*D.M)) (m : ℕ) :
    (T.percMeasure p).real (manyPaths D.monoCrossing m) ≤
      2 * (1 - q) ^ ((m+1)/2) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have H (c : Bool) := hrect.vert hq (!c) 0 D.blockerCenter
  refine manyPaths_le hReimer (P := D.monoCrossing)
    (E := fun c => (vertical T (!c) 0 D.blockerCenter (h*D.M) (2*D.M))ᶜ) ?_ ?_ ?_ m
  · intro c ω l hc σ he
    have hs : D.monoCrossing c σ l := ⟨hc.1, fun v hv => (he v hv).trans (hc.2 v hv)⟩
    exact hs.excludes_vertical hw
  · intro c
    obtain ⟨S, hS⟩ := (H c).dep
    exact ⟨S, fun ω σ he => not_congr (hS ω σ he)⟩
  · intro c
    obtain ⟨S, hS⟩ := (H c).dep
    rw [measureReal_compl (measurable_of_dep hS), probReal_univ]
    exact sub_le_sub_left (H c).lower _

/-- The exponential rate uses only the fixed aspect ratio `2/h` and the
RSW profile, uniformly over strips, catalogues and upper scales. -/
theorem Catalogue.overflow_le (K : D.Catalogue) (hReimer : ReimerInequality T p)
    (hR : HasUniformEuclideanRSW T p s L profile)
    (hh : 0 < h) (hsmall : h ≤ 1/100) (hw : 4*h*D.M ≤ D.b - D.a)
    (hs : s ≤ h*D.M) (hL : 2*D.M ≤ L) (m : ℕ) :
    (T.percMeasure p).real (K.family.overflow m) ≤
      2 * (1 - profile (2/h)) ^ ((m+1)/2) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have ha : 0 < 2/h := by positivity
  have hb : h*D.M ≤ 2*D.M := mul_le_mul_of_nonneg_right (by linarith) D.pos.le
  have he : 2/h * (h*D.M) = 2*D.M := by rw [← mul_assoc, div_mul_cancel₀ _ hh.ne']
  refine (measureReal_mono (K.overflow_subset m)).trans
    (manyCrossings_le hReimer hw (hR.2.1 _ ha).1.le ?_ m)
  rw [← he]
  exact rectLower.of_rsw hR ha hs (hb.trans hL) (by rw [he]; exact hs.trans hb)
    (by rwa [he])

end PercolationRSW.ArmSweep.Flat.Strip
