-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmSeparationInduction
public import PercolationRSW.CircuitContact
public import PercolationRSW.CriticalArms
public import PercolationRSW.PlanarCrossings

@[expose] public section

/-!
# Proposition 2.16, Step 5b — circuits around corners and exposed endpoints

The critical rectangle estimates suffice for the precise Euclidean annuli. We use narrow strips in the four-rectangle construction.
Keeping only sites in a slightly smaller annulus forces the resulting
circuit to have the required clearance even on its edges.
-/

namespace PercolationRSW.GuardAnnuli

open MeasureTheory PeriodicTriangulation ArmSeparation

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {ω : T.V → Bool}
  {x : ℂ} {r : ℝ} {c : Bool}

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold percMeasure
  infer_instance

private lemma edge_close {u v : T.V} {z : ℂ} (hadj : T.G.Adj u v)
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

private lemma close_radius {a b : ℂ} (x : ℂ) {d : ℝ} (h : ‖a - b‖ ≤ d) :
    ‖a - x‖ ≤ ‖b - x‖ + d ∧ ‖b - x‖ ≤ ‖a - x‖ + d := by
  have h₁ := norm_sub_le (a - b) (x - b)
  have h₂ := norm_sub_le (b - a) (x - a)
  rw [sub_sub_sub_cancel_right, norm_sub_rev x] at h₁
  rw [sub_sub_sub_cancel_right, norm_sub_rev x a, norm_sub_rev b a] at h₂
  constructor <;> linarith

/-- Tighten the separating radii when the entire trace stays in a narrower shell.
Extend the test curve radially at both ends. -/
private lemma tighten {S : Set ℂ} (hr : 0 < r)
    (hS : ∀ z ∈ S, 1.1 * r ≤ ‖z - x‖ ∧ ‖z - x‖ < 1.8 * r)
    (hsep : ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
      γ 0 ∈ openDisk x r → γ 1 ∉ openDisk x (2 * r) → ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S)
    (γ : ℝ → ℂ) (hc : ContinuousOn γ (Set.Icc 0 1))
    (h₀ : ‖γ 0 - x‖ < 1.1 * r) (h₁ : 1.8 * r ≤ ‖γ 1 - x‖) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := by
  let f := fun t : ℝ => max 0 (min 1 (3*t - 1))
  let g := fun t : ℝ => x + ((3*t - f t : ℝ) : ℂ) * (γ (f t) - x)
  have hf (t : ℝ) : f t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have hf' : ContinuousOn f (Set.Icc 0 1) := by unfold f; fun_prop
    have hγ := hc.comp hf' (fun t _ => hf t)
    change ContinuousOn (fun t => γ (f t)) _ at hγ
    exact continuousOn_const.add
      ((show ContinuousOn (fun t => ((3*t - f t : ℝ) : ℂ)) (Set.Icc 0 1) by
        unfold f; fun_prop).mul (hγ.sub continuousOn_const))
  have hg (t : ℝ) (ht : f t ≤ 3*t) :
      ‖g t - x‖ = (3*t - f t) * ‖γ (f t) - x‖ := by
    rw [show g t - x = ((3*t - f t : ℝ) : ℂ) * (γ (f t) - x) by simp [g],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
  obtain ⟨t, ht, h⟩ := hsep g hcont
    (by change ‖g 0 - x‖ < r; norm_num [g, f]; exact hr)
    (by
      change ¬ ‖g 1 - x‖ < 2 * r
      rw [hg 1 (by linarith [(hf 1).2]), show f 1 = 1 by norm_num [f]]
      linarith)
  obtain ⟨hl, hu⟩ := hS _ h
  by_cases ha : 3*t ≤ 1
  · have he : f t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hg t (by rw [he]; linarith [ht.1]), he] at hl
    linarith [mul_le_of_le_one_left (norm_nonneg (γ 0 - x)) ha]
  by_cases hb : 2 ≤ 3*t
  · have he : f t = 1 := by simp [f, min_eq_left (show 1 ≤ 3*t - 1 by linarith)]
    rw [hg t (by rw [he]; linarith), he] at hu
    linarith [le_mul_of_one_le_left (norm_nonneg (γ 1 - x)) (show 1 ≤ 3*t - 1 by linarith)]
  have he : 3*t - f t = 1 := by
    unfold f
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  refine ⟨f t, hf t, ?_⟩
  unfold g at h
  rw [he, Complex.ofReal_one, one_mul, add_comm x, sub_add_cancel] at h
  exact h

private def mask (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (r : ℝ)
    (ω : T.V → Bool) (v : T.V) : Bool := by
  classical
  exact if 1.11 * r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ 1.794 * r then ω v else !c

private lemma unmask (hr : 200 * T.dMax ≤ r)
    (h : mask T c x r ω ∈ AnnulusCircuitEvent T c x r (2 * r)) :
    ω ∈ AnnulusCircuitEvent T c x (1.1 * r) (1.8 * r) := by
  obtain ⟨l, hn, hd, hw, hc, hs⟩ := h
  have hr' : 0 < r := by linarith [T.dMax_pos]
  have hmem (v) (hv : v ∈ l) :
      ω v = c ∧ 1.11 * r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ 1.794 * r := by
    have h₀ := (hc v hv).1
    unfold mask at h₀
    split_ifs at h₀ with h₁
    · exact ⟨h₀, h₁⟩
    · cases c <;> contradiction
  refine ⟨l, hn, hd, hw, ?_, ?_⟩
  · intro v hv
    obtain ⟨he, hl, hu⟩ := hmem v hv
    exact ⟨he, by linarith, by linarith⟩
  · intro γ hγ h₀ h₁
    refine tighten (x := x) (S := {z | ∃ i : Fin l.length, z ∈ closedSeg (T.pos l[i.val])
      (T.pos (l[(i.val+1)%l.length]'(Nat.mod_lt _ (by omega))))})
      hr' ?_ hs γ hγ h₀ (not_lt.mp h₁)
    rintro z ⟨i, hi⟩
    have ⟨_, hl, hu⟩ := hmem l[i.val] (List.getElem_mem _)
    have ⟨h₁', h₂'⟩ := close_radius x (edge_close (hw i) hi).1
    constructor <;> linarith

private lemma narrow {A B C D E F : Set ℂ} (hr : 200 * T.dMax ≤ r)
    (ha : A ⊆ D) (hb : B ⊆ E) (hc : C ⊆ F) (hba : B ⊆ A) (hca : C ⊆ A)
    (hs : ∀ z ∈ A, 1.115 * r ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 1.789 * r)
    (h : HasColorCrossing T c A B C ω) :
    HasColorCrossing T c D E F (mask T c x r ω) := by
  obtain ⟨l, hn, hw, hcol, hm, ⟨z, hz, hz'⟩, ⟨w, hw', hw''⟩⟩ := h
  refine ⟨l, hn, hw, ?_, fun i h₀ hi => ha (hm i h₀ hi), ⟨z, hz, hb hz'⟩,
    ⟨w, hw', hc hw''⟩⟩
  intro v hv
  have hnear : ∃ a ∈ A, ‖T.pos v - a‖ ≤ T.dMax := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    by_cases h₀ : i = 0
    · subst i
      exact ⟨z, hba hz', (edge_close (hw 0 (by omega)) hz).1⟩
    by_cases hi' : i + 1 < l.length
    · exact ⟨_, hm i (by omega) hi', by simpa using T.dMax_nonneg⟩
    · have he : T.G.Adj (l[l.length-2]'(by omega)) (l[l.length-1]'(by omega)) := by
        simpa only [show l.length - 2 + 1 = l.length - 1 by omega] using
          hw (l.length - 2) (by omega)
      have hi'' : l[i] = l[l.length-1]'(by omega) := by congr 1; omega
      rw [hi'']
      exact ⟨w, hca hw'', (edge_close he hw').2⟩
  obtain ⟨a, h₁, h₂⟩ := hnear
  obtain ⟨hl, hu⟩ := hs a h₁
  obtain ⟨hd, hd'⟩ := close_radius x h₂
  have he : 1.11 * r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ 1.794 * r := by
    constructor <;> linarith
  simp only [mask, ite_eq_left he, hcol v hv]

private lemma strip_coord {u t s : ℝ} (ht : |t| = 1.14 * r) (h : |u - t| ≤ r / 20 / 2)
    (hd : |t - s| ≤ 0.075 * r) :
    |u - s| ≤ 27 / 100 * r / 2 ∧ 1.115 * r ≤ |u| ∧ |u| ≤ 1.165 * r := by
  have hr : 0 ≤ r := by linarith [abs_nonneg t]
  have h₁ := abs_add_le (u - t) (t - s)
  have h₂ := abs_sub_abs_le_abs_sub u t
  have h₃ := abs_sub_abs_le_abs_sub t u
  rw [sub_add_sub_cancel] at h₁
  rw [abs_sub_comm t u] at h₃
  constructor
  · linarith
  constructor <;> linarith

private lemma strip_norm {u v d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (he : d^2 = u*u + v*v)
    (hu : |u| ≤ 1.35 * r) (hv : 1.115 * r ≤ |v| ∧ |v| ≤ 1.165 * r) :
    1.115 * r ≤ d ∧ d ≤ 1.789 * r := by
  have hs := sq_le_sq₀ (abs_nonneg u) (show 0 ≤ 1.35 * r by positivity) |>.mpr hu
  have ht := sq_le_sq₀ (abs_nonneg v) (show 0 ≤ 1.165 * r by positivity) |>.mpr hv.2
  have h₀ := sq_le_sq₀ (show 0 ≤ 1.115 * r by positivity) (abs_nonneg v) |>.mpr hv.1
  rw [sq_abs] at hs ht h₀
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg r]

private def hor (T : PeriodicTriangulation) (c : Bool) (y : ℂ) (a b : ℝ) : Event T :=
  {ω | HasColorCrossing T c (rotatedRect 0 y a b)
    (rectLeftSide 0 y a b) (rectRightSide 0 y a b) ω}

private def ver (T : PeriodicTriangulation) (c : Bool) (y : ℂ) (a b : ℝ) : Event T :=
  {ω | HasColorCrossing T c (rotatedRect 0 y a b)
    (rectBottomSide 0 y a b) (rectTopSide 0 y a b) ω}

private lemma hor_narrow {t s : ℝ} (hr : 200 * T.dMax ≤ r)
    (ht : |t| = 1.14 * r) (hd : |t - s| ≤ 0.075 * r)
    (h : ω ∈ hor T c (x + (t : ℂ) * Complex.I) (54 * (r/20)) (r/20)) :
    mask T c x r ω ∈ hor T c (x + (s : ℂ) * Complex.I) (10 * (27 / 100 * r)) (27 / 100 * r) := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  have hc (a : ℝ) (ha : |a - t| ≤ r / 20 / 2) := strip_coord ht ha hd
  refine narrow hr ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    intro z hz
    simp [rectLeftSide, rectRightSide, rotatedRect, ← sub_sub] at hz ⊢
  · exact ⟨by linarith [hz.1], (hc _ hz.2).1⟩
  · exact ⟨by linarith [hz.1], (hc _ hz.2).1⟩
  · exact ⟨by linarith [hz.1], (hc _ hz.2).1⟩
  · exact ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by positivity)], hz.2⟩
  · exact ⟨by rw [hz.1, abs_of_nonneg (by positivity)], hz.2⟩
  · exact strip_norm hr' (norm_nonneg (z-x))
      (by rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im])
      (by linarith [hz.1] : |z.re - x.re| ≤ 1.35 * r) (hc _ hz.2).2

private lemma ver_narrow {t s : ℝ} (hr : 200 * T.dMax ≤ r)
    (ht : |t| = 1.14 * r) (hd : |t - s| ≤ 0.075 * r)
    (h : ω ∈ ver T c (x + (t : ℂ)) (r/20) (54 * (r/20))) :
    mask T c x r ω ∈ ver T c (x + (s : ℂ)) (27 / 100 * r) (10 * (27 / 100 * r)) := by
  have hr' : 0 < r := by linarith [T.dMax_pos]
  have hc (a : ℝ) (ha : |a - t| ≤ r / 20 / 2) := strip_coord ht ha hd
  refine narrow hr ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    intro z hz
    simp [rectBottomSide, rectTopSide, rotatedRect, ← sub_sub] at hz ⊢
  · exact ⟨(hc _ hz.1).1, by linarith [hz.2]⟩
  · exact ⟨(hc _ hz.1).1, by linarith [hz.2]⟩
  · exact ⟨(hc _ hz.1).1, by linarith [hz.2]⟩
  · exact ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by positivity)]⟩
  · exact ⟨hz.1, by rw [hz.2, abs_of_nonneg (by positivity)]⟩
  · exact strip_norm hr' (norm_nonneg (z-x))
      (by rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, add_comm])
      (by linarith [hz.2] : |z.im - x.im| ≤ 1.35 * r) (hc _ hz.1).2

private lemma strips_subset (T : PeriodicTriangulation) (c : Bool) (x : ℂ) {r : ℝ}
    (hr : 200 * T.dMax ≤ r) :
    let w := r / 20
    let t := 1.14 * r
    hor T c (x - (t : ℂ) * Complex.I) (54*w) w ∩
      ver T c (x + (t : ℂ)) w (54*w) ∩
      hor T c (x + (t : ℂ) * Complex.I) (54*w) w ∩
      ver T c (x - (t : ℂ)) w (54*w) ⊆
      AnnulusCircuitEvent T c x (1.1 * r) (1.8 * r) := by
  intro w t ω h
  obtain ⟨⟨⟨hB, hR⟩, hU⟩, hL⟩ := h
  let s := 1215 / 1000 * r
  have ht : |t| = 1.14 * r := abs_of_nonneg (by unfold t; linarith [T.dMax_pos])
  have hd : |t - s| ≤ 0.075 * r := by
    unfold t s
    rw [abs_le]
    constructor <;> linarith [T.dMax_pos]
  have ht' : |-t| = 1.14 * r := by rwa [abs_neg]
  have hd' : |-t - -s| ≤ 0.075 * r := by rwa [neg_sub_neg, abs_sub_comm]
  refine unmask hr (four_rects_subset_annulusCircuit T c x
    (r := r) (by linarith [T.dMax_pos]) ⟨⟨⟨?_, ver_narrow hr ht hd hR⟩,
    hor_narrow hr ht hd hU⟩, ?_⟩)
  · have hh := hor_narrow (T := T) (x := x) (c := c) (ω := ω) hr ht' hd'
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hh
    exact hh hB
  · have hh := ver_narrow (T := T) (x := x) (c := c) (ω := ω) hr ht' hd'
    simp only [Complex.ofReal_neg, ← sub_eq_add_neg] at hh
    exact hh hL

private def horizontal (T : PeriodicTriangulation) (c : Bool) (θ : ℝ) (y : ℂ) (a b : ℝ) :
    Event T := {ω | HasColorCrossing T c (rotatedRect θ y a b)
      (rectLeftSide θ y a b) (rectRightSide θ y a b) ω}

private lemma horizontal_bound {q θ a b : ℝ} {y : ℂ}
    (hq : 0 ≤ q) (h : q ≤ (T.percMeasure p).real (horizontal T c θ y a b)) :
    Annular.Bound p c (horizontal T c θ y a b) q := by
  refine ⟨?_, ?_, hq, h⟩
  · rintro σ τ he ⟨l, hn, hw, hc, hm, hs, ht⟩
    exact ⟨l, hn, hw, fun v hv => he v (hc v hv), hm, hs, ht⟩
  · have hd := dependsOnFinset_horizBlackCross T θ y a b
    cases c
    · change ∃ S, DependsOnFinset (horizWhiteCross T θ y a b) S
      rw [← flipConfig_preimage_horizBlackCross]
      exact ⟨_, fun σ τ he => hd (flipConfig σ) (flipConfig τ)
        (fun v hv => congrArg Bool.not (he v hv))⟩
    · exact ⟨_, hd⟩

private lemma vertical_eq (T : PeriodicTriangulation) (c : Bool) (y : ℂ) (a b : ℝ) :
    ver T c y b a = horizontal T c (0 + Real.pi / 2) y a b := by
  cases c
  · change vertWhiteCross T 0 y b a = horizWhiteCross T _ y a b
    rw [← flipConfig_preimage_vertBlackCross, vertBlackCross_eq_horizBlackCross_rot,
      flipConfig_preimage_horizBlackCross]
  · exact vertBlackCross_eq_horizBlackCross_rot T 0 y b a

/-- Four narrow strips have aspect ratio 54. The bound holds at every
center for both colors under the finite-cutoff RSW hypothesis. -/
theorem circuit_lower {s L : ℝ} {f : ℝ → ℝ} (h : HasUniformEuclideanRSW T p s L f)
    (c : Bool) (x : ℂ) (hr : 20 * s ≤ r) (hL : 2.7 * r ≤ L) :
    (f 54)^4 ≤ (T.percMeasure p).real (AnnulusCircuitEvent T c x (1.1*r) (1.8*r)) := by
  have hd : 200 * T.dMax ≤ r := by
    have hd' : 0 ≤ T.dLambda := by unfold dLambda; positivity
    linarith [h.1]
  have hpos := (h.2.1 54 (by norm_num)).1
  let w := r/20
  let t := 1.14*r
  have hb (θ : ℝ) (y : ℂ) :
      Annular.Bound p c (horizontal T c θ y (54*w) w) (f 54) := by
    have hw : 0 < w := by unfold w; linarith [T.dMax_pos]
    have h₁ : s ≤ w := by unfold w; linarith
    have h₂ : 54*w ≤ L := by unfold w; linarith
    have hh := h.2.2 54 w θ y (by norm_num) h₁ (by linarith) (by linarith) h₂
    apply horizontal_bound hpos.le
    cases c
    · exact hh.2.2.1
    · exact hh.1
  have hv (y : ℂ) : Annular.Bound p c (ver T c y w (54*w)) (f 54) := by
    rw [vertical_eq]
    exact hb _ _
  have hp := ((((hb 0 (x - (t : ℂ)*Complex.I)).inter (hv (x + (t : ℂ)))).inter
    (hb 0 (x + (t : ℂ)*Complex.I))).inter (hv (x - (t : ℂ)))).lower
  rw [show (f 54)^4 = f 54 * f 54 * f 54 * f 54 by ring]
  exact hp.trans (measureReal_mono (strips_subset T c x hd))

/-! ## Independent concentric annuli -/

variable {a b s L : ℝ} {f : ℝ → ℝ} {n : ℕ}

private theorem measurable_of_dep {A : Event T} {S : Finset T.V}
    (h : DependsOnFinset A S) : MeasurableSet A := by
  have heq : A = S.restrict ⁻¹' {g : S → Bool | extendFalse S g ∈ A} := by
    ext σ
    exact h σ (extendFalse S (S.restrict σ))
      (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [heq]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

/-- At least one successful scale in the closed interval [a,b/2]. -/
def band (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (a b : ℝ) : Event T :=
  {ω | ∃ k : ℕ, a ≤ (4 : ℝ)^k ∧ 2 * (4 : ℝ)^k ≤ b ∧
    ω ∈ AnnulusCircuitEvent T c x (1.1 * 4^k) (1.8 * 4^k)}

/-- Any such circuit separates the entire inner disk from the exterior
of the outer disk, with all its sites between these two radii. -/
theorem band_subset : band T c x a b ⊆ AnnulusCircuitEvent T c x (1.1*a) (0.9*b) := by
  rintro ω ⟨k, hk, hk', l, hn, hd, hw, hc, hs⟩
  refine ⟨l, hn, hd, hw, ?_, ?_⟩
  · intro v hv
    obtain ⟨he, hl, hu⟩ := hc v hv
    exact ⟨he, by linarith, by linarith⟩
  · intro γ hγ h₀ h₁
    apply hs γ hγ
    · change ‖γ 0 - x‖ < _ at h₀ ⊢
      linarith
    · change ¬ ‖γ 1 - x‖ < _ at h₁ ⊢
      linarith

/-- Sites outside the band need never be inspected. -/
theorem band_dep : DependsOnFinset (band T c x a b) (T.annulusVertsFinset x (1.1*a) (0.9*b)) := by
  intro ω σ h
  have aux (τ ξ : T.V → Bool)
      (he : ∀ v ∈ T.annulusVertsFinset x (1.1*a) (0.9*b), τ v = ξ v) :
      τ ∈ band T c x a b → ξ ∈ band T c x a b := by
    rintro ⟨k, hk, hk', l, hn, hd, hw, hc, hs⟩
    refine ⟨k, hk, hk', l, hn, hd, hw, ?_, hs⟩
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨hcol, hl, hu⟩ := hc l[i] hv
    have hm : l[i] ∈ T.annulusVertsFinset x (1.1*a) (0.9*b) :=
      Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ (hw ⟨i, hi⟩)
        (by linarith), by linarith, by linarith⟩
    exact ⟨(he _ hm).symm.trans hcol, hl, hu⟩
  exact ⟨aux _ _ h, aux _ _ (fun v hv => (h v hv).symm)⟩

theorem power_disjoint (T : PeriodicTriangulation) (x : ℂ) {i j : ℕ} (h : i < j) :
    Disjoint (T.annulusVertsFinset x (1.1 * 4^i) (1.8 * 4^i))
      (T.annulusVertsFinset x (1.1 * 4^j) (1.8 * 4^j)) := by
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show i + 1 ≤ j from h)
  rw [pow_succ] at hh
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have hl : 1.1 * 4^j ≤ ‖T.pos v - x‖ := (Finset.mem_filter.mp hw).2.1
  have hu : ‖T.pos v - x‖ < 1.8 * 4^i := (Finset.mem_filter.mp hv).2.2
  linarith [show 0 ≤ (4 : ℝ)^i by positivity]

/-- Cost of missing all n independent trials. No independence across
colors, centers, or windows is required. -/
theorem prob_band_compl (h : HasUniformEuclideanRSW T p s L f)
    (c : Bool) (x : ℂ) (ha : 1 ≤ a) (hs : 20*s ≤ a)
    (hb : 2 * (4 : ℝ)^n * a ≤ b) (hL : 1.35*b ≤ L) :
    (T.percMeasure p).real (band T c x a b)ᶜ ≤ (1 - f 54 ^ 4)^n := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ha (by norm_num : (1 : ℝ) < 4)
  let u := fun i : ℕ => (4 : ℝ)^(k+1+i)
  have hu (i : ℕ) (hi : i < n) : a ≤ u i ∧ 2 * u i ≤ b := by
    constructor
    · exact hk'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · have hl : u i ≤ (4 : ℝ)^(k+n) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at hl
      linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (4 : ℝ)^n)]
  let G := fun i => AnnulusCircuitEvent T c x (1.1*u i) (1.8*u i)
  let S := fun i => T.annulusVertsFinset x (1.1*u i) (1.8*u i)
  have hd (i : ℕ) (_ : i < n) : DependsOnFinset (G i) (S i) :=
    dependsOnFinset_annulusCircuit T c x _ _
  have hsub : (band T c x a b)ᶜ ⊆ failed G n := by
    intro ω hω i hi hi'
    exact hω ⟨k+1+i, (hu i hi).1, (hu i hi).2, hi'⟩
  refine (measureReal_mono hsub).trans (prob_failed_le p hd ?_ ?_)
  · intro i hi j hj
    exact power_disjoint T x (Nat.add_lt_add_left hj (k+1))
  · intro i hi
    rw [measureReal_compl (measurable_of_dep (hd i hi)), probReal_univ]
    exact sub_le_sub_left (circuit_lower h c x (hs.trans (hu i hi).1)
      (by linarith [(hu i hi).2])) 1

/-! ## Finite revelation and averaging -/

/-- The event admits a completion after resampling the revealed sites.
All the unrevealed colors are those of the actual configuration. -/
def fresh (S : Finset T.V) (A : Event T) : Event T :=
  {ω | ∃ τ ∈ A, ∀ v ∉ S, ω v = τ v}

variable {S U : Finset T.V} {E A : Event T}

theorem fresh_dep (S : Finset T.V) (ha : DependsOnFinset A U) :
    DependsOnFinset (fresh S A) (U \ S) := by
  have imp (ω σ : T.V → Bool) (h : ∀ v ∈ U \ S, ω v = σ v) :
      ω ∈ fresh S A → σ ∈ fresh S A := by
    rintro ⟨τ, ht, he⟩
    refine ⟨fun v => if v ∈ S then τ v else σ v, (ha τ _ ?_).mp ht, ?_⟩
    · intro v hv
      by_cases hs : v ∈ S
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        exact (he v hs).symm.trans (h v (Finset.mem_sdiff.mpr ⟨hv, hs⟩))
    · intro v hv
      simp [hv]
  exact fun ω σ h => ⟨imp _ _ h, imp _ _ fun v hv => (h v hv).symm⟩

/-- Exact independence of the completion event from the trace. The original
event A may depend on arbitrarily many sites of S. -/
theorem fresh_indep (p : unitInterval) (he : DependsOnFinset E S) (ha : DependsOnFinset A U) :
    (T.percMeasure p).real (E ∩ (fresh S A)ᶜ) =
      (T.percMeasure p).real E * (T.percMeasure p).real (fresh S A)ᶜ :=
  percMeasure_inter_eq_mul_of_disjoint T p
    (Finset.disjoint_left.mpr (fun _ hv hw => (Finset.mem_sdiff.mp hw).2 hv)) he
    (fun ω σ h => not_congr (fresh_dep S ha ω σ h))

/-- A joint bound, including the case of a zero-probability prefix. -/
theorem fresh_failure_le (p : unitInterval) (he : DependsOnFinset E S)
    (ha : DependsOnFinset A U) :
    (T.percMeasure p).real (E ∩ (fresh S A)ᶜ) ≤
      (T.percMeasure p).real E * (T.percMeasure p).real Aᶜ := by
  rw [fresh_indep p he ha]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact measureReal_mono fun ω h ha' => h ⟨ω, ha', fun _ _ => rfl⟩

/-- The reveal set can vary with the trace. At a given step, only actual
traces contribute to the loss, with no factor counting candidate traces. -/
theorem average_failure {ι : Type*} [Fintype ι] (p : unitInterval) (E A : ι → Event T)
    (S : ι → Finset T.V) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (he : ∀ i, DependsOnFinset (E i) (S i))
    (ha : ∀ i, ∃ U, DependsOnFinset (A i) U)
    {q : ℝ} (hq : 0 ≤ q) (hb : ∀ i, (T.percMeasure p).real (A i)ᶜ ≤ q) :
    (T.percMeasure p).real (⋃ i, E i ∩ (fresh (S i) (A i))ᶜ) ≤ q := by
  let μ := T.percMeasure p
  let B := fun i => E i ∩ (fresh (S i) (A i))ᶜ
  have hsum : ∑ i, μ.real (E i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hd (fun i => measurable_of_dep (he i))]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  calc
    _ ≤ ∑ i, μ.real (B i) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        (measureReal_biUnion_finset_le (μ := μ) Finset.univ B)
    _ ≤ ∑ i, μ.real (E i) * q := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨U, hu⟩ := ha i
      exact (fresh_failure_le p (he i) hu).trans
        (mul_le_mul_of_nonneg_left (hb i) measureReal_nonneg)
    _ ≤ q := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hq hsum

/-! ## The five scale windows in Step 5b -/

def rad (η M d : ℝ) : ℝ := η^d * M

/-- n is a common lower bound on the number of scales in *each* window.
The extra 1 permits natural exponents in the powers of four. -/
structure Scales (s L η M : ℝ) (n : ℕ) : Prop where
  pos : 0 < η
  small : η < (2 : ℝ)^(-(48 : ℤ))
  size : max 1 (20*s) ≤ η*M
  cutoff : M ≤ L
  count : 8 * (4 : ℝ)^n * η^(1/32 : ℝ) ≤ 1

variable {η M : ℝ}

theorem Scales.lt_one (h : Scales s L η M n) : η < 1 := h.small.trans (by norm_num)

theorem Scales.M_pos (h : Scales s L η M n) : 0 < M := by
  have hu := (max_le_iff.mp h.size).1
  exact pos_of_mul_pos_right (by linarith : 0 < η*M) h.pos.le

theorem Scales.rad_mono (h : Scales s L η M n) {u v : ℝ} (hu : v ≤ u) :
    rad η M u ≤ rad η M v :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge h.pos h.lt_one.le hu) h.M_pos.le

theorem Scales.rad_pos (h : Scales s L η M n) (u : ℝ) : 0 < rad η M u :=
  mul_pos (Real.rpow_pos_of_pos h.pos _) h.M_pos

theorem Scales.rad_small (h : Scales s L η M n) {u : ℝ} (hu : 1/16 ≤ u) :
    rad η M u < M / 8 := by
  have h₀ := Real.rpow_lt_rpow h.pos.le h.small (by norm_num : (0 : ℝ) < 1/16)
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show ((-(48 : ℤ) : ℤ) : ℝ) * (1/16) = (-3 : ℤ) by norm_num,
    Real.rpow_intCast] at h₀
  refine (h.rad_mono hu).trans_lt ?_
  unfold rad
  have hh := mul_lt_mul_of_pos_right h₀ h.M_pos
  norm_num at hh
  linarith

/-- Uniform geometric loss in any of the five windows. -/
theorem Scales.band_failure (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (c : Bool) (x : ℂ) {u v k : ℝ} (hu : u ≤ 1) (hv : 1/16 ≤ v)
    (huv : v + 1/32 ≤ u) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    (T.percMeasure p).real (band T c x (k * rad η M u) (rad η M v))ᶜ ≤
      (1 - f 54 ^ 4)^n := by
  have hlo : η*M ≤ k * rad η M u := by
    have h₁ := h.rad_mono hu
    rw [rad, Real.rpow_one] at h₁
    exact h₁.trans (le_mul_of_one_le_left (h.rad_pos u).le hk)
  have hsize := max_le_iff.mp (h.size.trans hlo)
  refine prob_band_compl hR c x hsize.1 hsize.2 ?_ ?_
  · calc
      _ ≤ 2 * (4 : ℝ)^n * (4 * rad η M (v + 1/32)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hk' (h.rad_mono huv) (h.rad_pos u).le (by norm_num)) (by positivity)
      _ = (8 * (4 : ℝ)^n * η^(1/32 : ℝ)) * rad η M v := by
        unfold rad
        rw [Real.rpow_add h.pos]
        ring
      _ ≤ _ := mul_le_of_le_one_left (h.rad_pos v).le h.count
  · linarith [h.cutoff, h.rad_small hv, h.M_pos]

def corners (T : PeriodicTriangulation) (x : ℂ) (η M : ℝ) : Event T :=
  band T true x (rad η M (1/8)) (rad η M (3/32)) ∩
  band T false x (rad η M (3/32)) (rad η M (1/16))

/-- A single configuration with all three required circuits. -/
def triple (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (η M : ℝ) : Event T :=
  band T (!c) x (rad η M (1/2)) (rad η M (3/8)) ∩
  band T c x (rad η M (3/8)) (rad η M (1/4)) ∩
  band T c x (4 * rad η M 1) (rad η M (3/4))

private lemma fail_inter (p : unitInterval) (A B : Event T) :
    (T.percMeasure p).real (A ∩ B)ᶜ ≤
      (T.percMeasure p).real Aᶜ + (T.percMeasure p).real Bᶜ := by
  rw [Set.compl_inter]
  exact measureReal_union_le _ _

theorem prob_corners_compl (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (x : ℂ) :
    (T.percMeasure p).real (corners T x η M)ᶜ ≤ 2 * (1 - f 54 ^ 4)^n := by
  rw [two_mul]
  apply (fail_inter p _ _).trans
  apply add_le_add
  · simpa only [one_mul] using h.band_failure hR true x (k := 1) (u := 1/8) (v := 3/32)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  · simpa only [one_mul] using h.band_failure hR false x (k := 1) (u := 3/32) (v := 1/16)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)

theorem prob_triple_compl (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (c : Bool) (x : ℂ) :
    (T.percMeasure p).real (triple T c x η M)ᶜ ≤ 3 * (1 - f 54 ^ 4)^n := by
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  apply (fail_inter p _ _).trans
  apply add_le_add
  · apply (fail_inter p _ _).trans
    apply add_le_add
    · simpa only [one_mul] using h.band_failure hR (!c) x (k := 1) (u := 1/2) (v := 3/8)
        (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    · simpa only [one_mul] using h.band_failure hR c x (k := 1) (u := 3/8) (v := 1/4)
        (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  · exact h.band_failure hR c x (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl

/-- A triple can be tested on a finite set. -/
theorem triple_finite (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (η M : ℝ) :
    ∃ U, DependsOnFinset (triple T c x η M) U := by
  have both {A B : Event T} {U V : Finset T.V} (ha : DependsOnFinset A U)
      (hb : DependsOnFinset B V) : DependsOnFinset (A ∩ B) (U ∪ V) :=
    fun σ τ h => and_congr (ha _ _ (fun v hv => h v (Finset.mem_union_left _ hv)))
      (hb _ _ (fun v hv => h v (Finset.mem_union_right _ hv)))
  exact ⟨_, both (both band_dep band_dep) band_dep⟩

/-- The cost conditional on any fixed prefix, with that prefix probability
multiplied through. -/
theorem prob_prefix_failure (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : DependsOnFinset E S) (c : Bool) (x : ℂ) :
    (T.percMeasure p).real (E ∩ (fresh S (triple T c x η M))ᶜ) ≤
      (T.percMeasure p).real E * (3 * (1 - f 54 ^ 4)^n) := by
  obtain ⟨U, hu⟩ := triple_finite T c x η M
  exact (fresh_failure_le p he hu).trans
    (mul_le_mul_of_nonneg_left (prob_triple_compl h hR c x) measureReal_nonneg)

/-! ## Blocking full walks, with no planarity hypothesis on a trace -/

/-- A circuit blocks every wrong-color primal walk, even with repeated
vertices. Its near and far sites may occur anywhere on the walk. -/
theorem no_link {u v : T.V} (hc : ω ∈ AnnulusCircuitEvent T c x a b)
    (h : Annular.Link T ω (!c) u v) (hu : ‖T.pos u - x‖ < a)
    (hv : b ≤ ‖T.pos v - x‖) : False := by
  obtain ⟨cyc, hn, _, hcol, hit⟩ := Annular.circuit_contacts hc
  have hab : a < b := by
    have hy := (hcol cyc[0] (List.getElem_mem _)).2
    exact hy.1.trans_lt hy.2
  obtain ⟨w, hw⟩ := h
  have hp : 0 < w.support.length := List.length_pos_of_ne_nil w.support_ne_nil
  have h₀ : w.support[0] = u := by simp
  have h₁ : w.support[w.support.length - 1] = v := by
    have he := w.getLast_support
    rw [List.getLast_eq_getElem] at he
    exact he
  have hlen : 2 ≤ w.support.length := by
    by_contra! hlt
    have he : u = v := by simpa only [show w.support.length - 1 = 0 by omega, h₀] using h₁
    subst v
    linarith
  obtain ⟨z, hz, hz'⟩ := hit w.support hlen (isVertexWalk_of_walk w)
    (by rwa [h₀]) (by rwa [h₁])
  have he := (hcol z hz').1.symm.trans (hw z hz)
  cases c <;> contradiction

/-- For every monochromatic walk on sites outside S, one far site rules
out even one near site. No condition on intermediate positions. -/
def excludes (T : PeriodicTriangulation) (S : Finset T.V) (x : ℂ) (a b : ℝ) : Event T :=
  {ω | ∀ (l : List T.V) (d : Bool), IsVertexWalk T.G l → (∀ z ∈ l, ω z = d) →
    (∀ z ∈ l, z ∉ S) → ∀ v ∈ l, b ≤ ‖T.pos v - x‖ → ∀ u ∈ l, a ≤ ‖T.pos u - x‖}

private lemma pair_excludes {A B : Event T} {a' b' : ℝ}
    (hA : A ⊆ AnnulusCircuitEvent T c x a b')
    (hB : B ⊆ AnnulusCircuitEvent T (!c) x a' b)
    (ha : a ≤ a') (hb : b' ≤ b) :
    fresh S (A ∩ B) ⊆ excludes T S x a b := by
  rintro ω ⟨τ, ⟨h₁, h₂⟩, he⟩ l d hw hc hs v hv hv' u hu
  have hlink := Annular.link_of_list (ω := τ) hw
    (fun z hz => (he z (hs z hz)).symm.trans (hc z hz)) hu hv
  by_contra! hlt
  by_cases hd : d = c
  · subst d
    exact no_link (hB h₂) (by simpa using hlink) (hlt.trans_le ha) hv'
  · have he' : d = !c := by cases c <;> cases d <;> simp_all
    rw [he'] at hlink
    exact no_link (hA h₁) hlink hlt (hb.trans hv')

theorem corners_exclude (h : Scales s L η M n) :
    corners T x η M ⊆ excludes T ∅ x (1.1 * rad η M (1/8)) (0.9 * rad η M (1/16)) := by
  intro ω hω
  have h' : ω ∈ fresh ∅ (corners T x η M) := ⟨ω, hω, fun _ _ => rfl⟩
  exact pair_excludes (c := true) band_subset band_subset
    (by linarith [h.rad_mono (show (3/32 : ℝ) ≤ 1/8 by norm_num)])
    (by linarith [h.rad_mono (show (1/16 : ℝ) ≤ 3/32 by norm_num)]) h'

/-- The first two auxiliary circuits exclude *all* later monochromatic
walks on unrevealed sites, without extracting a left-hand crosscut. -/
theorem triple_excludes (h : Scales s L η M n) :
    fresh S (triple T c x η M) ⊆
      excludes T S x (1.1 * rad η M (1/2)) (0.9 * rad η M (1/4)) := by
  rintro ω ⟨τ, ⟨hτ, _⟩, he⟩
  have h' : ω ∈ fresh S (band T (!c) x (rad η M (1/2)) (rad η M (3/8)) ∩
      band T c x (rad η M (3/8)) (rad η M (1/4))) := ⟨τ, hτ, he⟩
  exact pair_excludes (c := !c) band_subset (by rw [Bool.not_not]; exact band_subset)
    (by linarith [h.rad_mono (show (3/8 : ℝ) ≤ 1/2 by norm_num)])
    (by linarith [h.rad_mono (show (1/4 : ℝ) ≤ 3/8 by norm_num)]) h'

/-- With four centers (the corners and feet), the loss is at most eight
times the one-color failure bound. -/
theorem prob_centers {ι : Type*} [Fintype ι] (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f) (Z : ι → ℂ) :
    (T.percMeasure p).real (⋂ i, corners T (Z i) η M)ᶜ ≤
      Fintype.card ι * (2 * (1 - f 54 ^ 4)^n) := by
  rw [Set.compl_iInter]
  exact prob_le_card_mul p _ (Set.Subset.refl _) (fun i => prob_corners_compl h hR (Z i))

/-! ## The actual buffered square and its four marked points -/

def box (z : ℂ) : ℝ := max |z.re| |z.im|

def mark (R : ℝ) (i : Bool × Bool) : ℂ :=
  ⟨if i.1 then R else -R, if i.2 then R else 0⟩

theorem box_mark {R : ℝ} (h : 0 ≤ R) (i : Bool × Bool) : box (mark R i) = R := by
  rcases i with ⟨b, d⟩
  cases b <;> cases d <;> simp [box, mark, abs_of_nonneg h, max_eq_left h]

theorem box_le (z y : ℂ) : box z ≤ box y + ‖z-y‖ := by
  apply max_le
  · have h := (abs_sub_abs_le_abs_sub z.re y.re).trans (Complex.abs_re_le_norm (z-y))
    have hu : |y.re| ≤ box y := le_max_left _ _
    linarith
  · have h := (abs_sub_abs_le_abs_sub z.im y.im).trans (Complex.abs_im_le_norm (z-y))
    have hu : |y.im| ≤ box y := le_max_right _ _
    linarith

variable {ε : ℝ}

def outer (T : PeriodicTriangulation) (ε M : ℝ) : ℝ := M - 4*T.dMax - ε

/-- An inner endpoint has an incident edge meeting the inner square boundary.
The witness may be in the interior of the edge. -/
def innerSite (T : PeriodicTriangulation) (ε M : ℝ) (u : T.V) : Prop :=
  ∃ v, T.G.Adj u v ∧ ∃ z ∈ closedSeg (T.pos u) (T.pos v), box z = M/2 + 4*T.dMax + ε

/-- Includes all marks and all outer endpoints with a neighbor outside. -/
def nearOuter (T : PeriodicTriangulation) (ε M : ℝ) (x : ℂ) : Prop :=
  outer T ε M - T.dMax ≤ box x ∧ box x ≤ M

theorem nearOuter_of_adj {u v : T.V} (hu : box (T.pos u) ≤ M)
    (hv : outer T ε M ≤ box (T.pos v)) (huv : T.G.Adj u v) :
    nearOuter T ε M (T.pos u) := by
  exact ⟨by linarith [box_le (T.pos v) (T.pos u), T.edge_dist_le_dMax huv.symm], hu⟩

/-- Only a small upper bound on the perturbation is used below. -/
theorem Scales.mesh (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f) :
    200 * T.dMax ≤ η*M ∧ 200 * T.dMax ≤ M := by
  have hd : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have h₁ : 200 * T.dMax ≤ η*M := by
    linarith [hR.1, (max_le_iff.mp h.size).2]
  exact ⟨h₁, h₁.trans (mul_le_of_le_one_left h.M_pos.le h.lt_one.le)⟩

theorem mark_near (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (i : Bool × Bool) :
    nearOuter T ε M (mark (outer T ε M) i) := by
  have ho : 0 ≤ outer T ε M := by
    unfold outer
    linarith [(h.mesh hR).2, T.dMax_pos, he.2]
  rw [nearOuter, box_mark ho]
  unfold outer
  constructor <;> linarith [T.dMax_pos, he.1]

theorem innerSite.far {u : T.V} (hu : innerSite T ε M u) (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f) (he : ε ≤ T.dMax)
    (hx : nearOuter T ε M x) :
    0.9 * rad η M (1/16) ≤ ‖T.pos u - x‖ := by
  obtain ⟨v, huv, z, hz, hz'⟩ := hu
  have hd := (edge_close huv hz).1
  have h₁ := box_le (T.pos u) z
  have h₂ := box_le x (T.pos u)
  rw [norm_sub_rev] at h₂
  unfold nearOuter outer at hx
  linarith [hx.1, h.rad_small le_rfl, (h.mesh hR).2, T.dMax_pos]

/-- The complete path may wander outside the buffered graph. A single
inner witness forces clearance from every marked point at *every* site. -/
theorem corner_clearance (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax)
    (hω : ω ∈ ⋂ i, corners T (mark (outer T ε M) i) η M)
    {l : List T.V} {u : T.V} (hw : IsVertexWalk T.G l) (hc : ∀ v ∈ l, ω v = c)
    (hu : u ∈ l) (hinner : innerSite T ε M u) (i : Bool × Bool) :
    ∀ v ∈ l, 1.1 * rad η M (1/8) ≤ ‖T.pos v - mark (outer T ε M) i‖ :=
  corners_exclude h (Set.mem_iInter.mp hω i) l c hw hc (by simp) u hu
    (hinner.far h hR he.2 (mark_near h hR he i))

/-- The failure event directly in terms of monochromatic full paths. -/
def cornerHit (T : PeriodicTriangulation) (ε η M : ℝ) : Event T :=
  {ω | ∃ (l : List T.V) (c : Bool), IsVertexWalk T.G l ∧ (∀ v ∈ l, ω v = c) ∧
    (∃ u ∈ l, innerSite T ε M u) ∧
    ∃ i v, v ∈ l ∧ ‖T.pos v - mark (outer T ε M) i‖ < 1.1 * rad η M (1/8)}

theorem prob_cornerHit (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) :
    (T.percMeasure p).real (cornerHit T ε η M) ≤ 8 * (1 - f 54 ^ 4)^n := by
  have hp := prob_centers h hR (mark (outer T ε M))
  rw [Fintype.card_prod, Fintype.card_bool] at hp
  push_cast at hp
  refine (measureReal_mono (s₂ := (⋂ i, corners T (mark (outer T ε M) i) η M)ᶜ)
    ?_).trans (by linarith)
  rintro ω ⟨l, c, hw, hc, ⟨u, hu, hi⟩, i, v, hv, hlt⟩ hω
  exact hlt.not_ge (corner_clearance h hR he hω hw hc hu hi i v hv)

/-! ## Averaging over finitely many prefix events at each step -/

/-- A test on a specified finite set of exposed sites. Different tests
may use different sets. No independence is imposed on the successive tests. -/
structure Trace (T : PeriodicTriangulation) where
  seen : Finset T.V
  test : (seen → Bool) → Prop
  site : T.V
  color : Bool

def Trace.event (t : Trace T) : Event T := {ω | t.test (t.seen.restrict ω)}

theorem Trace.dep (t : Trace T) : DependsOnFinset t.event t.seen := by
  intro ω σ h
  have he : t.seen.restrict ω = t.seen.restrict σ := funext fun v => h v v.property
  simp only [event, Set.mem_ofPred_eq, he]

def Trace.guarded (t : Trace T) (η M : ℝ) : Event T :=
  fresh t.seen (triple T t.color (T.pos t.site) η M)

/-- Separation of every later crossing lying in the unrevealed part.
The earlier trace need not have left the full annuli unrevealed. -/
theorem Trace.clearance (t : Trace T) (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f) (he : ε ≤ T.dMax)
    (ht : nearOuter T ε M (T.pos t.site)) (hg : ω ∈ t.guarded η M)
    {l : List T.V} {u : T.V} (hw : IsVertexWalk T.G l) (hc : ∀ v ∈ l, ω v = c)
    (hs : ∀ v ∈ l, v ∉ t.seen) (hu : u ∈ l) (hi : innerSite T ε M u) :
    ∀ v ∈ l, 1.1 * rad η M (1/2) ≤ ‖T.pos v - T.pos t.site‖ := by
  apply triple_excludes h hg l c hw hc hs u hu
  linarith [hi.far h hR he ht, h.rad_mono (show (1/16 : ℝ) ≤ 1/4 by norm_num)]

variable {ι : Type*} {m : ℕ}

/-- A failure at a fixed step, across all possible traces. -/
def missed (t : ι → Trace T) (η M : ℝ) : Event T :=
  ⋃ i, (t i).event ∩ ((t i).guarded η M)ᶜ

/-- The tail event is the separate crossing-number input of Step 5b.
There are m tested steps, e.g. m = M₀ - 1. -/
def good (tail : Event T) (t : Fin m → ι → Trace T) (ε η M : ℝ) : Event T :=
  tailᶜ ∩ (⋂ i, corners T (mark (outer T ε M) i) η M) ∩ (⋃ j, missed (t j) η M)ᶜ

theorem guarded_of_good {tail : Event T} {t : Fin m → ι → Trace T}
    (hg : ω ∈ good tail t ε η M) {j : Fin m} {i : ι} (he : ω ∈ (t j i).event) :
    ω ∈ (t j i).guarded η M := by
  by_contra h
  exact hg.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, he, h⟩⟩)

private lemma base_mem (hR : HasUniformEuclideanRSW T p s L f) :
    0 ≤ 1 - f 54^4 ∧ 1 - f 54^4 < 1 := by
  have ⟨hp, hu⟩ := hR.2.1 54 (by norm_num)
  exact ⟨sub_nonneg.mpr ((pow_le_pow_left₀ hp.le hu 4).trans (by norm_num)),
    sub_lt_self _ (pow_pos hp _)⟩

theorem prob_missed [Fintype ι] (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (t : ι → Trace T) (hd : Pairwise fun i j => Disjoint (t i).event (t j).event) :
    (T.percMeasure p).real (missed t η M) ≤ 3 * (1 - f 54 ^ 4)^n :=
  average_failure p (fun i => (t i).event)
    (fun i => triple T (t i).color (T.pos (t i).site) η M) (fun i => (t i).seen)
    hd (fun i => (t i).dep) (fun i => triple_finite _ _ _ _ _)
    (mul_nonneg (by norm_num) (pow_nonneg (base_mem hR).1 _))
    (fun i => prob_triple_compl h hR _ _)

/-- Only same-step exclusivity is needed. The prefactor is
independent of the number of possible traces and revealed sites. -/
theorem prob_good_compl [Fintype ι] (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (tail : Event T) (t : Fin m → ι → Trace T) (ε : ℝ)
    (hd : ∀ j, Pairwise fun i k => Disjoint (t j i).event (t j k).event) :
    (T.percMeasure p).real (good tail t ε η M)ᶜ ≤
      (T.percMeasure p).real tail + (3 * m + 8) * (1 - f 54 ^ 4)^n := by
  have hc := prob_centers h hR (mark (outer T ε M))
  rw [Fintype.card_prod, Fintype.card_bool] at hc
  push_cast at hc
  have hm := prob_le_card_mul p (fun j => missed (t j) η M) (Set.Subset.refl _)
    (fun j => prob_missed h hR (t j) (hd j))
  rw [Fintype.card_fin] at hm
  unfold good
  refine (fail_inter p _ _).trans ((add_le_add
    ((fail_inter p _ _).trans (add_le_add le_rfl hc)) le_rfl).trans ?_)
  rw [compl_compl, compl_compl]
  linarith

/-! ## Choosing the separation parameter -/

/-- One choice works simultaneously for all scales, centers, traces and
product parameters with the same RSW function and number of steps. -/
theorem choose_scales (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hf : 0 < f 54 ∧ f 54 ≤ 1/2) :
    ∃ (η : ℝ) (n : ℕ), 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      (∀ {s L M}, max 1 (20*s) ≤ η*M → M ≤ L → Scales s L η M n) ∧
      δ/4 + (3 * m + 8) * (1 - f 54 ^ 4)^n ≤ δ := by
  have hq : 1 - f 54^4 < 1 := sub_lt_self _ (pow_pos hf.1 _)
  have hp : 0 < (3 : ℝ)*m + 8 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0 < δ - δ/4 by linarith) hp) hq
  let K := 8 * (4 : ℝ)^n
  have hK : 0 < K := by unfold K; positivity
  let η := min ((2 : ℝ)^(-(49 : ℤ))) ((1/K)^(32 : ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hu : η < (2 : ℝ)^(-(48 : ℤ)) := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨η, n, hη, hu, fun {_ _ _} hs hL => ⟨hη, hu, hs, hL, ?_⟩, ?_⟩
  · have hh := Real.rpow_le_rpow hη.le (min_le_right _ _) (show (0 : ℝ) ≤ 1/32 by norm_num)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1/K),
      show (32 : ℝ) * (1/32) = 1 by norm_num, Real.rpow_one] at hh
    exact (mul_le_mul_of_nonneg_left hh hK.le).trans_eq (mul_one_div_cancel hK.ne')
  · linarith [(lt_div_iff₀ hp).mp hn]

/-- Discharge the numerical failure condition of an external separation
trial using only the tail budget as probabilistic input beyond RSW. -/
theorem exists_good [Fintype ι] (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hf : 0 < f 54 ∧ f 54 ≤ 1/2) :
    ∃ η : ℝ, 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      ∀ {p : unitInterval} {s L M : ℝ}, HasUniformEuclideanRSW T p s L f →
        max 1 (20*s) ≤ η*M → M ≤ L →
        ∀ (tail : Event T) (t : Fin m → ι → Trace T) (ε : ℝ),
          (∀ j, Pairwise fun i k => Disjoint (t j i).event (t j k).event) →
          (T.percMeasure p).real tail ≤ δ/4 →
          (T.percMeasure p).real (good tail t ε η M)ᶜ ≤ δ := by
  obtain ⟨η, n, he, hu, hs, hbound⟩ := choose_scales m hδ hf
  refine ⟨η, he, hu, ?_⟩
  intro p s L M hR hM hL tail t ε hd ht
  exact (prob_good_compl (hs hM hL) hR tail t ε hd).trans
    ((add_le_add_left ht _).trans hbound)

/-! ## Localization in the external trial window -/

def inside (T : PeriodicTriangulation) (M : ℝ) (v : T.V) : Prop :=
  M/2 + 2*T.dMax < box (T.pos v) ∧ box (T.pos v) < 9/8 * M

/-- The strict support requirement. -/
def Local (M : ℝ) (A : Event T) : Prop :=
  ∃ U, DependsOnFinset A U ∧ ∀ v ∈ U, inside T M v

theorem Local.compl (ha : Local M A) : Local M Aᶜ := by
  obtain ⟨U, hu, hs⟩ := ha
  exact ⟨U, fun ω σ he => not_congr (hu ω σ he), hs⟩

theorem Local.inter (ha : Local M A) (he : Local M E) : Local M (A ∩ E) := by
  obtain ⟨U, hu, hs⟩ := ha
  obtain ⟨V, hv, ht⟩ := he
  exact ⟨U ∪ V, fun ω σ h => and_congr (hu _ _ fun v h' => h v (Finset.mem_union_left _ h'))
    (hv _ _ fun v h' => h v (Finset.mem_union_right _ h')),
    fun v h => (Finset.mem_union.mp h).elim (hs v) (ht v)⟩

theorem Local.iUnion [Fintype ι] {B : ι → Event T} (h : ∀ i, Local M (B i)) :
    Local M (⋃ i, B i) := by
  choose V hd hs using h
  refine ⟨Finset.univ.biUnion V, ?_, ?_⟩
  · intro ω σ he
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => hd i _ _ (fun v hv =>
      he v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩))
  · intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact hs i v hi

theorem Local.iInter [Fintype ι] {B : ι → Event T} (h : ∀ i, Local M (B i)) :
    Local M (⋂ i, B i) := by
  simpa only [Set.compl_iUnion, compl_compl] using (Local.iUnion (fun i => (h i).compl)).compl

theorem Local.resample (ha : Local M A) (S : Finset T.V) : Local M (fresh S A) := by
  obtain ⟨U, hu, hs⟩ := ha
  exact ⟨_, fresh_dep S hu, fun v hv => hs v (Finset.mem_sdiff.mp hv).1⟩

theorem band_local (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ≤ T.dMax) (hx : nearOuter T ε M x) {u : ℝ} (hu : 1/16 ≤ u) :
    Local M (band T c x a (rad η M u)) := by
  refine ⟨_, band_dep, fun v hv => ?_⟩
  have hb : ‖T.pos v - x‖ < 0.9 * rad η M u := (Finset.mem_filter.mp hv).2.2
  have h₁ := box_le (T.pos v) x
  have h₂ := box_le x (T.pos v)
  rw [norm_sub_rev] at h₂
  unfold nearOuter outer at hx
  unfold inside
  constructor <;> linarith [hx.1, hx.2, h.rad_small hu, h.M_pos, (h.mesh hR).2, T.dMax_pos]

/-- Localization of all the circuit and resampling tests. The input about
the revealed sites is pointwise. Sites inside the buffered annulus satisfy it. -/
theorem good_local [Fintype ι] (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) {tail : Event T} {t : Fin m → ι → Trace T}
    (ht : Local M tail) (hs : ∀ j i v, v ∈ (t j i).seen → inside T M v)
    (hx : ∀ j i, nearOuter T ε M (T.pos (t j i).site)) :
    Local M (good tail t ε η M) := by
  unfold good
  refine (ht.compl.inter (Local.iInter ?_)).inter (Local.iUnion ?_).compl
  · intro i
    have hz := mark_near h hR he i
    exact (band_local h hR he.2 hz (by norm_num : (1/16 : ℝ) ≤ 3/32)).inter
      (band_local h hR he.2 hz le_rfl)
  · intro j
    unfold missed
    refine Local.iUnion fun i => ?_
    have hl : Local M (t j i).event := ⟨_, (t j i).dep, hs j i⟩
    refine hl.inter (Local.resample ?_ _).compl
    unfold triple
    have hz := hx j i
    exact ((band_local h hR he.2 hz (by norm_num : (1/16 : ℝ) ≤ 3/8)).inter
      (band_local h hR he.2 hz (by norm_num : (1/16 : ℝ) ≤ 1/4))).inter
      (band_local h hR he.2 hz (by norm_num : (1/16 : ℝ) ≤ 3/4))

/-- Produce the localized finite supports used by the outer pass. -/
theorem outer_supports {r : ℝ} {d : ℕ} {G : ℕ → Event T} {U : ℕ → Finset T.V}
    (hl : ∀ i < count d, Local (2 * outerRadius r d i) (G i))
    (hu : ∀ i < count d, ∀ v ∈ U i, box (T.pos v) ≤ 5/2 * outerRadius r d i) :
    ∃ S : ℕ → Finset T.V, Localized .outer (fun v => box (T.pos v)) r d S U ∧
      ∀ i < count d, DependsOnFinset (G i) (S i) := by
  have hex (i : ℕ) : ∃ S, i < count d → DependsOnFinset (G i) S ∧
      ∀ v ∈ S, inside T (2 * outerRadius r d i) v := by
    by_cases hi : i < count d
    · obtain ⟨S, hS⟩ := hl i hi
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => (hi h).elim⟩
  choose S hS using hex
  refine ⟨S, ?_, fun i hi => (hS i hi).1⟩
  intro i hi
  refine ⟨fun v hv => ?_, hu i hi⟩
  obtain ⟨h₁, h₂⟩ := (hS i hi).2 v hv
  constructor <;> linarith [T.dMax_pos]

/-! ## Critical specialization -/

/-- In particular, the narrow annuli have uniform critical circuit bounds with
no upper cutoff. The only global input is the standard LR hypothesis. -/
theorem critical_circuits (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T) :
    ∃ r₀ q : ℝ, 1 ≤ r₀ ∧ 0 < q ∧ q < 1 ∧
      (∀ (c : Bool) (x : ℂ) (r : ℝ), r₀ ≤ r →
        q ≤ T.critMeasure.real (AnnulusCircuitEvent T c x (1.1*r) (1.8*r))) ∧
      ∀ (c : Bool) (x : ℂ) (a b : ℝ) (n : ℕ), r₀ ≤ a → 2 * (4 : ℝ)^n * a ≤ b →
        T.critMeasure.real (band T c x a b)ᶜ ≤ (1-q)^n := by
  obtain ⟨s, f, _, hf, hR⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨hp, hu⟩ := hf 54 (by norm_num)
  refine ⟨max 1 (20*s), f 54^4, le_max_left _ _, pow_pos hp _,
    (pow_le_pow_left₀ hp.le hu _).trans_lt (by norm_num), ?_, ?_⟩
  · intro c x r hr
    exact circuit_lower (hR (2.7*r)) c x ((le_max_right _ _).trans hr) le_rfl
  · intro c x a b n ha hb
    exact prob_band_compl (hR (1.35*b)) c x (max_le_iff.mp ha).1
      (max_le_iff.mp ha).2 hb le_rfl

/-- Single choice of parameters for every critical trial. The conclusion
includes the direct corner estimate, the conditional bound (in joint
form), and the bound after averaging and including the tail. -/
theorem critical_trial (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ η q : ℝ, 1 ≤ r₀ ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧ 0 ≤ q ∧
      δ/4 + (3*m + 8)*q ≤ δ ∧
      ∀ {M ε : ℝ}, r₀ ≤ η*M → ε ∈ Set.Icc 0 T.dMax →
        T.critMeasure.real (cornerHit T ε η M) ≤ 8*q ∧
        (∀ (E : Event T) (S : Finset T.V), DependsOnFinset E S → ∀ c x,
          T.critMeasure.real (E ∩ (fresh S (triple T c x η M))ᶜ) ≤
            T.critMeasure.real E * (3*q)) ∧
        ∀ {ι : Type} [Fintype ι] (tail : Event T) (t : Fin m → ι → Trace T),
          (∀ j, Pairwise fun i k => Disjoint (t j i).event (t j k).event) →
          T.critMeasure.real tail ≤ δ/4 →
          T.critMeasure.real (good tail t ε η M)ᶜ ≤ δ := by
  obtain ⟨s, f, _, hf, hR⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨η, n, hη, hu, hs, hb⟩ := choose_scales m hδ (hf 54 (by norm_num))
  refine ⟨max 1 (20*s), η, (1-f 54^4)^n, le_max_left _ _, hη, hu,
    pow_nonneg (base_mem (hR 1)).1 _, hb, ?_⟩
  intro M ε hM he
  have h := hs hM (le_refl M)
  refine ⟨prob_cornerHit h (hR M) he, fun _ _ hd => prob_prefix_failure h (hR M) hd, ?_⟩
  intro ι inst tail t hd ht
  exact (prob_good_compl h (hR M) tail t ε hd).trans ((add_le_add_left ht _).trans hb)

/-! ## Explicit logarithmic trial count -/

/-- For sufficiently small η, rounding up costs at most a factor four in
the largest radius. The extra factor eight already accounts for the
innermost window and the half in the upper scale endpoints. -/
theorem logarithmic_scales (hη : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ)))
    (ht : 64 * (Real.log 8 + Real.log 4) ≤ Real.log (1/η))
    (hs : max 1 (20*s) ≤ η*M) (hL : M ≤ L) :
    ∃ n : ℕ, Real.log (1/η) / (64 * Real.log 4) ≤ n ∧ Scales s L η M n := by
  let y := Real.log (1/η) / (64 * Real.log 4)
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hd : 0 < 64 * Real.log 4 := by positivity
  have hy : 0 ≤ y := div_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8)]) hd.le
  refine ⟨⌊y⌋₊ + 1, ?_, hη, hu, hs, hL, ?_⟩
  · push_cast
    exact (Nat.lt_floor_add_one y).le
  · have hn := (le_div_iff₀ hd).mp (Nat.floor_le hy)
    rw [← Real.log_le_log_iff (by positivity) one_pos, Real.log_one,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_rpow hη]
    change (⌊y⌋₊ : ℝ) * (64 * Real.log 4) ≤ Real.log (1/η) at hn
    rw [one_div, Real.log_inv] at ht hn
    push_cast
    linarith

theorem prob_good_log [Fintype ι] (hR : HasUniformEuclideanRSW T p s L f)
    (hη : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ)))
    (ht : 64 * (Real.log 8 + Real.log 4) ≤ Real.log (1/η))
    (hs : max 1 (20*s) ≤ η*M) (hL : M ≤ L)
    (tail : Event T) (t : Fin m → ι → Trace T) (ε : ℝ)
    (hd : ∀ j, Pairwise fun i k => Disjoint (t j i).event (t j k).event) :
    (T.percMeasure p).real (good tail t ε η M)ᶜ ≤
      (T.percMeasure p).real tail + (3 * m + 8) *
        (1 - f 54 ^ 4) ^ (Real.log (1/η) / (64 * Real.log 4)) := by
  obtain ⟨n, hn, h⟩ := logarithmic_scales hη hu ht hs hL
  have ⟨hp, hq⟩ := hR.2.1 54 (by norm_num)
  have hbase : 0 < 1 - f 54 ^ 4 :=
    sub_pos.mpr ((pow_le_pow_left₀ hp.le hq 4).trans_lt (by norm_num))
  refine (prob_good_compl h hR tail t ε hd).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hbase (base_mem hR).2.le hn

/-! ## What the third circuit supplies on unrevealed sites

A radial ray through the exposed endpoint meets the circuit beyond the
enlarged outer square. Follow the circuit from there towards the exposed
walk and stop immediately before the first revealed site. The resulting
path is present in the original configuration. Identifying the point of
attachment with the selected crossing needs additional left/right geometry.
-/

private theorem box_mul (x : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    box ((u : ℂ)*x) = u * box x := by
  simp [box, Complex.mul_re, Complex.mul_im, abs_mul, abs_of_nonneg hu, mul_max_of_nonneg _ _ hu]

private theorem box_norm (x : ℂ) : box x ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * box x := by
  refine ⟨max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x), ?_⟩
  unfold box
  linarith [Complex.norm_le_abs_re_add_abs_im x, le_max_left |x.re| |x.im|,
    le_max_right |x.re| |x.im|]

private theorem circuit_outer_vertex {l : List T.V} (hn : 3 ≤ l.length)
    (hw : ∀ i : Fin l.length,
      T.G.Adj l[i.val] (l[(i.val+1)%l.length]'(Nat.mod_lt _ (by omega))))
    (hcol : ∀ v ∈ l, a ≤ ‖T.pos v - x‖)
    (hs : ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
      γ 0 ∈ openDisk x a → γ 1 ∉ openDisk x b →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin l.length, γ t ∈ closedSeg
        (T.pos l[i.val]) (T.pos (l[(i.val+1)%l.length]'(Nat.mod_lt _ (by omega)))))
    (ha : 0 < a) (hb : b ≤ box x) :
    ∃ v ∈ l, box x + a/2 - 2*T.dMax ≤ box (T.pos v) := by
  let γ := fun t : ℝ => x + (t : ℂ)*x
  have he (t : ℝ) (ht : 0 ≤ t) : ‖γ t - x‖ = t * ‖x‖ := by
    simp [γ, Real.norm_of_nonneg ht]
  obtain ⟨t, ht, i, hi⟩ := hs γ (by unfold γ; fun_prop)
    (by change ‖γ 0 - x‖ < a; rwa [he 0 le_rfl, zero_mul])
    (by
      change ¬ ‖γ 1 - x‖ < b
      rw [he 1 zero_le_one, one_mul]
      exact (hb.trans (box_norm x).1).not_gt)
  have hγ : box (γ t) = (1+t) * box x := by
    rw [show γ t = ((1+t : ℝ) : ℂ)*x by unfold γ; push_cast; ring,
      box_mul _ (by linarith [ht.1])]
  refine ⟨l[i.val], List.getElem_mem _, ?_⟩
  have h₁ := (edge_close (hw i) hi).1
  have h₂ := (close_radius x h₁).1
  have h₃ := box_le (γ t) (T.pos l[i.val])
  rw [hγ, norm_sub_rev] at h₃
  rw [he t ht.1] at h₂
  linarith [hcol l[i.val] (List.getElem_mem _), T.dMax_pos,
    mul_le_mul_of_nonneg_left (box_norm x).2 ht.1]

/-- Trim a walk before its first revealed vertex and simplify it. -/
private theorem to_seen {u v : T.V} (w : T.G.Walk u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ a ∈ S, ∃ b, T.G.Adj a b ∧ ∃ q : T.G.Walk u b, q.IsPath ∧
      ∀ z ∈ q.support, z ∈ w.support ∧ z ∉ S := by
  classical
  induction w with
  | nil => exact (hu hv).elim
  | @cons u w v h p ih =>
    by_cases hw : w ∈ S
    · refine ⟨w, hw, u, h.symm, .nil, by simp, ?_⟩
      intro z hz
      obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hz
      exact ⟨List.mem_cons_self, hu⟩
    obtain ⟨a, ha, b, hb, q, hq, hz⟩ := ih hw hv
    let q' := q.cons h
    refine ⟨a, ha, b, hb, q'.bypass, q'.bypass_isPath, ?_⟩
    intro z hz'
    rcases List.mem_cons.mp (q'.support_bypass_subset_support hz') with rfl | h'
    · exact ⟨List.mem_cons_self, hu⟩
    · exact ⟨List.mem_cons_of_mem _ (hz z h').1, (hz z h').2⟩

/-- A completion circuit must hit the revealed set when a revealed walk
joins its inner and outer regions. The colors assigned by the completion
on the revealed walk are immaterial. -/
private lemma meets_seen {l w : List T.V} {v u : T.V} (hn : 3 ≤ l.length)
    (hd : l.Nodup)
    (hw : ∀ i : Fin l.length,
      T.G.Adj l[i.val] (l[(i.val+1)%l.length]'(Nat.mod_lt _ (by omega))))
    (hcol : ∀ z ∈ l, ω z = c ∧ a ≤ ‖T.pos z - x‖ ∧ ‖T.pos z - x‖ < b)
    (hs : ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
      γ 0 ∈ openDisk x a → γ 1 ∉ openDisk x b →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin l.length, γ t ∈ closedSeg
        (T.pos l[i.val]) (T.pos (l[(i.val+1)%l.length]'(Nat.mod_lt _ (by omega)))))
    (hwalk : IsVertexWalk T.G w) (hseen : ∀ z ∈ w, z ∈ S)
    (hu : u ∈ w) (hv : v ∈ w) (hu' : ‖T.pos u - x‖ < a) (hv' : b ≤ ‖T.pos v - x‖) :
    ∃ z ∈ l, z ∈ S := by
  by_contra! hn'
  let σ := fun z => if z ∈ S then !c else ω z
  have hc : σ ∈ AnnulusCircuitEvent T c x a b := by
    refine ⟨l, hn, hd, hw, fun z hz => ⟨?_, (hcol z hz).2⟩, hs⟩
    simp [σ, hn' z hz, (hcol z hz).1]
  exact no_link hc (Annular.link_of_list hwalk
    (fun z hz => by simp [σ, hseen z hz]) hu hv) hu' hv'

private lemma arc_to_seen {w : List T.V} {u v : T.V} {R : ℝ}
    (ha : 0 < a) (hb : b ≤ box x) (hr : R < box x + a/2 - 2*T.dMax)
    (hω : ω ∈ fresh S (AnnulusCircuitEvent T c x a b))
    (hwalk : IsVertexWalk T.G w) (hseen : ∀ z ∈ w, z ∈ S)
    (hu : u ∈ w) (hv : v ∈ w) (hu' : ‖T.pos u - x‖ < a) (hv' : b ≤ ‖T.pos v - x‖)
    (hS : ∀ z ∈ S, box (T.pos z) ≤ R) :
    ∃ y, R < box (T.pos y) ∧ ∃ z ∈ S, ∃ d, T.G.Adj z d ∧
      ∃ q : T.G.Walk y d, q.IsPath ∧
        ∀ j ∈ q.support, j ∉ S ∧ ω j = c ∧ a ≤ ‖T.pos j - x‖ ∧ ‖T.pos j - x‖ < b := by
  classical
  obtain ⟨τ, ⟨l, hn, hd, hw, hcol, hs⟩, he⟩ := hω
  obtain ⟨y, hy, hy'⟩ := circuit_outer_vertex hn hw (fun z hz => (hcol z hz).2.1) hs ha hb
  obtain ⟨z, hz, hz'⟩ := meets_seen hn hd hw hcol hs hwalk hseen hu hv hu' hv'
  have hl : IsVertexWalk T.G l := by
    intro i hi
    simpa only [Nat.mod_eq_of_lt hi] using hw ⟨i, by omega⟩
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l (List.ne_nil_of_mem hy) hl
  have py : y ∈ p.support := hp.symm ▸ hy
  have pz : z ∈ p.support := hp.symm ▸ hz
  let k := (p.takeUntil y py).reverse.append (p.takeUntil z pz)
  have hk (j) (hj : j ∈ k.support) : j ∈ l := by
    rw [← hp]
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hj with h | h
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
      exact p.support_takeUntil_subset_support py h
    · exact p.support_takeUntil_subset_support pz h
  have ho := hr.trans_le hy'
  obtain ⟨i, hi, d, hadj, q, hq, hmem⟩ :=
    to_seen k (fun h => ho.not_ge (hS y h)) hz'
  refine ⟨y, ho, i, hi, d, hadj, q, hq, fun j hj => ?_⟩
  obtain ⟨hj', hj''⟩ := hmem j hj
  have hc := hcol j (hk j hj')
  exact ⟨hj'', (he j hj'').trans hc.1, hc.2⟩

/-- A simple original-color segment in the landing ball. It starts beyond
the enlarged square and ends next to a revealed site. This does not assert
that the revealed neighbor belongs to the selected crossing. -/
theorem Trace.exit_path (t : Trace T) (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f) (he : ε ≤ T.dMax)
    (ht : nearOuter T ε M (T.pos t.site)) (hg : ω ∈ t.guarded η M)
    (hs : ∀ z ∈ t.seen, box (T.pos z) ≤ M)
    {w : List T.V} {u : T.V} (hw : IsVertexWalk T.G w) (hseen : ∀ z ∈ w, z ∈ t.seen)
    (hend : t.site ∈ w) (hu : u ∈ w) (hi : innerSite T ε M u) :
    ∃ y, M + η*M < box (T.pos y) ∧ ∃ z ∈ t.seen, ∃ d, T.G.Adj z d ∧
      box (T.pos d) ≤ M + T.dMax ∧ ∃ q : T.G.Walk y d, q.IsPath ∧
        ∀ j ∈ q.support, j ∉ t.seen ∧ ω j = t.color ∧
          4.4 * η*M ≤ ‖T.pos j - T.pos t.site‖ ∧
          ‖T.pos j - T.pos t.site‖ < 0.9 * rad η M (3/4) ∧
          ∀ z' : ℂ, ‖z' - T.pos t.site‖ ≤ 6*T.dMax → ‖T.pos j - z'‖ < rad η M (3/4) := by
  have hh : ω ∈ fresh t.seen (AnnulusCircuitEvent T t.color (T.pos t.site)
      (1.1 * (4 * rad η M 1)) (0.9 * rad η M (3/4))) := by
    obtain ⟨τ, hτ, he⟩ := hg
    exact ⟨τ, band_subset hτ.2, he⟩
  rw [show rad η M 1 = η*M by rw [rad, Real.rpow_one]] at hh
  have ⟨hd, hd'⟩ := h.mesh hR
  have hn := ht.1
  unfold outer at hn
  have ha : 0 < 1.1 * (4 * (η*M)) := by linarith [T.dMax_pos]
  have hb : 0.9 * rad η M (3/4) ≤ box (T.pos t.site) := by
    linarith [h.rad_small (show (1/16 : ℝ) ≤ 3/4 by norm_num), T.dMax_pos]
  have hr : M + η*M < box (T.pos t.site) + 1.1 * (4 * (η*M))/2 - 2*T.dMax := by
    linarith [T.dMax_pos]
  have hf := hi.far h hR he ht
  have hf' : 0.9 * rad η M (3/4) ≤ ‖T.pos u - T.pos t.site‖ := by
    linarith [h.rad_mono (show (1/16 : ℝ) ≤ 3/4 by norm_num)]
  obtain ⟨y, hy, z, hz, d, hadj, q, hq, hmem⟩ :=
    arc_to_seen ha hb hr hh hw hseen hend hu (by simpa using ha) hf'
      (fun z hz => by linarith [hs z hz, T.dMax_pos])
  refine ⟨y, hy, z, hz, d, hadj, ?_, q, hq, ?_⟩
  · linarith [hs z hz, box_le (T.pos d) (T.pos z), T.edge_dist_le_dMax hadj.symm]
  · intro j hj
    obtain ⟨hj₁, hj₂, hj₃, hj₄⟩ := hmem j hj
    refine ⟨hj₁, hj₂, by linarith, hj₄, fun z' hz' => ?_⟩
    have h₁ := (close_radius (T.pos j) hz').1
    rw [norm_sub_rev z', norm_sub_rev (T.pos t.site)] at h₁
    have h₂ := h.rad_mono (show (3/4 : ℝ) ≤ 1 by norm_num)
    rw [show rad η M 1 = η*M by rw [rad, Real.rpow_one]] at h₂
    linarith [T.dMax_pos]

end

end PercolationRSW.GuardAnnuli
