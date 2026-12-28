-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LooseCover
public import PercolationRSW.HalfPlanePacking
public import PercolationRSW.SphericalCompletion

@[expose] public section

/-!
# The flat part of the pivotal box obstruction

We work in the coordinates of the original triangulation. The half-planes
in the cover are true lattice translates of half-planes through the origin.
The extra lattice scale can be absorbed in the threshold for r.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.Garban.Grid.Flat

open PeriodicTriangulation SimpleGraph PercolationRSW.Garban.Grid.Frame
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {D U K L B : Finset T.V} {ω : T.V → Bool}
  {x y : ℂ} {r R δ d h a b φ : ℝ} {v : T.V} {c : Bool}

/-- Pull back a disjoint family along the inverse period shift.
Only the actual lattice translations of T are used. -/
theorem loose_of_unordered (s : Side)
    (h : ω ∈ unorderedArmEvent T {z | z - s.anchor T ∈ rotHalfPlane s.φ}
      (sideWord c) (s.anchor T) a b) :
    ω ∈ s.loose T c a b := by
  have he : s.anchor T + HalfPlanePacking.latticeVector T (-s.shift) = s.base := by
    simp [Side.anchor,HalfPlanePacking.latticeVector]; ring
  have hu : {z | z - s.base ∈ rotHalfPlane s.φ} = rotHalfPlane s.φ := by
    ext z
    simp only [rotHalfPlane, Set.mem_ofPred_eq, Side.base, mul_sub,
      HalfPlanePacking.undo_rotation, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hi : shiftConfig T (-s.shift) (shiftConfig T s.shift ω) = ω := by
    funext v
    simp only [shiftConfig, T.shiftV_add_neg_cancel]
  obtain ⟨l,hl,hd⟩ := h
  refine ⟨fun i => (l i).map (T.shiftV (-s.shift)), ?_, ?_⟩
  · intro i
    have ha := hl i
    rw [← hi] at ha
    have hb := HalfPlanePacking.shift_local_arm (-s.shift) ha
    rwa [he,hu] at hb
  · intro i j hij v hv hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw',he⟩ := List.mem_map.mp hw
    obtain rfl := (T.shiftV_bijective (-s.shift)).injective he
    exact hd i j hij _ hu hw'

/-! ## A finite net of half-planes -/

/-- In these coordinates the exterior is up. -/
def angle : Fin 4 → ℝ := ![0, -(Real.pi / 2), Real.pi, Real.pi / 2]

def turn (i : Fin 4) (z : ℂ) := Complex.exp (-(angle i * Complex.I)) * z

def place (i : Fin 4) (z : ℂ) : ℂ := ![z, -Complex.I * z, -z, Complex.I * z] i

private lemma turns (z : ℂ) :
    turn 0 z = z ∧ turn 1 z = Complex.I * z ∧ turn 2 z = -z ∧
      turn 3 z = -Complex.I * z := by
  have h₁ : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  have h₂ : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]
    simp
  simp [turn, angle, Complex.exp_neg, h₁, h₂]

lemma turn_sub (i : Fin 4) (z w : ℂ) : turn i (z - w) = turn i z - turn i w :=
  mul_sub _ _ _

lemma turn_norm (i : Fin 4) (z : ℂ) : ‖turn i z‖ = ‖z‖ := by
  simp [turn, Complex.norm_exp]

lemma turn_place (i : Fin 4) (z : ℂ) : turn i (place i z) = z := by
  fin_cases i
  · exact (turns z).1
  · change turn 1 (-Complex.I * z) = z
    rw [(turns _).2.1, ← mul_assoc]; simp
  · change turn 2 (-z) = z
    rw [(turns _).2.2.1, neg_neg]
  · change turn 3 (Complex.I * z) = z
    rw [(turns _).2.2.2, ← mul_assoc]; simp

lemma turn_radius (i : Fin 4) (z : ℂ) : radius (turn i z) = radius z := by
  fin_cases i
  · exact congrArg radius (turns z).1
  · exact (congrArg radius (turns z).2.1).trans (by simp [radius, max_comm])
  · exact (congrArg radius (turns z).2.2.1).trans (by simp [radius])
  · exact (congrArg radius (turns z).2.2.2).trans (by simp [radius, max_comm])

lemma top (z : ℂ) : ∃ i, (turn i z).im = radius z := by
  unfold radius
  rcases le_total |z.re| |z.im| with h | h
  · rw [max_eq_right h]
    rcases le_total 0 z.im with h' | h'
    · exact ⟨0, by rw [(turns _).1, abs_of_nonneg h']⟩
    · exact ⟨2, by rw [(turns _).2.2.1, Complex.neg_im, abs_of_nonpos h']⟩
  · rw [max_eq_left h]
    rcases le_total 0 z.re with h' | h'
    · exact ⟨1, by rw [(turns _).2.1, Complex.I_mul_im, abs_of_nonneg h']⟩
    · exact ⟨3, by rw [(turns _).2.2.2, neg_mul, Complex.neg_im, Complex.I_mul_im,
        abs_of_nonpos h']⟩

def corner (x : ℂ) (h : ℝ) (i : Fin 4) := x + place i ⟨h, h⟩

lemma corner_norm (x : ℂ) (hh : 0 ≤ h) (i : Fin 4) :
    ‖corner x h i - x‖ ≤ 2 * h := by
  rw [corner, add_sub_cancel_left, ← turn_norm i, turn_place]
  simpa [radius, abs_of_nonneg hh] using norm_le (⟨h,h⟩ : ℂ)

lemma corners (x : ℂ) (h : ℝ) (i : Fin 4) :
    ∃ j, turn i (corner x h j - x) = ⟨-h,h⟩ := by
  have he : place i ⟨-h,h⟩ = place (i + 3) ⟨h,h⟩ := by
    fin_cases i <;> apply Complex.ext <;> norm_num [place]
  exact ⟨i + 3, by rw [corner, add_sub_cancel_left, ← he, turn_place]⟩

/-- Sufficient clearance both for a gate inside the core and for the last
edge of an arm leaving the local ball. -/
structure Patch (T : PeriodicTriangulation) (x y : ℂ) (φ h a b : ℝ) (v : T.V) : Prop where
  near : ‖T.pos v - y‖ ≤ a - 4 * T.dMax
  deep : radius (y - x) + 3 * T.dMax ≤ h
  away : b + 4 * T.dMax < ‖y - x‖
  width : a + 4 * T.dMax < b
  thick : ∀ z : ℂ, h - T.dMax ≤ radius (z - x) → ‖z - y‖ ≤ b + T.dMax →
    2 * T.dMax ≤ (Complex.exp (-(φ * Complex.I)) * (z - y)).im

lemma Patch.half (g : Patch T x y φ h a b v) (z : ℂ)
    (hz : h - T.dMax ≤ radius (z - x)) (hd : ‖z - y‖ ≤ b + T.dMax) :
    z - y ∈ rotHalfPlane φ := lt_of_lt_of_le (by linarith [T.dMax_pos]) (g.thick z hz hd)

/-- The one-dimensional net includes the left endpoint. -/
def count (h d : ℝ) := ⌊(2 * h) / d⌋₊ + 1

def tick (h d : ℝ) (k : Fin (count h d)) := -h + k.val * d

lemma tick_mem (hh : 0 ≤ h) (hd : 0 < d) (k : Fin (count h d)) :
    |tick h d k| ≤ h := by
  have hk : k.val ≤ ⌊(2 * h) / d⌋₊ := Nat.le_of_lt_succ k.isLt
  have hk' : (k.val : ℝ) ≤ (2 * h) / d :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  rw [tick, abs_le]
  constructor <;> linarith [(le_div_iff₀ hd).mp hk', show 0 ≤ (k.val : ℝ) * d by positivity]

lemma tick_near (hd : 0 < d) {t : ℝ} (ht : |t| ≤ h) :
    ∃ k, |t - tick h d k| ≤ d := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hk := Nat.floor_mono (div_le_div_of_nonneg_right (show t + h ≤ 2 * h by linarith) hd.le)
  refine ⟨⟨⌊(t+h)/d⌋₊, Nat.lt_succ_of_le hk⟩, ?_⟩
  simp only [tick, abs_le]
  have h₁ := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ (t+h)/d from
    div_nonneg (by linarith) hd.le))
  have h₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((t+h)/d))
  constructor <;> linarith

lemma count_bound (hh : 0 ≤ h) (hr : 0 < r) (hδ : 0 < δ) (he : 2 * h + δ * r ≤ r) :
    ((4 * count h (δ * r) : ℕ) : ℝ) * δ ≤ 4 := by
  have hd := mul_pos hδ hr
  have hn := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ 2*h/(δ*r) by positivity))
  apply le_of_mul_le_mul_right _ hr
  simp only [count, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  linarith

/-- Choose a period near a point one quarter mesh step inside the square.
The base coordinate t can then be taken equal to zero. -/
def sample (T : PeriodicTriangulation) (x : ℂ) (h d : ℝ) (i : Fin 4)
    (k : Fin (count h d)) : Side :=
  ⟨(exists_lattice_approx T (x + place i ⟨tick h d k, h - d / 4⟩)).choose, angle i, 0⟩

lemma sample_spec (T : PeriodicTriangulation) (x : ℂ) (h d : ℝ) (i : Fin 4)
    (k : Fin (count h d)) :
    ‖turn i ((sample T x h d i k).anchor T - x) - ⟨tick h d k, h - d / 4⟩‖ ≤ T.dLambda := by
  rw [← turn_place i (⟨tick h d k, h - d / 4⟩ : ℂ), ← turn_sub, turn_norm, sub_sub]
  simpa [sample, Side.anchor, Side.base] using
    (exists_lattice_approx T (x + place i ⟨tick h d k, h - d / 4⟩)).choose_spec

lemma sample_bound (x : ℂ) (hd : 0 < d) (hh : d ≤ h)
    (hm : 20 * (T.dMax + T.dLambda) ≤ d) (i : Fin 4) (k : Fin (count h d)) :
    ‖(sample T x h d i k).anchor T - x‖ ≤ 2 * h + d := by
  let t := tick h d k
  have hb : ‖(⟨t, h - d / 4⟩ : ℂ)‖ ≤ 2 * h := by
    apply (norm_le _).trans
    have ht : |t| ≤ h := tick_mem (hd.le.trans hh) hd k
    exact mul_le_mul_of_nonneg_left
      (max_le ht (show |h - d / 4| ≤ h from abs_le.mpr ⟨by linarith, by linarith⟩))
      (by norm_num)
  rw [← turn_norm i]
  have hs := sample_spec T x h d i k
  have H := norm_sub_norm_le (turn i ((sample T x h d i k).anchor T - x))
    (⟨t,h - d / 4⟩ : ℂ)
  linarith [H.trans hs, T.dMax_nonneg]

private lemma coord_dist {z w : ℂ} {s : ℝ} (h : ‖z - w‖ ≤ s) :
    |z.re - w.re| ≤ s ∧ |z.im - w.im| ≤ s :=
  ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

/-- Both ends of the top side are far, so the tangential coordinate
is far from both ends too. This uses L¹ only as an upper bound. -/
lemma tangent_clear {p : ℂ} (i : Fin 4) (htop : (turn i (p - x)).im = radius (p - x)) (hm : 20 * T.dMax ≤ d)
    (hb : 4 * d ≤ b) (hl : h + d / 2 < (turn i (p - x)).im)
    (hu : (turn i (p - x)).im ≤ h + d / 2 + T.dMax)
    (hflat : ∀ k, 2 * b < ‖p - corner x h k‖) :
    |(turn i (p - x)).re| + b + 3 * d ≤ h := by
  let w := turn i (p - x)
  have hw : |w.re| ≤ w.im → |w.re| + b + 3 * d ≤ h := by
    intro hw'
    have far (t : ℝ) (j : Fin 4) (he : turn i (corner x h j - x) = ⟨t,h⟩) :
        2 * b < |w.re - t| + |w.im - h| := by
      have hf := hflat j
      rw [← sub_sub_sub_cancel_right p (corner x h j) x, ← turn_norm i, turn_sub, he] at hf
      exact hf.trans_le (Complex.norm_le_abs_re_add_abs_im _)
    obtain ⟨j, hj⟩ := corners x h i
    have f₁ := far h i (by rw [corner, add_sub_cancel_left, turn_place])
    have f₂ := far (-h) j hj
    change h + d / 2 < w.im at hl
    change w.im ≤ _ at hu
    obtain ⟨hle, hge⟩ := abs_le.mp hw'
    have hd := T.dMax_nonneg
    rw [abs_of_nonneg (show 0 ≤ w.im - h by linarith)] at f₁ f₂
    have h₁ := lt_abs.mp (show 2 * b - (w.im - h) < |w.re - h| by linarith)
    have h₂ := lt_abs.mp (show 2 * b - (w.im - h) < |w.re - -h| by linarith)
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le]
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> constructor <;> linarith
  apply hw
  rw [htop, ← turn_radius i (p - x)]
  exact le_max_left _ _

lemma patch_of_coords (i : Fin 4) (hb : 4 * d ≤ b)
    (hh : 3 * b ≤ h) (hm : 20 * (T.dMax + T.dLambda) ≤ d)
    (ht : |(turn i (T.pos v - x)).re| + b + 3 * d ≤ h)
    (hl : h + d / 2 < (turn i (T.pos v - x)).im)
    (hu : (turn i (T.pos v - x)).im ≤ h + d / 2 + T.dMax)
    {k : Fin (count h d)} (hk : |(turn i (T.pos v - x)).re - tick h d k| ≤ d) :
    Patch T x ((sample T x h d i k).anchor T) (angle i) h (3*d) b v := by
  let y := (sample T x h d i k).anchor T
  let p := turn i (T.pos v - x)
  let w := turn i (y - x)
  change |p.re| + b + 3*d ≤ h at ht
  change h + d / 2 < p.im at hl
  change p.im ≤ _ at hu
  change |p.re - tick h d k| ≤ d at hk
  have e := coord_dist (sample_spec T x h d i k)
  change |w.re - tick h d k| ≤ T.dLambda ∧ |w.im - (h - d/4)| ≤ T.dLambda at e
  obtain ⟨ew₁, ew₂⟩ := abs_le.mp e.1
  obtain ⟨ew₃, ew₄⟩ := abs_le.mp e.2
  obtain ⟨et₁, et₂⟩ := abs_le.mp hk
  obtain ⟨ep₁, ep₂⟩ := abs_le.mp (show |p.re| ≤ h - 3*d - b by linarith)
  have hM := T.dMax_nonneg
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have h₁ : |w.re| ≤ h - b - d := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |w.im| ≤ h - 3*T.dMax := abs_le.mpr ⟨by linarith, by linarith⟩
  change Patch T x y (angle i) h (3*d) b v
  constructor
  · rw [← sub_sub_sub_cancel_right (T.pos v) y x, ← turn_norm i, turn_sub]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have er : |p.re - w.re| ≤ d + T.dLambda := abs_le.mpr ⟨by linarith, by linarith⟩
    have ei : |p.im - w.im| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (add_le_add er ei).trans (by linarith)
  · rw [← turn_radius i, ← le_sub_iff_add_le]
    exact max_le (h₁.trans (by linarith)) h₂
  · rw [← turn_norm i]
    exact lt_of_lt_of_le (show b + 4*T.dMax < w.im by linarith)
      ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  · linarith
  · intro z hz hz'
    rw [← turn_radius i] at hz
    rw [← sub_sub_sub_cancel_right z y x, ← turn_norm i, turn_sub] at hz'
    let q := turn i (z - x)
    change h - T.dMax ≤ max |q.re| |q.im| at hz
    change ‖q - w‖ ≤ _ at hz'
    obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
    obtain ⟨e₁, e₂⟩ := abs_le.mp (coord_dist hz').1
    obtain ⟨e₃, e₄⟩ := abs_le.mp (coord_dist hz').2
    change 2 * T.dMax ≤ (turn i (z - y)).im
    rw [← sub_sub_sub_cancel_right z y x, turn_sub, Complex.sub_im]
    change 2 * T.dMax ≤ q.im - w.im
    rcases le_max_iff.mp hz with hz|hz <;> rcases le_abs.mp hz with hz|hz <;> linarith

/-- At most four times the reciprocal thickness. All sites in the range
of a side test that lie at most one edge inside the core remain strictly
in its open half-plane. -/
theorem net (T : PeriodicTriangulation) (x : ℂ) (hr : 0 < r) (hδ : 0 < δ)
    (he : 2*h + δ*r ≤ r) (hb : 4 * (δ*r) ≤ b) (hh : 3*b ≤ h)
    (hm : 20 * (T.dMax + T.dLambda) ≤ δ*r) :
    ∃ (m : ℕ) (s : Fin m → Side), (m : ℝ) * δ ≤ 4 ∧
      (∀ k, ‖(s k).anchor T - x‖ ≤ r) ∧
      ∀ v : T.V, h + δ*r/2 < radius (T.pos v - x) →
        radius (T.pos v - x) ≤ h + δ*r/2 + T.dMax →
        (∀ k, 2*b < ‖T.pos v - corner x h k‖) →
        ∃ k, Patch T x ((s k).anchor T) (s k).φ h (3*(δ*r)) b v := by
  let e : Fin 4 × Fin (count h (δ*r)) ≃ Fin (4 * count h (δ*r)) := finProdFinEquiv
  have hd := mul_pos hδ hr
  refine ⟨_, fun k => sample T x h (δ*r) (e.symm k).1 (e.symm k).2,
    count_bound (by linarith) hr hδ he, fun k =>
      (sample_bound _ hd (by linarith) hm _ _).trans he, ?_⟩
  intro v hv₁ hv₂ hflat
  obtain ⟨i, hi⟩ := top (T.pos v - x)
  rw [← hi] at hv₁ hv₂
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have ht := tangent_clear i hi (by linarith) hb hv₁ hv₂ hflat
  obtain ⟨k, hk⟩ := tick_near hd (show |(turn i (T.pos v - x)).re| ≤ h by linarith)
  refine ⟨e (i, k), ?_⟩
  simp only [e.symm_apply_apply]
  exact patch_of_coords i hb hh hm ht hv₁ hv₂ hk

/-! ## Separating the cluster from a deep face

We use the outside vertex boundary of the cluster. Sum the winding
increments around all triangles incident with the cluster. Interior edges
cancel. If every simple boundary circuit had equal winding at two probes,
the difference of increments would be a gradient there. Subtracting this
gradient makes the entire boundary sum vanish, contrary to the face sums.
-/

section Potential

variable {V : Type} {G : SimpleGraph V} {u w : V} {P : V → Prop} {f : V → V → ℝ}

/-- Line integral along a graph walk. -/
def integral (f : V → V → ℝ) (p : G.Walk u w) : ℝ :=
  (p.darts.map fun e => f e.fst e.snd).sum

lemma integral_append {z : V} (f : V → V → ℝ) (p : G.Walk u w) (q : G.Walk w z) :
    integral f (p.append q) = integral f p + integral f q := by
  simp [integral]

lemma integral_cons {z : V} (f : V → V → ℝ) (e : G.Adj u w) (p : G.Walk w z) :
    integral f (Walk.cons e p) = f u w + integral f p := by
  simp [integral]

/-- Any nonzero integral on a closed walk has one with simple tail.
A two-edge backtrack is allowed here. -/
lemma simple_tail (h : ∃ u, ∃ p : G.Walk u u, (∀ z ∈ p.support, P z) ∧ integral f p ≠ 0) :
    ∃ (u w : V) (_ : G.Adj u w) (p : G.Walk w u), p.IsPath ∧
      (∀ z ∈ p.support, P z) ∧ f u w + integral f p ≠ 0 := by
  let bad (n : ℕ) := ∃ u, ∃ p : G.Walk u u, p.length = n ∧
    (∀ z ∈ p.support, P z) ∧ integral f p ≠ 0
  have hex : ∃ n, bad n := by
    obtain ⟨u,p,hp,hi⟩ := h
    exact ⟨_, u, p, rfl, hp, hi⟩
  obtain ⟨u,p,hp,hP,hi⟩ := Nat.find_spec hex
  cases p with
  | nil => simp [integral] at hi
  | @cons u w _ e p =>
    rw [integral_cons] at hi
    have hsub : ∀ z ∈ p.support, P z := fun z hz => hP z (by simp [hz])
    refine ⟨u,w,e,p,?_,hsub,hi⟩
    apply Walk.isPath_iff_isSubwalk_imp_nil.mpr
    rintro z q ⟨l,r,rfl⟩
    by_contra hq
    have hq' := Walk.not_nil_iff_lt_length.mp hq
    simp only [Walk.length_cons, Walk.length_append] at hp
    simp only [Walk.mem_support_append_iff] at hsub
    have hzero : integral f q = 0 := by
      by_contra hn
      exact Nat.find_min hex (show q.length < Nat.find hex by omega)
        ⟨z, q, rfl, fun t ht => hsub t (.inl (.inr ht)), hn⟩
    apply Nat.find_min hex (show (Walk.cons e (l.append r)).length < Nat.find hex by
      simp only [Walk.length_cons, Walk.length_append]; omega)
    refine ⟨u, _, rfl, ?_, ?_⟩
    · intro t ht
      simp only [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at ht
      rcases ht with rfl | ht | ht
      · exact hP _ (by simp)
      · exact hsub _ (.inl (.inl ht))
      · exact hsub _ (.inr ht)
    · simpa only [integral_cons, integral_append, hzero, add_zero] using hi

def sources (G : SimpleGraph V) (P : V → Prop) (v : V) : Set V :=
  {z | ∃ p : G.Walk z v, ∀ t ∈ p.support, P t}

private lemma sources_step (e : G.Adj u w) (hw : P w) :
    sources G P u ⊆ sources G P w := by
  rintro z ⟨p,hp⟩
  refine ⟨p.concat e, ?_⟩
  simpa [Walk.support_concat, or_imp, forall_and] using And.intro hp hw

/-- If all loop integrals vanish, integrate from a common source in each
component. No antisymmetry is needed for this implication. -/
lemma potential (hz : ∀ u, ∀ p : G.Walk u u, (∀ z ∈ p.support, P z) → integral f p = 0) :
    ∃ F : V → ℝ, ∀ u w, G.Adj u w → P u → P w → f u w = F w - F u := by
  have ne (z : V) (h : P z) : (sources G P z).Nonempty :=
    ⟨z, Walk.nil, by simpa⟩
  let base (z : V) (h : P z) := (ne z h).some
  have path (z : V) (h : P z) :
      ∃ p : G.Walk (base z h) z, ∀ t ∈ p.support, P t := (ne z h).some_mem
  let F (z : V) := if h : P z then integral f (path z h).choose else 0
  refine ⟨F, ?_⟩
  intro z t e hz' ht
  have he : sources G P z = sources G P t :=
    Set.Subset.antisymm (sources_step e ht) (sources_step e.symm hz')
  have hb : base z hz' = base t ht := by unfold base; congr 1
  let p := (path z hz').choose
  let q := (path t ht).choose
  let q' := q.reverse.copy rfl hb.symm
  have hq : ∀ s ∈ q'.support, P s := by
    simpa [q', q] using (path t ht).choose_spec
  let p' := (p.concat e)
  have hp : ∀ s ∈ p'.support, P s := by
    simpa [p', p, Walk.support_concat, or_imp, forall_and] using
      And.intro (path z hz').choose_spec ht
  have h₁ := hz _ (p'.append q') (fun s hs =>
    (Walk.mem_support_append_iff _ _ |>.mp hs).elim (hp s) (hq s))
  have h₂ := hz _ (q.append (q'.copy rfl hb)) (by
    intro s hs
    rw [Walk.mem_support_append_iff, Walk.support_copy] at hs
    exact hs.elim ((path t ht).choose_spec s) (hq s))
  simp only [p', integral, Walk.darts_append, Walk.darts_concat, List.map_append,
    List.concat_eq_append, List.map_singleton, List.sum_append, List.sum_singleton,
    Walk.darts_copy, p, q] at h₁ h₂
  simp only [F, dite_eq_left hz', dite_eq_left ht, integral]
  linarith

end Potential

def inc (T : PeriodicTriangulation) (z : ℂ) (u w : T.V) :=
  Complex.arg ((T.pos w - z) / (T.pos u - z))

lemma bary_open (T : PeriodicTriangulation) (t : T.F) :
    T.barycenter t ∈ openTriangle (T.triPos t) := by
  refine ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [barycenter, triBarycenter]; push_cast; ring

lemma inc_rev (t : T.F) {u w : T.V} (e : T.G.Adj u w) :
    inc T (T.barycenter t) w u = -inc T (T.barycenter t) u w := by
  have hh := div_sub_mem_slitPlane_of_not_mem_closedSeg
    (Set.disjoint_left.mp (T.openTriangle_disjoint_closedSeg t e) (bary_open T t))
  unfold inc
  rw [← inv_div, Complex.arg_inv, ite_eq_right]
  intro h
  rw [Complex.arg_eq_pi_iff] at h
  rcases Complex.mem_slitPlane_iff.mp hh with h'|h'
  · linarith [h.1]
  · exact h' h.2

lemma walk_winding {u w : T.V} (e : T.G.Adj u w) (p : T.G.Walk w u) (z : ℂ) :
    inc T z u w + integral (inc T z) p = windingSum (p.support.map T.pos) z := by
  let q := p.concat e
  have hq : q.support = p.support ++ [w] := Walk.support_concat p e
  have hlen : q.darts.length = p.support.length := by simp [q]
  have hs : integral (inc T z) q = inc T z u w + integral (inc T z) p := by
    simp [integral, q, add_comm]
  rw [← hs, integral, windingSum, ← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  intro i hi hi'
  have hd : i < q.darts.length := by simpa using hi
  have hi₀ := hd.trans_eq hlen
  rw [List.getElem_map, List.getElem_ofFn, Walk.fst_darts_getElem hd,
    Walk.snd_darts_getElem hd, List.getElem_dropLast, List.getElem_tail]
  simp only [inc, hq, List.getElem_append_left hi₀, List.getElem_map, List.length_map]
  by_cases hj : i+1 < p.support.length
  · simp only [List.getElem_append_left hj, Nat.mod_eq_of_lt hj]
  · have he : i + 1 = p.support.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp [he]

lemma path_cycle {u w : T.V} (e : T.G.Adj u w) {p : T.G.Walk w u}
    (hp : p.IsPath) (hl : 3 ≤ p.support.length) : T.IsSimplePrimalCycle p.support := by
  refine ⟨hl, hp.support_nodup, ?_⟩
  intro i
  by_cases hi : i.val + 1 < p.support.length
  · simp only [Nat.mod_eq_of_lt hi]
    exact isVertexWalk_of_walk p i.val hi
  · have he : i.val + 1 = p.support.length := by omega
    have hl' := p.getLast_support
    rw [List.getLast_eq_getElem] at hl'
    simp only [he, Nat.mod_self]
    simp only [show i.val = p.support.length - 1 by omega, hl']
    simpa using e

def diff (T : PeriodicTriangulation) (s t : T.F) (u w : T.V) :=
  inc T (T.barycenter s) u w - inc T (T.barycenter t) u w

lemma diff_rev (s t : T.F) {u w : T.V} (e : T.G.Adj u w) :
    diff T s t w u = -diff T s t u w := by
  unfold diff
  rw [inc_rev s e, inc_rev t e]; ring

theorem cycle_of_loop {P : T.V → Prop} {s t : T.F}
    (hl : ∃ u, ∃ p : T.G.Walk u u, (∀ z ∈ p.support, P z) ∧ integral (diff T s t) p ≠ 0) :
    ∃ l, T.IsSimplePrimalCycle l ∧ (∀ z ∈ l, P z) ∧
      windingSum (l.map T.pos) (T.barycenter s) ≠ windingSum (l.map T.pos) (T.barycenter t) := by
  obtain ⟨u,w,e,p,hp,hP,hi⟩ := simple_tail hl
  have hlen : 3 ≤ p.support.length := by
    by_contra h
    cases p with
    | nil => exact e.ne rfl |>.elim
    | cons e' p =>
      cases p with
      | nil =>
        rw [integral_cons, diff_rev _ _ e] at hi
        simp [integral] at hi
      | cons _ p => simp [Walk.length_support] at h
  refine ⟨_, path_cycle e hp hlen, hP, ?_⟩
  rw [← walk_winding e, ← walk_winding e]
  have hh : integral (diff T s t) p =
      integral (inc T (T.barycenter s)) p - integral (inc T (T.barycenter t)) p := by
    unfold integral diff
    induction p.darts with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hh, diff] at hi
  intro he
  apply hi
  linarith

def rim (T : PeriodicTriangulation) (C : Finset T.V) (v : T.V) : Prop :=
  v ∉ C ∧ ∃ u ∈ C, T.G.Adj v u

def star (T : PeriodicTriangulation) (C : Finset T.V) : Finset T.F :=
  (C.biUnion fun u => T.ballFacesFinset (T.pos u) T.dMax).filter
    fun t => ∃ i, T.triVerts t i ∈ C

lemma mem_star {C : Finset T.V} {t : T.F} :
    t ∈ star T C ↔ ∃ i, T.triVerts t i ∈ C := by
  rw [star, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨i,hi⟩ := h
  exact Finset.mem_biUnion.mpr ⟨_, hi, T.mem_ballFacesFinset_of_verts_le _ _ fun j =>
    T.tri_vertex_dist_le_dMax t j i⟩

lemma star_rim {C : Finset T.V} {q : T.F × Fin 3}
    (ht : q.1 ∈ star T C) (ho : (T.oppFace q).1 ∉ star T C) :
    rim T C (T.triVerts q.1 (q.2+1)) ∧ rim T C (T.triVerts q.1 (q.2+2)) := by
  obtain ⟨i,hi⟩ := mem_star.mp ht
  have h (j : Fin 3) (hj : T.triVerts q.1 j ∉ C) : rim T C (T.triVerts q.1 j) :=
    ⟨hj, _, hi, T.tri_adj _ _ _ (fun he => hj (he.symm ▸ hi))⟩
  constructor
  · apply h
    rw [← T.oppFace_verts_2]
    exact fun he => ho (mem_star.mpr ⟨_, he⟩)
  · apply h
    rw [← T.oppFace_verts_1]
    exact fun he => ho (mem_star.mpr ⟨_, he⟩)

def sideVal (T : PeriodicTriangulation) (f : T.V → T.V → ℝ) (q : T.F × Fin 3) : ℝ :=
  f (T.triVerts q.1 (q.2 + 1)) (T.triVerts q.1 (q.2 + 2))

lemma cancel_star {C : Finset T.V} {f : T.V → T.V → ℝ}
    (ha : ∀ u w, T.G.Adj u w → f w u = -f u w)
    (hz : ∀ u w, T.G.Adj u w → rim T C u → rim T C w → f u w = 0) :
    ∑ t ∈ star T C, ∑ j : Fin 3, sideVal T f (t,j) = 0 := by
  let A := star T C ×ˢ (Finset.univ : Finset (Fin 3))
  let B := A.filter (fun q => (T.oppFace q).1 ∈ star T C)
  have he : (∑ q ∈ A, sideVal T f q) = ∑ q ∈ B, sideVal T f q := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro q hq hn
    have h := star_rim (Finset.mem_product.mp hq).1
      (show (T.oppFace q).1 ∉ star T C from fun ho => hn (Finset.mem_filter.mpr ⟨hq,ho⟩))
    exact hz _ _ (T.tri_adj _ _ _ (fin3_add1_ne_add2 _)) h.1 h.2
  have ho (q : T.F × Fin 3) (hq : q ∈ B) : T.oppFace q ∈ B := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, Finset.mem_univ _⟩,
      by rw [T.oppFace_invol]; exact (Finset.mem_product.mp h₁).1⟩
  have hn : (∑ q ∈ B, sideVal T f q) = ∑ q ∈ B, -sideVal T f q := by
    refine Finset.sum_bij (fun q _ => T.oppFace q) ho
      (fun a _ b _ hab => Function.Involutive.injective T.oppFace_invol hab)
      (fun b hb => ⟨_, ho b hb, T.oppFace_invol b⟩) ?_
    rintro ⟨t,j⟩ _
    simp only [sideVal, T.oppFace_verts_1, T.oppFace_verts_2,
      ha _ _ (T.tri_adj t _ _ (fin3_add1_ne_add2 j)), neg_neg]
  rw [Finset.sum_neg_distrib] at hn
  rw [← Finset.sum_product']
  change (∑ q ∈ A, sideVal T f q) = 0
  rw [he]
  linarith

lemma face_sum (T : PeriodicTriangulation) (s t : T.F) :
    ∑ j : Fin 3, sideVal T (inc T (T.barycenter s)) (t,j) =
      if t = s then 2 * Real.pi else 0 := by
  have he : (∑ j : Fin 3, sideVal T (inc T (T.barycenter s)) (t,j)) =
      windingSum [T.triPos t 0,T.triPos t 1,T.triPos t 2] (T.barycenter s) := by
    unfold windingSum
    rw [Fin.sum_univ_three]
    let g := sideVal T (inc T (T.barycenter s))
    let L := [T.triPos t 0,T.triPos t 1,T.triPos t 2]
    have e := Fin.sum_univ_three (fun i : Fin 3 =>
      Complex.arg ((L[(i.val + 1) % 3]'(Nat.mod_lt _ (by decide)) - T.barycenter s) /
        (L[i.val]'i.isLt - T.barycenter s)))
    refine Eq.trans ?_ e.symm
    change g (t,0) + g (t,1) + g (t,2) = g (t,2) + g (t,0) + g (t,1)
    ring
  rw [he]
  split
  · subst t
    exact windingSum_tri_open (T.tri_pos_area s) (bary_open T s)
  · rename_i hn
    exact windingSum_tri_outside (T.tri_pos_area t)
      (fun h => hn (T.eq_of_mem_openTriangle_mem_closedTriangle (bary_open T s) h).symm)

/-- A finite set of vertices has a simple circuit of exterior neighbors
separating any incident face from any nonincident face. No connectivity
or maximality of the set is required. -/
theorem rim_cycle {C : Finset T.V} {s t : T.F} (hs : s ∈ star T C) (ht : t ∉ star T C) :
    ∃ l, T.IsSimplePrimalCycle l ∧ (∀ z ∈ l, rim T C z) ∧
      windingSum (l.map T.pos) (T.barycenter s) ≠ windingSum (l.map T.pos) (T.barycenter t) := by
  apply cycle_of_loop
  by_contra! hz
  obtain ⟨F,hF⟩ := potential hz
  let f (u w : T.V) := diff T s t u w - (F w - F u)
  have ha (u w : T.V) (e : T.G.Adj u w) : f w u = - f u w := by
    unfold f
    rw [diff_rev s t e]; ring
  have h := cancel_star (C := C) ha (fun u w e hu hw => sub_eq_zero.mpr (hF u w e hu hw))
  have he (q : T.F) : (∑ j : Fin 3, sideVal T f (q,j)) =
      (if q = s then 2 * Real.pi else 0) - (if q = t then 2 * Real.pi else 0) := by
    rw [← face_sum T s q, ← face_sum T t q]
    simp only [Fin.sum_univ_three, sideVal, f, diff, Fin.reduceAdd, zero_add]
    ring!
  simp_rw [he] at h
  rw [Finset.sum_sub_distrib] at h
  simp [hs, ht, Real.pi_ne_zero] at h

/-! ## From separation of faces to a close and a distant point -/

variable {l : List T.V}

lemma bary_dist {t : T.F} {z : ℂ} (h : z ∈ closedTriangle (T.triPos t)) :
    ‖T.barycenter t - z‖ ≤ T.dMax := by
  have hh : T.barycenter t - z =
      ((T.pos (T.triVerts t 0) - z) + (T.pos (T.triVerts t 1) - z) +
        (T.pos (T.triVerts t 2) - z)) / 3 := by
    unfold barycenter triBarycenter triPos; ring
  rw [hh, norm_div]
  norm_num
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have H := T.dist_vert_le_dMax_of_mem_closedTriangle t h
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (H 2)).trans ?_
  linarith [H 0,H 1]

lemma vert_in_face (T : PeriodicTriangulation) (s : T.F) (i : Fin 3) :
    T.pos (T.triVerts s i) ∈ closedTriangle (T.triPos s) := by
  fin_cases i
  · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp [triPos]⟩
  · exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp [triPos]⟩
  · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp [triPos]⟩

lemma winding_hit {P : List ℂ} (hl : 1 ≤ P.length)
    (hw : windingSum P x ≠ windingSum P y) :
    ∃ z ∈ closedSeg x y, z ∈ polyTrace P := by
  let γ (t : ℝ) := ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y
  by_contra h
  apply hw
  have hγ : ContinuousOn γ (Set.Icc 0 1) := by unfold γ; fun_prop
  have he := windingSum_const_on_path P hl hγ (fun t ht i hi =>
    h ⟨γ t, ⟨t,ht.1,ht.2,rfl⟩, i, hi⟩)
  simpa [γ] using he

lemma trace_edge (hl : T.IsSimplePrimalCycle l) {z : ℂ} (hz : z ∈ polyTrace (l.map T.pos)) :
    ∃ u ∈ l, ∃ w ∈ l, T.G.Adj u w ∧ z ∈ closedSeg (T.pos u) (T.pos w) := by
  obtain ⟨i,hi⟩ := hz
  have h := hl.2.2 ⟨i.val, by simpa using i.isLt⟩
  simp only [List.getElem_map, List.length_map] at hi
  exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, h, hi⟩

lemma seg_near {z p q : ℂ} {s : ℝ} (hz : z ∈ closedSeg p q)
    (hp : ‖p-y‖ ≤ s) (hq : ‖q-y‖ ≤ s) : ‖z-y‖ ≤ s := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  have he : ((1-t : ℝ) : ℂ) * p + (t : ℂ) * q - y =
      ((1-t : ℝ) : ℂ) * (p-y) + (t : ℂ) * (q-y) := by push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1-t), Real.norm_of_nonneg ht]
  nlinarith

lemma seg_square {z p q : ℂ} {s : ℝ} (hz : z ∈ closedSeg p q)
    (hp : radius (p-x) ≤ s) (hq : radius (q-x) ≤ s) : radius (z-x) ≤ s := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  have he : ((1-t : ℝ) : ℂ) * p + (t : ℂ) * q - x =
      ((1-t : ℝ) : ℂ) * (p-x) + (t : ℂ) * (q-x) := by push_cast; ring
  rw [he]
  refine (radius_add _ _).trans ?_
  rw [radius_mul (by linarith : 0 ≤ 1-t), radius_mul ht]
  nlinarith

lemma trace_near (hl : T.IsSimplePrimalCycle l) {z : ℂ} (hz : z ∈ polyTrace (l.map T.pos)) :
    ∃ u ∈ l, ‖T.pos u - z‖ ≤ T.dMax := by
  obtain ⟨u,hu,w,_,e,he⟩ := trace_edge hl hz
  refine ⟨u,hu,?_⟩
  rw [norm_sub_rev]
  exact seg_near he (by simpa using T.dMax_nonneg) (T.edge_dist_le_dMax e.symm)

lemma poly_len (hl : T.IsSimplePrimalCycle l) : 1 ≤ (l.map T.pos).length := by
  rw [List.length_map]
  exact le_trans (by decide) hl.1

lemma winding_walk (hl : T.IsSimplePrimalCycle l) {u w : T.V} (p : T.G.Walk u w)
    (hd : ∀ z ∈ p.support, z ∉ l) :
    windingSum (l.map T.pos) (T.pos u) = windingSum (l.map T.pos) (T.pos w) := by
  induction p with
  | nil => rfl
  | @cons u v w e p ih =>
    have hd' : ∀ z ∈ p.support, z ∉ l := fun z hz => hd z (by simp [hz])
    refine Eq.trans ?_ (ih hd')
    by_contra hn
    obtain ⟨z,hz,he⟩ := winding_hit (poly_len hl) hn
    obtain ⟨a,ha,b,hb,hab,hz'⟩ := trace_edge hl he
    have hu := hd u (by simp)
    have hv := hd' v p.start_mem_support
    exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints e hab
      (fun h => hu (h ▸ ha)) (fun h => hu (h ▸ hb)) (fun h => hv (h ▸ ha))
      (fun h => hv (h ▸ hb))) hz hz'

lemma winding_vertex (hl : T.IsSimplePrimalCycle l) {s : T.F} {i : Fin 3}
    (hv : T.triVerts s i = v) (hne : v ∉ l) :
    windingSum (l.map T.pos) (T.barycenter s) = windingSum (l.map T.pos) (T.pos v) := by
  by_contra hn
  obtain ⟨z,⟨t,ht,ht',he⟩,hz⟩ := winding_hit (poly_len hl) hn
  obtain ⟨a,ha,b,hb,e,hz'⟩ := trace_edge hl hz
  rcases ht'.eq_or_lt with rfl|hlt
  · simp at he
    rw [he] at hz'
    obtain ⟨u,hu,hu',heu⟩ := hz'
    rcases hu.eq_or_lt with h|h
    · rw [← h] at heu
      simp at heu
      exact hne (T.pos_injective heu ▸ ha)
    rcases hu'.eq_or_lt with h'|h'
    · rw [h'] at heu
      simp at heu
      exact hne (T.pos_injective heu ▸ hb)
    exact T.not_vertex_in_openSeg e hv ⟨u,h,h',heu⟩
  · apply Set.disjoint_left.mp (T.openTriangle_disjoint_closedSeg s e) _ hz'
    have hv' : T.pos v ∈ closedTriangle (T.triPos s) := hv ▸ vert_in_face T s i
    obtain ⟨a,b,c,ha,hb,hc,habc,hpos⟩ := hv'
    rw [he,hpos]
    refine ⟨(1-t)/3 + t*a, (1-t)/3 + t*b, (1-t)/3 + t*c, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith, ?_⟩
    simp only [barycenter, triBarycenter]
    push_cast; ring

lemma radius_step (z w x : ℂ) :
    radius (z-x) ≤ radius (w-x) + ‖z-w‖ := by
  simpa only [sub_sub_sub_cancel_right] using radius_dist (z-x) (w-x)

lemma norm_step (z w x : ℂ) : ‖z-x‖ ≤ ‖z-w‖ + ‖w-x‖ := by
  simpa using norm_add_le (z-w) (w-x)

lemma rim_outside {C : Finset T.V} (hc : ∀ u ∈ C, h < radius (T.pos u - x))
    (hv : rim T C v) : h - T.dMax < radius (T.pos v - x) := by
  obtain ⟨_,u,hu,e⟩ := hv
  linarith [radius_step (T.pos u) (T.pos v) x, T.edge_dist_le_dMax e.symm, hc u hu]

lemma winding_core (hl : T.IsSimplePrimalCycle l)
    (hr : ∀ u ∈ l, h - T.dMax < radius (T.pos u - x))
    (hy : radius (y-x) + 3*T.dMax ≤ h)
    {t : T.F} (ht : y ∈ closedTriangle (T.triPos t)) :
    windingSum (l.map T.pos) (T.barycenter t) = windingSum (l.map T.pos) x := by
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := winding_hit (poly_len hl) hn
  obtain ⟨u,hu,hd⟩ := trace_near hl hz'
  have H : radius (z-x) ≤ h - 2*T.dMax := by
    apply seg_square hz
    · linarith [radius_step (T.barycenter t) y x, bary_dist ht]
    · simp only [sub_self, radius, Complex.zero_re, Complex.zero_im, abs_zero, max_self]
      have hn : 0 ≤ radius (y-x) := (abs_nonneg _).trans (le_max_left _ _)
      linarith [T.dMax_nonneg]
  linarith [hr u hu, radius_step (T.pos u) z x]

/-- A separating rim has to pass close to the segment from the contact
to the anchor. It must also leave the test disk. The latter uses two
escape routes for the winding probes, one along the cluster and one
through the whole deep core. -/
theorem Patch.barrier (g : Patch T x y φ h a b v) {C : Finset T.V}
    (hc : ∀ u ∈ C, h < radius (T.pos u - x)) (hv : ∃ w, T.G.Adj v w)
    {u : T.V} (p : T.G.Walk v u) (hp : ∀ z ∈ p.support, z ∈ C)
    (hu : b + T.dMax ≤ ‖T.pos u - y‖) :
    ∃ l, T.IsSimplePrimalCycle l ∧ (∀ z ∈ l, rim T C z) ∧
      (∃ z ∈ l, ‖T.pos z - y‖ ≤ a - 2*T.dMax) ∧
      (∃ z ∈ l, b + T.dMax ≤ ‖T.pos z - y‖) := by
  obtain ⟨w,e⟩ := hv
  obtain ⟨s,i,hi⟩ := T.mem_triVerts_of_adj e
  obtain ⟨t,ht⟩ := T.closedTri_cover y
  have hv' := hp _ p.start_mem_support
  have hs : s ∈ star T C := mem_star.mpr ⟨i, by rw [hi]; exact hv'⟩
  have ht' : t ∉ star T C := by
    intro h'
    obtain ⟨j,hj⟩ := mem_star.mp h'
    linarith [hc _ hj, radius_step (T.pos (T.triVerts t j)) y x,
      T.dist_vert_le_dMax_of_mem_closedTriangle t ht j, g.deep, T.dMax_nonneg]
  obtain ⟨l,hl,hr,hw⟩ := rim_cycle hs ht'
  refine ⟨l,hl,hr,?_,?_⟩
  · obtain ⟨z,hz,hz'⟩ := winding_hit (poly_len hl) hw
    obtain ⟨q,hq,hd⟩ := trace_near hl hz'
    have hnr : ‖z-y‖ ≤ a - 3*T.dMax := by
      apply seg_near hz
      · have H := bary_dist (vert_in_face T s i)
        rw [hi] at H
        linarith [g.near, norm_step (T.barycenter s) (T.pos v) y]
      · linarith [bary_dist ht, g.near, norm_nonneg (T.pos v - y)]
    exact ⟨q,hq,by linarith [norm_step (T.pos q) z y]⟩
  · by_contra! hn
    have hin : ∀ z ∈ l.map T.pos, ‖z-y‖ < b + T.dMax := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      exact hn q hq
    apply hw
    have hd (z : T.V) (hz : z ∈ p.support) : z ∉ l := fun he => (hr z he).1 (hp z hz)
    have hx : b + T.dMax ≤ ‖x-y‖ := by rw [norm_sub_rev]; linarith [g.away, T.dMax_nonneg]
    rw [winding_vertex hl hi (hd v p.start_mem_support), winding_walk hl p hd,
      winding_core hl (fun q hq => rim_outside hc (hr q hq)) g.deep ht,
      windingSum_eq_zero_of_outside_disk _ (poly_len hl) hin hu,
      windingSum_eq_zero_of_outside_disk _ (poly_len hl) hin hx]

/-! ## The two branches and their first exit edges -/

/-- Split a simple cycle at two vertices. The two walks have no common
vertices other than those endpoints. -/
lemma branches (hl : T.IsSimplePrimalCycle l) {u w : T.V} (hu : u ∈ l) (hw : w ∈ l) :
    ∃ p q : T.G.Walk u w, (∀ z ∈ p.support, z ∈ l) ∧ (∀ z ∈ q.support, z ∈ l) ∧
      (∀ z ∈ p.support, z ∈ q.support → z = u ∨ z = w) := by
  obtain ⟨hlen,hnd,hadj⟩ := hl
  have hn : l ≠ [] := by intro h; simp [h] at hlen
  have hc : l.IsChain T.G.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have h := hadj ⟨i, by omega⟩
    simpa only [Nat.mod_eq_of_lt hi] using h
  let p := Walk.ofSupport l hn hc
  have hs : p.support = l := Walk.support_ofSupport _ _
  have he : T.G.Adj (l.getLast hn) (l.head hn) := by
    have h := hadj ⟨l.length - 1, by omega⟩
    rw [List.head_eq_getElem, List.getLast_eq_getElem]
    simpa only [Nat.sub_add_cancel (show 1 ≤ l.length by omega), Nat.mod_self] using h
  let c := p.concat he
  have heq (z : T.V) : z ∈ c.support ↔ z ∈ l := by
    simp only [c, Walk.support_concat, hs, List.mem_append, List.mem_singleton]
    exact or_iff_left_of_imp (by rintro rfl; exact List.head_mem hn)
  have hc' : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    constructor
    · rw [show c = p.concat he from rfl, Walk.dropLast_concat, Walk.isPath_def, Walk.support_copy, hs]
      exact hnd
    · simpa [c, ← Walk.length_support, hs] using hlen
  let r := c.rotate u ((heq u).mpr hu)
  have hr : r.IsCycle := hc'.rotate _
  have hr' (z : T.V) : z ∈ r.support ↔ z ∈ l :=
    (c.mem_support_rotate_iff u _).trans (heq z)
  have hw' := (hr' w).mpr hw
  let l₁ := r.takeUntil w hw'
  let l₂ := r.dropUntil w hw'
  have hsum : l₁.append l₂ = r := r.take_spec hw'
  refine ⟨l₁,l₂.reverse,fun z hz => (hr' z).mp (r.support_takeUntil_subset_support hw' hz),
    fun z hz => (hr' z).mp (r.support_dropUntil_subset_support hw' (by simpa using hz)), ?_⟩
  intro z hz₁ hz₂
  have hz : z ∈ l₂.support := by simpa using hz₂
  by_contra! hne
  have hzt := ((Walk.mem_support_iff l₂).mp hz).resolve_left hne.2
  have hn' := hr.count_support_of_mem (r.support_takeUntil_subset_support hw' hz₁) hne.1
  rw [← hsum, Walk.support_append, List.count_append] at hn'
  have h₁ := List.count_pos_iff.mpr hz₁
  have h₂ := List.count_pos_iff.mpr hzt
  omega

/-- A directed edge exiting the open ball. -/
structure Exit (T : PeriodicTriangulation) (y : ℂ) (b : ℝ) where
  lo : T.V
  hi : T.V
  step : T.G.Adj lo hi
  inside : ‖T.pos lo - y‖ < b
  outside : b ≤ ‖T.pos hi - y‖

namespace Exit

variable {s t : T.V}

def onPath (e : Exit T y b) (p : T.G.Walk s t) : Prop :=
  ∃ (q : T.G.Walk s e.lo) (r : T.G.Walk e.hi t),
    (q.concat e.step).append r = p ∧ ∀ z ∈ q.support, ‖T.pos z - y‖ < b

theorem first (p : T.G.Walk s t) (hs : ‖T.pos s - y‖ < b) (ht : b ≤ ‖T.pos t - y‖) :
    ∃ e : Exit T y b, e.onPath p := by
  induction p with
  | nil => exact (not_lt_of_ge ht hs).elim
  | @cons s v t h p ih =>
    by_cases hv : ‖T.pos v - y‖ < b
    · obtain ⟨e,q,r,he,hq⟩ := ih hv ht
      refine ⟨e, Walk.cons h q, r, ?_, ?_⟩
      · simp [← he, Walk.concat_eq_append]
      · simpa [or_imp, forall_and] using And.intro hs hq
    · exact ⟨⟨s,v,h,hs,le_of_not_gt hv⟩, Walk.nil, p, by simp [Walk.concat_eq_append], by simpa⟩

lemma range (e : Exit T y b) :
    b - T.dMax ≤ ‖T.pos e.lo - y‖ ∧ ‖T.pos e.hi - y‖ < b + T.dMax := by
  have hd := T.edge_dist_le_dMax e.step.symm
  have h := norm_step (T.pos e.hi) (T.pos e.lo) y
  exact ⟨by linarith [e.outside], by linarith [e.inside]⟩

def ends (e : Exit T y b) (z : T.V) : Prop := z = e.lo ∨ z = e.hi

lemma support {e : Exit T y b} {p : T.G.Walk s t} (he : e.onPath p) {z : T.V}
    (hz : e.ends z) : z ∈ p.support := by
  obtain ⟨q,r,rfl,_⟩ := he
  rw [Walk.mem_support_append_iff]
  left
  rcases hz with rfl|rfl <;> simp [Walk.support_concat]

end Exit

variable {s t : T.V} {H : Set ℂ}

lemma trim_end (q : T.G.Walk s t) (hp : q.IsPath) (hs : ‖T.pos s - y‖ < a)
    (ht : a ≤ ‖T.pos t - y‖)
    (hcol : ∀ z ∈ q.support, ω z = c ∧ T.pos z ∈ H)
    (hin : ∀ z ∈ q.support, z ≠ t → ‖T.pos z - y‖ < b)
    (hout : ∃ w, (w = t ∨ T.G.Adj w t) ∧ b ≤ ‖T.pos w - y‖) :
    ∃ l, IsArmIn T H c y a b ω l ∧ l ⊆ q.support ∧ l.getLast? = some t := by
  let L := q.support
  have hn : 0 < L.length := List.length_pos_of_ne_nil q.support_ne_nil
  have hh : L[0] = s := by simp [L]
  have hl : L[L.length - 1] = t := by
    have h := q.getLast_support
    rw [List.getLast_eq_getElem] at h
    exact h
  let A := Finset.univ.filter fun i : Fin L.length => ‖T.pos L[i.val] - y‖ < a
  have ha : A.Nonempty := by
    refine ⟨⟨0,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa [hh] using hs
  let k := A.max' ha
  have hk : ‖T.pos L[k.val] - y‖ < a := (Finset.mem_filter.mp (Finset.max'_mem A ha)).2
  have hk' : k.val + 1 < L.length := by
    by_contra h
    have he : L[k.val] = L[L.length-1] := by congr 1; omega
    rw [he, hl] at hk
    exact not_lt_of_ge ht hk
  have len : 2 ≤ (L.drop k.val).length := by rw [List.length_drop]; omega
  have nd : L.Nodup := hp.support_nodup
  have hlast : (L.drop k.val)[(L.drop k.val).length - 1] = t := by
    have he : k.val + ((L.drop k.val).length - 1) = L.length - 1 := by
      rw [List.length_drop]; omega
    simp only [List.getElem_drop, he, hl]
  refine ⟨L.drop k.val, ⟨len, nd.drop, ?_, fun z hz => hcol z (List.mem_of_mem_drop hz),
    ?_, ?_, ?_⟩, fun _ h => List.mem_of_mem_drop h, ?_⟩
  · intro i hi
    rw [List.length_drop] at hi
    simp only [List.getElem_drop]
    exact isVertexWalk_of_walk q (k.val+i) (show k.val+i+1 < L.length by omega)
  · intro i hi hi'
    rw [List.length_drop] at hi'
    rw [List.getElem_drop]
    have hj : k.val+i < L.length := by omega
    constructor
    · by_contra! h
      have he : (⟨k.val+i, hj⟩ : Fin L.length) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have : k.val+i ≤ k.val := Finset.le_max' _ _ he
      omega
    · refine hin _ (List.getElem_mem hj) ?_
      rw [← hl]
      exact fun h => (show k.val+i ≠ L.length-1 by omega) (nd.getElem_inj_iff.mp h)
  · exact ⟨_, Or.inl rfl, by simpa only [List.getElem_drop, add_zero] using hk⟩
  · rwa [hlast]
  · rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at len), List.getLast_eq_getElem, hlast]

/-- Either endpoint of the first exit edge can be used, without changing
the arm radii. In the inside case the outside vertex is the gate witness. -/
theorem Exit.arm {e : Exit T y b} {p : T.G.Walk s t}
    (he : e.onPath p) (hs : ‖T.pos s - y‖ < a) (hw : a + T.dMax ≤ b)
    (hcol : ∀ z ∈ p.support, ‖T.pos z - y‖ ≤ b + T.dMax → ω z = c ∧ T.pos z ∈ H)
    {z : T.V} (hz : e.ends z) :
    ∃ l, IsArmIn T H c y a b ω l ∧ l ⊆ p.support ∧ l.getLast? = some z := by
  obtain ⟨q,r,rfl,hin⟩ := he
  have sub (v : T.V) (hv : v ∈ q.bypass.support) : v ∈ q.support :=
    q.support_bypass_subset_support hv
  have hs₁ (v : T.V) (hv : v ∈ q.support) : v ∈ ((q.concat e.step).append r).support :=
    Walk.mem_support_append_iff _ _ |>.mpr (.inl (q.support_subset_support_concat e.step hv))
  have hc (v : T.V) (hv : v ∈ q.bypass.support) : ω v = c ∧ T.pos v ∈ H :=
    hcol _ (hs₁ _ (sub _ hv)) (by linarith [hin _ (sub _ hv), T.dMax_nonneg])
  rcases hz with rfl|rfl
  · obtain ⟨l,hl,hsub,heq⟩ := trim_end q.bypass q.bypass_isPath hs
      (by linarith [e.range.1]) hc (fun v hv _ => hin _ (sub _ hv))
      ⟨e.hi,Or.inr e.step.symm,e.outside⟩
    exact ⟨l,hl,fun _ hv => hs₁ _ (sub _ (hsub hv)), heq⟩
  · have hn : e.hi ∉ q.bypass.support :=
      fun h => not_lt_of_ge e.outside (hin _ (sub _ h))
    have hsu : (q.bypass.concat e.step).support ⊆ ((q.concat e.step).append r).support := by
      intro v hv
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv|rfl
      · exact hs₁ _ (sub _ hv)
      · simp
    obtain ⟨l,hl,hsub,heq⟩ := trim_end (q.bypass.concat e.step) (q.bypass_isPath.concat hn e.step)
      hs (by linarith [e.outside, T.dMax_nonneg]) (H := H) (ω := ω) (c := c)
      (by
        intro v hv
        apply hcol _ (hsu hv)
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv|rfl
        · linarith [hin _ (sub _ hv), T.dMax_nonneg]
        · exact e.range.2.le)
      (by
        intro v hv hne
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        exact hin _ (sub _ (hv.resolve_right hne)))
      ⟨e.hi,Or.inl rfl,e.outside⟩
    exact ⟨l,hl,fun _ hv => hsu (hsub hv),heq⟩

/-! ## The precise angular question

The data here are uncolored and contain no arm events. We retain the
choice of both endpoints of each exit edge. Angular order is tested by
two planar determinants. Neither disjointness nor angular order of
intersection points with the circle alone is substituted for this test.
-/

/-- One walk in a finite cluster C and two branches on its outside vertex
boundary. The two branches have the same starting and ending points,
both strictly beyond the padded annulus. -/
structure Routes (T : PeriodicTriangulation) (C : Finset T.V) (v : T.V) (y : ℂ) (a b : ℝ) where
  start : T.V
  finish : T.V
  target : T.V
  first : T.G.Walk start finish
  middle : T.G.Walk v target
  last : T.G.Walk start finish
  gate : ‖T.pos start - y‖ ≤ a - 2*T.dMax
  far : b + T.dMax ≤ ‖T.pos finish - y‖
  farTarget : b + T.dMax ≤ ‖T.pos target - y‖
  leftBank : ∀ u ∈ first.support, rim T C u
  through : ∀ u ∈ middle.support, u ∈ C
  rightBank : ∀ u ∈ last.support, rim T C u
  meet : ∀ u ∈ first.support, u ∈ last.support → u = start ∨ u = finish
  e₀ : Exit T y b
  e₁ : Exit T y b
  e₂ : Exit T y b
  hits₀ : e₀.onPath first
  hits₁ : e₁.onPath middle
  hits₂ : e₂.onPath last

variable {C : Finset T.V}

theorem Patch.routes (g : Patch T x y φ h a b v)
    (hc : ∀ u ∈ C, h < radius (T.pos u - x)) (hv : ∃ w, T.G.Adj v w)
    {u : T.V} (p : T.G.Walk v u) (hp : ∀ z ∈ p.support, z ∈ C)
    (hu : b + T.dMax ≤ ‖T.pos u - y‖) : Nonempty (Routes T C v y a b) := by
  obtain ⟨l,hl,hr,⟨s,hs,hnear⟩,t,ht,hfar⟩ := g.barrier hc hv p hp hu
  obtain ⟨p₀,p₂,h₀,h₂,hd⟩ := branches hl hs ht
  have hs' : ‖T.pos s - y‖ < b := by linarith [g.width,T.dMax_nonneg]
  have ht' : b ≤ ‖T.pos t - y‖ := by linarith [T.dMax_nonneg]
  obtain ⟨e₀,he₀⟩ := Exit.first p₀ hs' ht'
  obtain ⟨e₁,he₁⟩ := Exit.first (y := y) (b := b) p (by linarith [g.near,g.width,T.dMax_nonneg])
    (by linarith [T.dMax_nonneg])
  obtain ⟨e₂,he₂⟩ := Exit.first p₂ hs' ht'
  exact ⟨⟨s,t,u,p₀,p,p₂,hnear,hfar,hu,fun z hz => hr z (h₀ z hz),hp,
    fun z hz => hr z (h₂ z hz),hd,e₀,e₁,e₂,he₀,he₁,he₂⟩⟩

/-- Positive signed area at the anchor, independent of the half-plane
rotation. -/
def ccw (T : PeriodicTriangulation) (y : ℂ) (u w : T.V) : Prop :=
  0 < cross2 (T.pos u - y) (T.pos w - y)

def Routes.ordered (q : Routes T C v y a b) : Prop :=
  ∃ i j k, q.e₀.ends i ∧ q.e₁.ends j ∧ q.e₂.ends k ∧ ccw T y i j ∧ ccw T y j k

lemma arg_range {z : ℂ} (hz : 0 < z.im) : 0 ≤ z.arg ∧ z.arg ≤ Real.pi := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨?_, Complex.arg_le_pi _⟩
  by_contra! h
  have he := Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le (Complex.neg_pi_lt_arg z).le
  rw [Complex.sin_arg] at he
  exact (not_lt_of_ge he) (div_pos hz (norm_pos_iff.mpr hn))

lemma arg_lt_of_cross {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : 0 < cross2 z w) :
    posAngle z < posAngle w := by
  have hn : z ≠ 0 := by intro h'; simp [h'] at hz
  have hn' : w ≠ 0 := by intro h'; simp [h'] at hw
  obtain ⟨hz₁,hz₂⟩ := arg_range hz
  obtain ⟨hw₁,hw₂⟩ := arg_range hw
  rw [posAngle, posAngle, ite_eq_left hz₁, ite_eq_left hw₁]
  by_contra! hle
  have he := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hle)
    (show -Real.pi ≤ w.arg - z.arg by linarith)
  rw [Real.sin_sub, Complex.cos_arg hn, Complex.cos_arg hn', Complex.sin_arg, Complex.sin_arg] at he
  have h₁ := norm_pos_iff.mpr hn
  have h₂ := norm_pos_iff.mpr hn'
  field_simp at he
  unfold cross2 at h
  linarith

def az (T : PeriodicTriangulation) (φ : ℝ) (y : ℂ) (u : T.V) :=
  posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos u - y))

lemma ccw.lt {u w : T.V} (hc : ccw T y u w)
    (hu : T.pos u - y ∈ rotHalfPlane φ) (hw : T.pos w - y ∈ rotHalfPlane φ) :
    az T φ y u < az T φ y w := by
  apply arg_lt_of_cross hu hw
  let z := Complex.exp (-(φ * Complex.I))
  have he : ∀ p q : ℂ, cross2 (z*p) (z*q) = (z.re^2 + z.im^2) * cross2 p q := by
    intros; simp only [cross2, Complex.mul_re, Complex.mul_im]; ring
  rw [he]
  have hne : z ≠ 0 := Complex.exp_ne_zero _
  exact mul_pos (by simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hne) hc

lemma arm_bounds (h : IsArmIn T H c y a b ω l) (hw : a + T.dMax ≤ b)
    (hv : v ∈ l) : a - T.dMax ≤ ‖T.pos v - y‖ ∧ ‖T.pos v - y‖ < b + T.dMax :=
  (Finset.mem_filter.mp (ArmLanding.mem_annulus_of_arm
    (isArmInWithDefects_empty_iff.mpr h) hw hv)).2

lemma end_half {u : T.V} (h : IsArmIn T {z | z - y ∈ rotHalfPlane φ} c y a b ω l)
    (he : l.getLast? = some u) : T.pos u - y ∈ rotHalfPlane φ :=
  (h.choose_spec.2.2.1 _ (by
    have hn : l ≠ [] := by intro e; simp [e] at he
    rw [List.getLast?_eq_some_getLast hn, Option.some.injEq] at he
    exact he ▸ List.getLast_mem hn)).2

lemma different {l' : List T.V} {c' : Bool} (hc : c ≠ c')
    (h₁ : IsArmIn T H c y a b ω l) (h₂ : IsArmIn T H c' y a b ω l') :
    ∀ u ∈ l, u ∉ l' := by
  intro u hu hu'
  exact hc (((h₁.choose_spec.2.2.1 u hu).1).symm.trans (h₂.choose_spec.2.2.1 u hu').1)

lemma triple {l₀ l₁ l₂ : List T.V}
    (h₀ : IsArmIn T {z | z - y ∈ rotHalfPlane φ} (!c) y a b ω l₀)
    (h₁ : IsArmIn T {z | z - y ∈ rotHalfPlane φ} c y a b ω l₁)
    (h₂ : IsArmIn T {z | z - y ∈ rotHalfPlane φ} (!c) y a b ω l₂)
    (hd : ∀ z ∈ l₀, z ∉ l₂) :
    (∀ i : Fin 3, IsArmIn T {z | z - y ∈ rotHalfPlane φ} (sideWord c i)
      y a b ω (![l₀,l₁,l₂] i)) ∧
      ∀ i j : Fin 3, i ≠ j → ∀ u ∈ (![l₀,l₁,l₂] i), u ∉ (![l₀,l₁,l₂] j) := by
  have hne : (!c) ≠ c := by cases c <;> decide
  have h₀₁ := different hne h₀ h₁
  have h₁₂ := different hne.symm h₁ h₂
  have h₁₀ := different hne.symm h₁ h₀
  have h₂₁ := different hne h₂ h₁
  have h₂₀ : ∀ z ∈ l₂, z ∉ l₀ := fun z hz hz' => hd z hz' hz
  have he : sideWord c = ![!c,c,!c] := by cases c <;> rfl
  rw [he]
  constructor
  · intro u
    fin_cases u
    · exact h₀
    · exact h₁
    · exact h₂
  · intro u v huv
    fin_cases u <;> fin_cases v <;> first
      | exact (huv rfl).elim
      | exact h₀₁
      | exact h₁₂
      | exact h₁₀
      | exact h₂₁
      | exact hd
      | exact h₂₀

lemma pack {l₀ l₁ l₂ : List T.V} {i j k : T.V}
    (h₀ : IsArmIn T {z | z - y ∈ rotHalfPlane φ} (!c) y a b ω l₀)
    (h₁ : IsArmIn T {z | z - y ∈ rotHalfPlane φ} c y a b ω l₁)
    (h₂ : IsArmIn T {z | z - y ∈ rotHalfPlane φ} (!c) y a b ω l₂)
    (hd : ∀ z ∈ l₀, z ∉ l₂) (ei : l₀.getLast? = some i)
    (ej : l₁.getLast? = some j) (ek : l₂.getLast? = some k)
    (hij : ccw T y i j) (hjk : ccw T y j k) :
    ω ∈ HalfPlanePacking.localArms T φ (sideWord c) y a b := by
  have ei' := end_half h₀ ei
  have ej' := end_half h₁ ej
  have ek' := end_half h₂ ek
  have hij' := hij.lt ei' ej'
  have hjk' := hjk.lt ej' ek'
  have hik' := hij'.trans hjk'
  obtain ⟨ha,hd'⟩ := triple h₀ h₁ h₂ hd
  refine ⟨![l₀,l₁,l₂], ha, hd', ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;> try (exfalso; exact (by decide : ¬ _) huv)
    all_goals
      simp [ei,ej,ek]
      first | exact hij' | exact hjk' | exact hik'

/-- Trim all three walks at once. For any choice of the three endpoint
pairs there are three disjoint arms with exactly those terminal sites. -/
theorem Routes.trim (q : Routes T C v y a b) (g : Patch T x y φ h a b v)
    (hc : ∀ u ∈ C, h < radius (T.pos u - x))
    (hcol : ∀ u ∈ C, ω u = c)
    (hwall : ∀ u, rim T C u → ‖T.pos u - y‖ ≤ b + T.dMax → ω u = !c)
    {i j k : T.V} (hi : q.e₀.ends i) (hj : q.e₁.ends j) (hk : q.e₂.ends k) :
    ∃ l₀ l₁ l₂, IsArmIn T {z | z - y ∈ rotHalfPlane φ} (!c) y a b ω l₀ ∧
      IsArmIn T {z | z - y ∈ rotHalfPlane φ} c y a b ω l₁ ∧
      IsArmIn T {z | z - y ∈ rotHalfPlane φ} (!c) y a b ω l₂ ∧
      (∀ z ∈ l₀, z ∉ l₂) ∧ l₀.getLast? = some i ∧ l₁.getLast? = some j ∧ l₂.getLast? = some k := by
  have hm := T.dMax_pos
  have hw : a + T.dMax ≤ b := by linarith [g.width]
  have hs : ‖T.pos q.start - y‖ < a := by linarith [q.gate]
  let S := {z : ℂ | z - y ∈ rotHalfPlane φ}
  have hh (u : T.V) (hu : rim T C u) (hd : ‖T.pos u - y‖ ≤ b + T.dMax) :
      ω u = !c ∧ T.pos u ∈ S :=
    ⟨hwall u hu hd,g.half _ (rim_outside hc hu).le hd⟩
  obtain ⟨l₀,h₀,hs₀,ei⟩ := Exit.arm q.hits₀ hs hw (fun u hu => hh u (q.leftBank u hu)) hi
  obtain ⟨l₂,h₂,hs₂,ek⟩ := Exit.arm q.hits₂ hs hw (fun u hu => hh u (q.rightBank u hu)) hk
  obtain ⟨l₁,h₁,_,ej⟩ := Exit.arm (H := S) (ω := ω) (c := c) q.hits₁
    (by linarith [g.near]) hw (fun u hu hd =>
      ⟨hcol u (q.through u hu),g.half _ (by linarith [hc u (q.through u hu)]) hd⟩) hj
  refine ⟨l₀,l₁,l₂,h₀,h₁,h₂,?_,ei,ej,ek⟩
  intro z hz hz'
  obtain ⟨hl,hu⟩ := arm_bounds h₀ hw hz
  rcases q.meet z (hs₀ hz) (hs₂ hz') with rfl|rfl
  · linarith [q.gate]
  · linarith [q.far]

theorem Routes.test (q : Routes T C v y a b) (g : Patch T x y φ h a b v)
    (hc : ∀ u ∈ C, h < radius (T.pos u - x))
    (hcol : ∀ u ∈ C, ω u = c)
    (hwall : ∀ u, rim T C u → ‖T.pos u - y‖ ≤ b + T.dMax → ω u = !c)
    (ho : q.ordered) :
    ω ∈ HalfPlanePacking.localArms T φ (sideWord c) y a b := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hjk⟩ := ho
  obtain ⟨_,_,_,h₀,h₁,h₂,hd,ei,ej,ek⟩ := q.trim g hc hcol hwall hi hj hk
  exact pack h₀ h₁ h₂ hd ei ej ek hij hjk

/-! ## Blocked contacts -/

/-- The disk only needs to contain nonisolated sites in the specified
central neighborhood. -/
def Contains (T : PeriodicTriangulation) (D : Finset T.V) (x : ℂ) (r : ℝ) : Prop :=
  ∀ u, (∃ w, T.G.Adj u w) → radius (T.pos u - x) ≤ r → u ∈ D

theorem Patch.colored_routes (g : Patch T x y φ h a b v)
    (hv : Blocked T D U K L (view (T := T) c ω) v)
    (hK : ∀ u ∈ D, radius (T.pos u - x) ≤ h → u ∈ K)
    (hD : Contains T D x (h + b + T.dMax))
    (hfar : ∀ u ∈ L, b + T.dMax ≤ ‖T.pos u - y‖) :
    ∃ C : Finset T.V, (∀ u ∈ C, h < radius (T.pos u - x)) ∧
      (∀ u ∈ C, ω u = c) ∧
      (∀ u, rim T C u → ‖T.pos u - y‖ ≤ b + T.dMax → ω u = !c) ∧
      Nonempty (Routes T C v y a b) := by
  let η := view (T := T) c ω
  let C := D.filter (Cluster.Connected T.G D L η)
  have col (u : T.V) : η u = true ↔ ω u = c := by
    cases c <;> simp [η,view,flipConfig]
  have hc (u : T.V) (hu : u ∈ C) : h < radius (T.pos u - x) := by
    obtain ⟨hd,hr⟩ := Finset.mem_filter.mp hu
    exact lt_of_not_ge fun h => hv.2.2 ⟨u,hK _ hd h,hr⟩
  refine ⟨C,hc,?_,?_,?_⟩
  · intro u hu
    obtain ⟨_,w,_,p,hp⟩ := Finset.mem_filter.mp hu
    exact (col u).mp (hp _ p.start_mem_support).2
  · intro u hu hdist
    obtain ⟨hu,w,hw,e⟩ := hu
    have hd : u ∈ D := hD u ⟨w,e⟩ (by
      linarith [radius_step (T.pos u) y x, g.deep,T.dMax_nonneg])
    have hne : ω u ≠ c := by
      intro he
      obtain ⟨_,z,hz,p,hp⟩ := Finset.mem_filter.mp hw
      refine hu (Finset.mem_filter.mpr ⟨hd,z,hz,Walk.cons e p,?_⟩)
      intro q hq
      rw [Walk.support_cons,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact ⟨hd,(col _).mpr he⟩
      · exact hp _ hq
    revert hne
    cases c <;> cases ω u <;> decide
  · obtain ⟨⟨w,_,e⟩,⟨u,hu,p,hp⟩,_⟩ := hv
    apply g.routes hc ⟨w,e⟩ p _ (hfar _ hu)
    intro z hz
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hp z hz).1).1,
      u,hu,p.dropUntil z hz,?_⟩
    intro t ht
    obtain ⟨h₁,h₂⟩ := hp t (p.support_dropUntil_subset_support hz ht)
    exact ⟨(Finset.mem_sdiff.mp h₁).1,h₂⟩

/-- The unordered half-plane event requires no angular input. -/
theorem Patch.unordered (g : Patch T x y φ h a b v)
    (hv : Blocked T D U K L (view (T := T) c ω) v)
    (hK : ∀ u ∈ D, radius (T.pos u - x) ≤ h → u ∈ K)
    (hD : Contains T D x (h + b + T.dMax))
    (hfar : ∀ u ∈ L, b + T.dMax ≤ ‖T.pos u - y‖) :
    ω ∈ unorderedArmEvent T {z | z - y ∈ rotHalfPlane φ} (sideWord c) y a b := by
  obtain ⟨C,hc,hm,hwall,⟨q⟩⟩ := g.colored_routes hv hK hD hfar
  obtain ⟨l₀,l₁,l₂,h₀,h₁,h₂,hd,_⟩ := q.trim g hc hm hwall
    (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  exact ⟨![l₀,l₁,l₂], triple h₀ h₁ h₂ hd⟩

/-! ## Independent corner radius -/

variable {τ : ℝ}

lemma scales (hr : 0 < r) (hδ : 0 < δ) (ht : τ ≤ 1/9) (hgap : 9*δ ≤ τ) :
    4 * (δ*r) ≤ τ*r/2 ∧ 3 * (τ*r/2) ≤ (1 - 2*δ)*r/2 := by
  have h₁ := mul_le_mul_of_nonneg_right ht hr.le
  have h₂ := mul_le_mul_of_nonneg_right hgap hr.le
  constructor <;> linarith [mul_pos hδ hr]

theorem cover (T : PeriodicTriangulation) (D L B : Finset T.V) (c : Bool)
    (E : Set (T.V → Bool)) (j : Fin (size r R)) (hr : 0 < r) (hδ : 0 < δ)
    (ht : τ ≤ 1/9) (hgap : 9*δ ≤ τ) (hm : 20 * (T.dMax + T.dLambda) ≤ δ*r)
    (hD : Contains T D (center r R j) r)
    (hfar : ∀ A, A = L ∨ A = B → ∀ u ∈ A, 2*r ≤ ‖T.pos u - center r R j‖) :
    FlatCoverLoose T D (block T D r R δ j) (block T D r R (2*δ) j) L B
      (center r R j) c r δ 4 τ E := by
  let x := center r R j
  let h := (1-2*δ)*r/2
  let b := τ*r/2
  have hd := mul_pos hδ hr
  obtain ⟨hb,hh⟩ := scales hr hδ ht hgap
  change 4 * (δ*r) ≤ b at hb
  change 3*b ≤ h at hh
  have he : 2*h + δ*r ≤ r := by unfold h; linarith
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hwidth : h + b + T.dMax ≤ r := by linarith
  obtain ⟨m,S,hn,hs,hnet⟩ := net T x hr hδ he hb hh hm
  refine ⟨corner x h,m,S,fun k => (corner_norm x (by linarith : 0 ≤ h) k).trans
    (by linarith),hn,hs,?_⟩
  intro η _ A hA v hv hflat
  have hsite : v ∈ D \ block T D r R δ j := by
    obtain ⟨u,_,p,hp⟩ := hv.2.1
    exact (hp _ p.start_mem_support).1
  obtain ⟨hdv,hout⟩ := Finset.mem_sdiff.mp hsite
  have heq : h + δ*r/2 = (1-δ)*r/2 := by unfold h; ring
  have hlo : h + δ*r/2 < radius (T.pos v - x) := by
    rw [heq]
    exact lt_of_not_ge fun h => hout (Finset.mem_filter.mpr ⟨hdv,max_le_iff.mp h⟩)
  have hup : radius (T.pos v - x) ≤ h + δ*r/2 + T.dMax := by
    obtain ⟨z,hz,e⟩ := hv.1
    obtain ⟨_,hz₁,hz₂⟩ := Finset.mem_filter.mp hz
    rw [heq]
    exact (radius_step _ (T.pos z) _).trans (add_le_add (max_le hz₁ hz₂) (T.edge_dist_le_dMax e))
  obtain ⟨k,hk⟩ := hnet v hlo hup (fun k => by
    rw [show 2*b = τ*r by unfold b; ring]; exact hflat k)
  rw [← mul_assoc] at hk
  apply Set.mem_iUnion.mpr
  refine ⟨k,?_⟩
  apply loose_of_unordered
  refine hk.unordered hv (fun u hu hu' => Finset.mem_filter.mpr ⟨hu,max_le_iff.mp hu'⟩)
    (fun u hu hu' => hD u hu (hu'.trans hwidth)) ?_
  intro u hu
  have hf : 2*r ≤ ‖T.pos u - x‖ := hfar _ hA u hu
  have hx := hs k
  linarith [norm_step (T.pos u) ((S k).anchor T) x,T.dMax_nonneg]

theorem contains_of_central (hr : 0 < r) (hR : 100*r ≤ R)
    (hD : ∀ u, (∃ w, T.G.Adj u w) → |(T.pos u).re| ≤ R / 4 → |(T.pos u).im| ≤ R / 4 →
      u ∈ D) (j : Fin (size r R)) : Contains T D (center r R j) r := by
  let ij : Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm j
  have hx : -R / 6 ≤ (center r R j).re ∧ (center r R j).re ≤ R / 6 :=
    coord_bounds hr (by linarith) ij.1
  have hy : -R / 6 ≤ (center r R j).im ∧ (center r R j).im ≤ R / 6 :=
    coord_bounds hr (by linarith) ij.2
  intro u hu h
  obtain ⟨ha,hb⟩ := max_le_iff.mp h
  rw [Complex.sub_re, abs_le] at ha
  rw [Complex.sub_im, abs_le] at hb
  apply hD u hu <;> apply abs_le.mpr <;> constructor <;> linarith

lemma mesh (hm : 20 * (T.dMax + T.dLambda) ≤ δ*r)
    (hr : 0 < r) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ))) : 20 * T.dMax ≤ r := by
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have h : δ < 1 := hsmall.trans (by norm_num)
  linarith [mul_lt_mul_of_pos_right h hr]

/-- Both colors use the same grid and the same corner radius. -/
theorem both_flat (Q : Quad T R) (j : Fin (size r R)) (hr : 0 < r) (hR : 100*r ≤ R)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (ht : τ ≤ 1/9) (hgap : 9*δ ≤ τ)
    (hm : 20 * (T.dMax + T.dLambda) ≤ δ*r)
    (hD : Contains T Q.disk (center r R j) r) :
    FlatCoverLoose T Q.disk (Q.square r δ j) (Q.core r δ j) Q.left Q.right
      (center r R j) true r δ 4 τ (Q.F r δ j \ Q.EB r δ j) ∧
    FlatCoverLoose T Q.disk (Q.square r δ j) (Q.core r δ j) Q.bottom Q.top
      (center r R j) false r δ 4 τ (Q.F r δ j \ Q.EW r δ j) := by
  have hf := Q.sides_far hr (by linarith) (mesh hm hr hsmall) j
  have hsep : 2*r ≤ R/4 := by linarith
  exact ⟨cover T _ _ _ true _ j hr hδ ht hgap hm hD
      (fun A ha u hu => hsep.trans (hf A (Or.inl ha) u hu)),
    cover T _ _ _ false _ j hr hδ ht hgap hm hD
      (fun A ha u hu => hsep.trans (hf A (Or.inr ha) u hu))⟩

/-! ## From flat contacts to the full local covers -/

lemma corner_arm {z : ℂ}
    (hv : Blocked T D U K L (view (T := T) c ω) v)
    (hr : 0 < r) (ht : 0 < τ) (hsmall : τ ≤ 1/9)
    (hfar : ∀ u ∈ L, 2*r ≤ ‖T.pos u - x‖)
    (hz : ‖z-x‖ ≤ r) (hn : ‖T.pos v - z‖ ≤ τ*r) :
    ω ∈ armEvent T (fun _ : Fin 1 => c) z (2*τ*r) (r/4) := by
  obtain ⟨u,hu,p,hp⟩ := hv.2.1
  have hcol (w : T.V) (hw : w ∈ p.support) : ω w = c := by
    have h := (hp w hw).2
    cases c <;> simpa [view,flipConfig] using h
  have hu' : r/4 ≤ ‖T.pos u - z‖ := by linarith [norm_step (T.pos u) z x,hfar u hu]
  have hgap : 2*τ*r < r/4 := by linarith [mul_le_mul_of_nonneg_right hsmall hr.le]
  obtain ⟨l,hl⟩ := exists_arm_of_monochromatic_walk T Set.univ c z hgap ω p
    (fun w hw => ⟨hcol w hw,Set.mem_univ _⟩) (by linarith [mul_pos ht hr]) hu'
  exact ⟨fun _ => l, 0, fun _ => hl, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ h => by omega⟩

theorem local_of_flat {N : ℝ} {E : Set (T.V → Bool)}
    (h : FlatCoverLoose T D U K L B x c r δ N τ E)
    (hr : 0 < r) (ht : 0 < τ) (hsmall : τ ≤ 1/9)
    (hl : Disjoint L U) (hb : Disjoint B U)
    (hfar : ∀ A, A = L ∨ A = B → ∀ u ∈ A, 2*r ≤ ‖T.pos u - x‖)
    (hbad : ∀ η ∈ E, view (T := T) c η ∈ pivotal U (Cluster.crossing T.G D L B) ∧
      view (T := T) c η ∉ both T D L B K) :
    LocalCoverLoose T x c r δ N τ E := by
  obtain ⟨z,m,S,hz,hm,hs,hside⟩ := h
  refine ⟨z,m,S,hz,hm,hs,?_⟩
  intro η hη
  obtain ⟨hf,he⟩ := hbad η hη
  obtain ⟨A,hA,v,hv⟩ := blocked_of_error hl hb hf he
  by_cases hc : ∃ k, ‖T.pos v - z k‖ ≤ τ*r
  · obtain ⟨k,hk⟩ := hc
    exact Or.inl (Set.mem_iUnion.mpr ⟨k,corner_arm hv hr ht hsmall (hfar A hA) (hz k) hk⟩)
  · exact Or.inr (hside η hη A hA v hv fun k => lt_of_not_ge fun hk => hc ⟨k,hk⟩)

/-- The two local inputs for a complete quad, from one central inclusion.
Neither probability estimates nor any further planar hypotheses enter. -/
theorem both_local (Q : Quad T R) (j : Fin (size r R)) (hr : 0 < r) (hR : 100*r ≤ R)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (ht : τ ≤ 1/9) (hgap : 9*δ ≤ τ)
    (hm : 20 * (T.dMax + T.dLambda) ≤ δ*r)
    (hD : ∀ u, (∃ w, T.G.Adj u w) → |(T.pos u).re| ≤ R / 4 → |(T.pos u).im| ≤ R / 4 →
      u ∈ Q.disk)
    (hh : Q.Complete) :
    LocalCoverLoose T (center r R j) true r δ 4 τ (Q.F r δ j \ Q.EB r δ j) ∧
    LocalCoverLoose T (center r R j) false r δ 4 τ (Q.F r δ j \ Q.EW r δ j) := by
  obtain ⟨h₁,h₂⟩ := both_flat Q j hr hR hδ hsmall ht hgap hm (contains_of_central hr hR hD j)
  have hm' := mesh hm hr hsmall
  have hsep : 6*r ≤ R := by linarith
  have hsep' : 2*r ≤ R/4 := by linarith
  have ht' : 0 < τ := by linarith
  obtain ⟨hl,hu,hb,htop⟩ := Q.outside hr hsep hδ hm' j
  have hf := Q.sides_far hr hsep hm' j
  refine ⟨local_of_flat h₁ hr ht' ht hl hu ?_ (fun _ h => h),
    local_of_flat h₂ hr ht' ht hb htop ?_ (fun _ h => ⟨hh.white_pivotal h.1,h.2⟩)⟩
  · exact fun A hA u hu => hsep'.trans (hf A (Or.inl hA) u hu)
  · exact fun A hA u hu => hsep'.trans (hf A (Or.inr hA) u hu)

end

end PercolationRSW.Garban.Grid.Flat
