-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Tubes
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Uniform disjoint tubes between prescribed landing arcs

Interpolate both ends of each angular window linearly in the radius between r and 2r.
Outside this range hold the window fixed. Test a point against the window at its
own radius, so the ordering of the windows gives disjointness immediately.

The centers follow the midpoints of the windows. Even when a point of a disk has
a different radius from its center, the turn of the window is small enough for
the point to lie in the straight strip used in `RadialArm.angle_bounds`.

The chain samples radii from r/2 to 256r + r/2. At radius at most 257r, the
angular motion contributes a Lipschitz bound of 257 * 8 = 2056. Adding the
radial motion gives 2057. The factor 200000 exceeds 16 * 5 * 2057, enough
to fit each disk of radius 5ar in the strip of half-width εr/16.
-/

namespace PercolationRSW.RadialArm

namespace ArcTubes

variable {r R q η a φ : ℝ} {x z : ℂ} {A B : AngleArc} {N j : ℕ}

noncomputable def weight (r q : ℝ) : ℝ :=
  min (max (q / r - 1) 0) 1

lemma weight_mem (r q : ℝ) : 0 ≤ weight r q ∧ weight r q ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private lemma weight_change (hr : 0 < r) (q p : ℝ) :
    |weight r q - weight r p| ≤ |q - p| / r := by
  unfold weight
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hr]

noncomputable def blend (t u v : ℝ) : ℝ := (1 - t) * u + t * v

lemma blend_const (t u : ℝ) : blend t u u = u := by unfold blend; ring

lemma blend_mono {t u v u' v' : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hu : u ≤ u') (hv : v ≤ v') : blend t u v ≤ blend t u' v' :=
  add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hv ht.1)

lemma blend_lt {t u v u' v' : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hu : u < u') (hv : v < v') : blend t u v < blend t u' v' := by
  rcases ht.2.eq_or_lt with h | h
  · simp [h, blend, hv]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu (sub_pos.mpr h))
      (mul_le_mul_of_nonneg_left hv.le ht.1)

noncomputable def window (A B : AngleArc) (r q : ℝ) : AngleArc where
  lo := blend (weight r q) A.lo B.lo
  hi := blend (weight r q) A.hi B.hi
  lo_nonneg := (blend_const (weight r q) 0).symm.le.trans
    (blend_mono (weight_mem r q) A.lo_nonneg B.lo_nonneg)
  hi_le := (blend_mono (weight_mem r q) A.hi_le B.hi_le).trans
    (blend_const (weight r q) _).le
  lo_lt_hi := blend_lt (weight_mem r q) A.lo_lt_hi B.lo_lt_hi

lemma window_inner (A B : AngleArc) (hr : 0 < r) (hq : q ≤ r) :
    window A B r q = A := by
  have h : weight r q = 0 := by
    unfold weight
    rw [max_eq_right (sub_nonpos.mpr ((div_le_one hr).mpr hq)), min_eq_left zero_le_one]
  simp [window, h, blend]

lemma window_outer (A B : AngleArc) (hr : 0 < r) (hq : 2 * r ≤ q) :
    window A B r q = B := by
  have h : weight r q = 1 := by
    have hd := (le_div_iff₀ hr).mpr hq
    exact min_eq_right (le_max_of_le_left (by linarith : 1 ≤ q / r - 1))
  simp [window, h, blend]

lemma window_width (hA : η ≤ A.hi - A.lo) (hB : η ≤ B.hi - B.lo) (r q : ℝ) :
    η ≤ (window A B r q).hi - (window A B r q).lo := by
  have h := blend_mono (weight_mem r q) hA hB
  rw [blend_const] at h
  simp only [window, blend] at h ⊢
  linarith

private lemma mid_change (A B : AngleArc) (hr : 0 < r) (q p : ℝ) :
    |mid (window A B r q) - mid (window A B r p)| ≤ |q - p| / r * 8 := by
  have h : |mid B - mid A| ≤ 8 := by
    unfold mid
    apply abs_le.mpr
    constructor <;> linarith [A.lo_nonneg, A.lo_lt_hi, A.hi_le, B.lo_nonneg, B.lo_lt_hi,
      B.hi_le, Real.pi_lt_four]
  rw [show mid (window A B r q) - mid (window A B r p) =
      (weight r q - weight r p) * (mid B - mid A) by
        simp only [mid, window, blend]; ring, abs_mul]
  exact mul_le_mul (weight_change hr q p) h (abs_nonneg _) (by positivity)

noncomputable def point (θ : ℝ) (x : ℂ) (q : ℝ) : ℂ :=
  x + Complex.exp (θ * Complex.I) * (q : ℂ)

private lemma point_radius (θ : ℝ) (x : ℂ) (hq : 0 ≤ q) :
    ‖point θ x q - x‖ = q := by
  rw [point, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]

private lemma chord (θ ψ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - Complex.exp (ψ * Complex.I)‖ ≤ |θ - ψ| := by
  have h : Complex.exp (θ * Complex.I) - Complex.exp (ψ * Complex.I) =
      (Complex.exp (Complex.I * ((θ - ψ : ℝ) : ℂ)) - 1) * Complex.exp (ψ * Complex.I) := by
    rw [sub_mul, ← Complex.exp_add, Complex.ofReal_sub, one_mul]
    ring_nf
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

noncomputable def direction (φ : ℝ) (A B : AngleArc) (r q : ℝ) : ℝ :=
  φ + mid (window A B r q)

/-- Hold the radius q fixed and turn through the change in direction between q and p. -/
private lemma turn (φ : ℝ) (x : ℂ) (A B : AngleArc) (hr : 0 < r)
    (hq : 0 ≤ q) (hu : q ≤ 257 * r) (p : ℝ) :
    ‖point (direction φ A B r q) x q - point (direction φ A B r p) x q‖ ≤
      2056 * |q - p| := by
  rw [point, point, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hq]
  have h := chord (direction φ A B r q) (direction φ A B r p)
  rw [direction, direction, add_sub_add_left_eq_sub] at h
  calc
    _ ≤ |q - p| / r * 8 * (257 * r) :=
      mul_le_mul (h.trans (mid_change A B hr q p)) hu hq (by positivity)
    _ = _ := by field_simp; ring

private lemma step_bound (φ : ℝ) (x : ℂ) (A B : AngleArc) (hr : 0 < r)
    (hq : 0 ≤ q) (hu : q ≤ 257 * r) (p : ℝ) :
    ‖point (direction φ A B r q) x q - point (direction φ A B r p) x p‖ ≤
      2057 * |q - p| := by
  let θ := direction φ A B r p
  have he : ‖point θ x q - point θ x p‖ = |q - p| := by
    rw [point, point, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (point θ x q) _).trans ?_
  rw [he]
  dsimp only [θ]
  linarith only [turn φ x A B hr hq hu p]

/-- A disk around a point of a ray lies in the corresponding straight strip. -/
lemma point_strip {θ s : ℝ} (hq : r / 2 ≤ q) (hs : s ≤ r / 4)
    (hz : ‖z - point θ x q‖ ≤ s) : z ∈ tube θ x r s := by
  have he : coord θ (z - point θ x q) = coord θ (z - x) - (q : ℂ) := by
    unfold point coord
    rw [← sub_sub, mul_sub, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  rw [← norm_coord θ, he] at hz
  have hre := (Complex.abs_re_le_norm _).trans hz
  have him := (Complex.abs_im_le_norm _).trans hz
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  exact ⟨by linarith [(abs_le.mp hre).1], him⟩

/-- The strip is chosen using the test point's own radius. -/
def corridor (φ : ℝ) (x : ℂ) (A B : AngleArc) (r η : ℝ) : Set ℂ :=
  {z | z ∈ tube (direction φ A B r ‖z - x‖) x r (η * r / 16)}

private lemma disk_corridor (hr : 0 < r) (hη : η ≤ 1)
    (ha : 0 < a) (haη : 200000 * a ≤ η) (hl : r / 2 ≤ q) (hu : q ≤ 257 * r)
    (hz : ‖z - point (direction φ A B r q) x q‖ ≤ 5 * (a * r)) :
    z ∈ corridor φ x A B r η := by
  have hq : 0 ≤ q := by linarith
  let c := point (direction φ A B r q) x q
  have hd : |q - ‖z - x‖| ≤ 5 * (a * r) := by
    have h := abs_norm_sub_norm_le (c - x) (z - x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev c z] at h
    have hc : ‖c - x‖ = q := point_radius _ _ hq
    rw [hc] at h
    exact h.trans hz
  apply point_strip hl (by linarith [mul_le_mul_of_nonneg_right hη hr.le] :
    η * r / 16 ≤ r / 4)
  refine (norm_sub_le_norm_sub_add_norm_sub z c _).trans ?_
  dsimp only [c]
  linarith only [hz, turn φ x A B hr hq hu ‖z - x‖, hd,
    mul_le_mul_of_nonneg_right haη hr.le, mul_pos ha hr]

lemma chain_from (φ : ℝ) (x : ℂ) (A B : AngleArc) (hr : 0 < r)
    (hR : R ≤ 256 * r) (hη : η ≤ 1) (ha : 0 < a) (haη : 200000 * a ≤ η)
    (hN : 0 < (N : ℝ)) (hmesh : 2057 * 256 ≤ a * N) :
    ∀ {u : ℝ}, r/2 + 5*(a*r) < u → Chain (corridor φ x A B r η) x u R (a * r) N := by
  intro u hu'
  let d : ℝ := 256 * r / N
  have hd : 0 ≤ d := by unfold d; positivity
  have hdN : (N : ℝ) * d = 256 * r := by unfold d; field_simp
  let ρ (n : ℕ) : ℝ := r / 2 + n * d
  have hl (n : ℕ) : r / 2 ≤ ρ n := le_add_of_nonneg_right (by positivity)
  have hρ (n : ℕ) : 0 ≤ ρ n := (by positivity : 0 ≤ r / 2).trans (hl n)
  have hu (n : ℕ) (hn : n ≤ N) : ρ n ≤ 257 * r := by
    unfold ρ
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n : ℝ) ≤ N) hd]
  have hs : 5 * (a * r) < r / 2 := by
    linarith [mul_le_mul_of_nonneg_right (haη.trans hη) hr.le]
  refine ⟨fun n => point (direction φ A B r (ρ n)) x (ρ n), ?_, ?_, ?_, ?_⟩
  · rw [point_radius _ _ (hρ 0)]
    simp only [ρ, Nat.cast_zero, zero_mul, add_zero]
    linarith
  · rw [point_radius _ _ (hρ N)]
    unfold ρ
    rw [hdN]
    linarith
  · intro n hn
    have he : ρ (n + 1) - ρ n = d := by unfold ρ; push_cast; ring
    refine (step_bound φ x A B hr (hρ (n + 1)) (hu _ hn) (ρ n)).trans ?_
    rw [he, abs_of_nonneg hd]
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ hN]
    linarith only [mul_le_mul_of_nonneg_right hmesh hr.le]
  · intro n hn z hz
    exact disk_corridor hr hη ha haη (hl n) (hu n hn) hz

lemma ordered {F : Fin j → AngleArc} (hη : 0 < η)
    (hF : ∀ i k : Fin j, i.val + 1 = k.val → (F i).hi + η ≤ (F k).lo) :
    ∀ i k : Fin j, i < k → (F i).hi < (F k).lo := by
  cases j with
  | zero => exact fun i => Fin.elim0 i
  | succ j =>
    have hmono : StrictMono (fun i => (F i).lo) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact (F i.castSucc).lo_lt_hi.trans
        ((lt_add_of_pos_right _ hη).trans_le (hF _ _ rfl))
    intro i k hik
    let l : Fin (j + 1) := ⟨i.val + 1, by omega⟩
    have hl : l ≤ k := by change i.val + 1 ≤ k.val; exact hik
    exact ((lt_add_of_pos_right _ hη).trans_le (hF i l rfl)).trans_le (hmono.monotone hl)

private lemma tubes_of_windows {H : Set ℂ} {I J : Fin j → AngleArc}
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hR : R ≤ 256 * r)
    (hη : 0 < η) (hη₁ : η ≤ 1) (ha : 0 < a) (haη : 200000 * a ≤ η)
    (hN : 0 < (N : ℝ)) (hmesh : 2057 * 256 ≤ a * N)
    (hI : ∀ i, η ≤ (I i).hi - (I i).lo) (hJ : ∀ i, η ≤ (J i).hi - (J i).lo)
    (hIo : ∀ i k, i < k → (I i).hi < (I k).lo)
    (hJo : ∀ i k, i < k → (J i).hi < (J k).lo)
    (hH : ∀ i, corridor φ x (I i) (J i) r η ⊆ H) :
    Tubes H (fun z => posAngle (coord φ (z - x))) x r R (a * r) N I J := by
  let U (i : Fin j) := corridor φ x (I i) (J i) r η
  have bounds (i : Fin j) (z : ℂ) (hz : z ∈ U i) :
      (window (I i) (J i) r ‖z - x‖).lo ≤ posAngle (coord φ (z - x)) ∧
      posAngle (coord φ (z - x)) ≤ (window (I i) (J i) r ‖z - x‖).hi := by
    obtain ⟨hl, hu⟩ := angle_bounds (x := x) (z := z) (φ := φ) hr le_rfl
      (window_width (hI i) (hJ i) r ‖z - x‖) hη hz
    exact ⟨by linarith, by linarith⟩
  have disj (i k : Fin j) (hik : i < k) : Disjoint (U i) (U k) := by
    apply Set.disjoint_left.mpr
    intro z hi hk
    have h : (window (I i) (J i) r ‖z - x‖).hi < (window (I k) (J k) r ‖z - x‖).lo :=
      blend_lt (weight_mem r _) (hIo i k hik) (hJo i k hik)
    exact h.not_ge ((bounds k z hk).1.trans (bounds i z hi).2)
  refine ⟨U, ?_, fun i => chain_from φ x _ _ hr hR hη₁ ha haη hN hmesh
    (by linarith [mul_le_mul_of_nonneg_right (haη.trans hη₁) hr.le]), ?_⟩
  · intro i k hik
    exact (lt_or_gt_of_ne hik).elim (disj i k) (fun h => (disj k i h).symm)
  · intro i z hz
    have h := bounds i z hz
    refine ⟨hH i hz, ?_, ?_⟩
    · intro hin
      rwa [window_inner _ _ hr hin.le] at h
    · intro hout
      rwa [window_outer _ _ hr (hrR.trans hout)] at h

end ArcTubes

open ArcTubes

/-- One choice of relative disk scale and number of steps works for all arm counts,
centers, orientations and radii in the stated range. Inner and outer landing
sequences can have different separation parameters. -/
theorem exists_arc_tubes {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    ∃ (a : ℝ) (N : ℕ), 0 < a ∧ a ≤ 1 / 8 ∧
      (∀ {j : ℕ} (x : ℂ) (r R : ℝ) (I J : Fin j → AngleArc),
        0 < r → 2 * r ≤ R → R ≤ 256 * r → IsSeparatedArcs η I → IsSeparatedArcs η' J →
        Tubes Set.univ (fun z => posAngle (z - x)) x r R (a * r) N I J) ∧
      (∀ {j : ℕ} (φ t r R : ℝ) (I J : Fin j → AngleArc),
        0 < r → 2 * r ≤ R → R ≤ 256 * r →
        IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
        let x := Complex.exp (φ * Complex.I) * (t : ℂ)
        Tubes (rotHalfPlane φ) (fun z => posAngle (coord φ (z - x))) x r R (a * r) N I J) := by
  let ε := min (min η η') 1
  have he : 0 < ε := lt_min (lt_min hη hη') zero_lt_one
  have he₁ : ε ≤ 1 := min_le_right _ _
  have hei : ε ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have heo : ε ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  let a := ε / 200000
  have ha : 0 < a := by unfold a; positivity
  have hae : 200000 * a ≤ ε := by unfold a; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2057 * 256 / a)
  have hN₀ : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hmesh : 2057 * 256 ≤ a * N := by
    rw [mul_comm a]
    exact ((div_lt_iff₀ ha).mp hN).le
  refine ⟨a, N, ha, by linarith, ?_, ?_⟩
  · intro j x r R I J hr hrR hR hI hJ
    have h := tubes_of_windows (φ := 0) (x := x) (H := Set.univ) (I := I) (J := J)
      hr hrR hR he he₁ ha hae hN₀ hmesh
      (fun i => hei.trans (hI.2.1 i)) (fun i => heo.trans (hJ.2.1 i))
      (ordered hη hI.2.2.1) (ordered hη' hJ.2.2.1) (fun _ => Set.subset_univ _)
    simpa [coord] using h
  · intro j φ t r R I J hr hrR hR hI hJ
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    have hi (i) := hei.trans (hI.2.1 i).2.2
    have ho (i) := heo.trans (hJ.2.1 i).2.2
    refine tubes_of_windows (φ := φ) (x := x) hr hrR hR he he₁ ha hae hN₀ hmesh hi ho
      (ordered hη hI.2.2) (ordered hη' hJ.2.2) ?_
    intro i z hz
    have hπ : (window (I i) (J i) r ‖z - x‖).hi ≤ Real.pi := by
      have hiπ : (I i).hi ≤ Real.pi := by linarith [(hI.2.1 i).2.1]
      have hoπ : (J i).hi ≤ Real.pi := by linarith [(hJ.2.1 i).2.1]
      exact (blend_mono (weight_mem r _) hiπ hoπ).trans (blend_const _ _).le
    have hx : 0 ≤ (coord φ x).im := (on_boundary φ t).ge
    exact (tube_subset_halfSector hr le_rfl (window_width (hi i) (ho i) r ‖z - x‖)
      he hπ hx (show z ∈ _ from hz)).1

end PercolationRSW.RadialArm
