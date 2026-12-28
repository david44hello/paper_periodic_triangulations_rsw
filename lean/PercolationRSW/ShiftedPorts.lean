-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PortSpec
public import PercolationRSW.QuadLandings

@[expose] public section

/-!
# Extension from four independently shifted ports

Each joining circuit and its outgoing crossing use the actual angle of the
port. The four old paths remain available under changes toward one color
in its two regions because the paths of the other color avoid those regions.
After gluing we land each path separately in the induced quadrilateral.
Paths of the same color are free to meet.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.Garban.Grid.Ports

open MeasureTheory PeriodicTriangulation SimpleGraph QuadDisk
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R s δ a : ℝ} {x y z : ℂ} {ω : T.V → Bool}
  {i k : Fin 4} {α : Fin 4 → ℝ} {c : Bool} {v : T.V} {l : List T.V}

namespace Shifted

open ArmSeparation

/-! ### Geometry in the frame of a shifted port -/

def tube (x : ℂ) (R s : ℝ) (a : ℝ) : Set ℂ :=
  RadialArm.tube a (point x R a) (s/2) (s/32)

def region (x : ℂ) (R s : ℝ) (a : ℝ) : Set ℂ :=
  openDisk (point x R a) (2*s) ∪ tube x R s a

private lemma point_sub (a : ℝ) (z x : ℂ) (R : ℝ) :
    RadialArm.coord a (z - point x R a) = RadialArm.coord a (z-x) - ((R/8 : ℝ) : ℂ) := by
  rw [point, ← sub_sub, RadialArm.coord, RadialArm.coord,
    mul_sub, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private lemma point_norm (a : ℝ) (x : ℂ) (hR : 0 < R) :
    ‖point x R a - x‖ = R/8 := by
  rw [point, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma in_tube (h : z ∈ tube x R s a) :
    s/2/4 ≤ (RadialArm.coord a (z - point x R a)).re ∧ |(RadialArm.coord a (z - point x R a)).im| ≤ s/32 := by
  exact h

private lemma region_tube (hp : 0 < s) (hs : s ≤ R/8192) :
    region x R s a ⊆ RadialArm.tube a x (R/4) (2*s) := by
  intro z hz
  change R/4/4 ≤ (RadialArm.coord a (z-x)).re ∧
    |(RadialArm.coord a (z-x)).im| ≤ 2*s
  rcases hz with hz | hz
  · change ‖z - point x R a‖ < 2*s at hz
    rw [← RadialArm.norm_coord a, point_sub] at hz
    have hx := (Complex.abs_re_le_norm _).trans hz.le
    have hy := (Complex.abs_im_le_norm _).trans hz.le
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hx
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hy
    exact ⟨by linarith, hy⟩
  · obtain ⟨hx, hy⟩ := in_tube hz
    rw [point_sub, Complex.sub_re, Complex.ofReal_re] at hx
    rw [point_sub, Complex.sub_im, Complex.ofReal_im, sub_zero] at hy
    exact ⟨by linarith, by linarith⟩

/-- The part of an outgoing tube close enough to meet an old arm is
already in the corresponding small disk. -/
theorem region_near (hp : 0 < s) (h : z ∈ region x R s a) (hz : ‖z-x‖ ≤ R/8 + s) :
    ‖z - point x R a‖ < 2*s := by
  rcases h with h | h
  · exact h
  obtain ⟨hx, hy⟩ := in_tube h
  rw [← RadialArm.norm_coord a] at hz
  have ht := (Complex.re_le_norm _).trans hz
  have ha : (RadialArm.coord a (z - point x R a)).re ≤ s := by
    rw [point_sub, Complex.sub_re, Complex.ofReal_re]
    linarith
  rw [← RadialArm.norm_coord a]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [abs_of_nonneg (show 0 ≤ (RadialArm.coord a (z - point x R a)).re by linarith)]
  linarith

private lemma frame_angle (i : Fin 4) (z : ℂ) :
    frame i z = RadialArm.coord (angle i) z := by
  rw [frame_eq_coord]
  by_cases h : i = 3
  · subst i
    have he : angle 3 = axisAngle 3 + 2 * Real.pi := by
      norm_num [angle, axisAngle]
      ring
    rw [he, RadialArm.coord, RadialArm.coord, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, add_mul, neg_add, Complex.exp_add, Complex.exp_neg
        ((2 : ℂ) * Real.pi * Complex.I), Complex.exp_two_pi_mul_I, inv_one, mul_one]
  · have he : angle i = axisAngle i := by
      fin_cases i <;> first | exact (h rfl).elim | norm_num [angle, axisAngle]
      ring
    rw [he]

/-- Perturbing the angle by at most 1/1024 changes either coordinate
by at most one part in 1024 of the radial distance. -/
private lemma frame_error (ha : near i a) (z : ℂ) :
    ‖frame i z - RadialArm.coord a z‖ ≤ ‖z‖ / 1024 := by
  have h : Complex.exp (-(angle i * Complex.I)) - Complex.exp (-(a * Complex.I)) =
      (Complex.exp (Complex.I * ((a - angle i : ℝ) : ℂ)) - 1) *
        Complex.exp (-(a * Complex.I)) := by
    rw [sub_mul, ← Complex.exp_add, Complex.ofReal_sub, one_mul]
    ring_nf
  rw [frame_angle, RadialArm.coord, RadialArm.coord, ← sub_mul, h, norm_mul, norm_mul,
    ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have he : ‖Complex.exp (Complex.I * ((a - angle i : ℝ) : ℂ)) - 1‖ ≤ 1/1024 := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha.1)]
    linarith [ha.2]
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (by ring)

theorem region_sector (hp : 0 < s) (hs : s ≤ R/8192) (ha : near i a)
    (h : z ∈ region x R s a) : sector i (z-x) ∧ 0 < ‖z-x‖ := by
  obtain ⟨hx, hy⟩ := region_tube hp hs h
  have hn := Complex.norm_le_abs_re_add_abs_im (RadialArm.coord a (z-x))
  rw [RadialArm.norm_coord, abs_of_nonneg (show 0 ≤ (RadialArm.coord a (z-x)).re by linarith)]
    at hn
  have hl := Complex.re_le_norm (RadialArm.coord a (z-x))
  rw [RadialArm.norm_coord] at hl
  have hr := (Complex.abs_re_le_norm _).trans (frame_error ha (z-x))
  have hi := (Complex.abs_im_le_norm _).trans (frame_error ha (z-x))
  rw [Complex.sub_re, abs_le] at hr
  rw [Complex.sub_im, abs_le] at hi
  have hb := abs_le.mp hy
  have ht : |(frame i (z-x)).im| ≤ 2*s + ‖z-x‖/1024 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sector_iff]
  constructor <;> linarith

private lemma transverse (h : sector i z) :
    if word4Alt i then 8 * |z.im| ≤ |z.re| else 8 * |z.re| ≤ |z.im| := by
  fin_cases i
  · exact le_trans (show 8 * |z.im| ≤ z.re from h) (le_abs_self _)
  · exact le_trans (show 8 * |z.re| ≤ z.im from h) (le_abs_self _)
  · exact le_trans (show 8 * |z.im| ≤ -z.re from h) (neg_le_abs _)
  · exact le_trans (show 8 * |z.re| ≤ -z.im from h) (neg_le_abs _)

/-- Only different colors need disjoint supports. -/
theorem regions_apart (hp : 0 < s) (hs : s ≤ R/8192) (hα : ∀ i, near i (α i))
    (hik : word4Alt i ≠ word4Alt k) :
    Disjoint (region x R s (α i)) (region x R s (α k)) := by
  apply Set.disjoint_left.mpr
  intro z hi hk
  obtain ⟨h₁, hn⟩ := region_sector hp hs (hα i) hi
  have h₂ := (region_sector hp hs (hα k) hk).1
  have ht := hn.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re, Complex.sub_im] at ht
  have he := transverse h₁
  have hf := transverse h₂
  cases h : word4Alt i <;> cases h' : word4Alt k <;> simp [h, h'] at hik he hf <;> linarith

/-! ### Supports and Harris monotonicity on each color's sites -/

def extra (T : PeriodicTriangulation) (x : ℂ) (R s : ℝ) (α : Fin 4 → ℝ) (i : Fin 4) : Set (T.V → Bool) :=
  AnnulusCircuitEvent T (word4Alt i) (point x R (α i)) s (2*s) ∩
    RadialArm.event T (tube x R s (α i)) (word4Alt i) (point x R (α i)) (s/2) (2*R)

def sites (T : PeriodicTriangulation) (x : ℂ) (R s : ℝ) (α : Fin 4 → ℝ) (i : Fin 4) : Finset T.V :=
  T.annulusVertsFinset (point x R (α i)) s (2*s) ∪
    RadialArm.sites T (tube x R s (α i)) (point x R (α i)) (s/2) (2*R)

private lemma avoids (hm : 64 * T.dMax ≤ s) (hscale : r ≤ R)
    (ha : IsArmIn T Set.univ c x (r/8) (R/8) ω l)
    (hv : v ∈ l) (hd : 2*s ≤ ‖T.pos v - point x R a‖) :
    T.pos v ∉ region x R s a := by
  intro h
  have hh := (ha.vertex_bound (by linarith) hv).2
  exact hd.not_gt (region_near (by linarith [T.dMax_pos]) h (by linarith [T.dMax_pos]))

private lemma sites_inside (h : v ∈ sites T x R s α i) : T.pos v ∈ region x R s (α i) := by
  rcases Finset.mem_union.mp h with h | h
  · exact Or.inl (Finset.mem_filter.mp h).2.2
  · exact Or.inr (Finset.mem_filter.mp h).2

private lemma sites_disjoint (hp : 0 < s) (hs : s ≤ R/8192) (hα : ∀ i, near i (α i))
    (hik : word4Alt i ≠ word4Alt k) :
    Disjoint (sites T x R s α i) (sites T x R s α k) :=
  Finset.disjoint_left.mpr fun _ hi hk => Set.disjoint_left.mp (regions_apart hp hs hα hik)
    (sites_inside hi) (sites_inside hk)

private lemma extra_dep (hp : 0 < s) (hs : s ≤ R/8192) :
    DependsOnFinset (extra T x R s α i) (sites T x R s α i) := by
  intro ω σ h
  exact and_congr (dependsOnFinset_annulusCircuit _ _ _ _ _ ω σ
    fun v hv => h v (Finset.mem_union_left _ hv))
    (RadialArm.depends (by linarith : s/2 ≤ 2*R) ω σ fun v hv =>
      h v (Finset.mem_union_right _ hv))

private lemma isolated_dep (hw : r/8 + T.dMax ≤ R/8) :
    DependsOnFinset (isolated T x r R s α)
      (T.annulusVertsFinset x (r/8 - T.dMax) (R/8 + T.dMax)) := by
  intro ω σ he
  simp only [isolated, Set.mem_ofPred_eq, ArmLanding.arm_congr hw he]

/-- Changing sites toward color c only in regions of that color
preserves the shorter tuple with its original witnesses. -/
theorem isolated_preserves (hm : 64 * T.dMax ≤ s) (hscale : r ≤ R)
    {P : Finset T.V} (hP : ∀ v ∈ P, ∃ k, word4Alt k = c ∧ T.pos v ∈ region x R s (α k))
    (ξ : T.V → Bool) : Annular.Preserves c (sectionOn P ξ (isolated T x r R s α)) := by
  rintro σ τ he ⟨paths, ha, hd, hnear, hfar⟩
  refine ⟨paths, ?_, hd, hnear, hfar⟩
  intro i
  obtain ⟨hn, hnd, hw, hc, hi, hu, hv⟩ := ha i
  refine ⟨hn, hnd, hw, ?_, hi, hu, hv⟩
  intro z hz
  have h : (if z ∈ P then σ z else ξ z) = word4Alt i := (hc z hz).1
  refine ⟨?_, Set.mem_univ _⟩
  change (if z ∈ P then τ z else ξ z) = word4Alt i
  by_cases hmem : z ∈ P
  · obtain ⟨k, hk, hr⟩ := hP z hmem
    have hik : word4Alt i = word4Alt k := by
      by_contra hne
      exact avoids hm hscale (ha i) hz (hfar i k hne z hz) hr
    rw [ite_eq_left hmem, hik, hk] at h ⊢
    exact he z h
  · rw [ite_eq_right hmem] at h ⊢
    exact h

private theorem pair_dep (hp : 0 < s) (hs : s ≤ R/8192) (i k : Fin 4) :
    DependsOnFinset (extra T x R s α i ∩ extra T x R s α k)
      (sites T x R s α i ∪ sites T x R s α k) := by
  intro ω σ h
  exact and_congr (extra_dep hp hs ω σ fun v hv => h v (Finset.mem_union_left _ hv))
    (extra_dep hp hs ω σ fun v hv => h v (Finset.mem_union_right _ hv))

private theorem pair_preserves (hm : 64 * T.dMax ≤ s) (hscale : r ≤ R)
    (hi : word4Alt i = c) (hk : word4Alt k = c) (ξ : T.V → Bool) :
    Annular.Preserves c (sectionOn (sites T x R s α i ∪ sites T x R s α k) ξ
      (isolated T x r R s α)) := by
  apply isolated_preserves hm hscale _ ξ
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact ⟨i, hi, sites_inside h⟩
  · exact ⟨k, hk, sites_inside h⟩

/-! ### Joining each arm separately to its side -/

/-- Connect through the separating circuit, retaining the exact domain
restriction on the joined walk. -/
private theorem join {a b u w : T.V} {U : Set ℂ}
    (p : T.G.Walk a b) (q : T.G.Walk u w)
    (ha : 2*s ≤ ‖T.pos a - y‖) (hb : ‖T.pos b - y‖ < s)
    (hu : ‖T.pos u - y‖ < s) (hw : 2*s ≤ ‖T.pos w - y‖)
    (hp : ∀ z ∈ p.support, ω z = c ∧ T.pos z ∈ U)
    (hq : ∀ z ∈ q.support, ω z = c ∧ T.pos z ∈ U)
    (hin : openDisk y (2*s) ⊆ U)
    (hc : ω ∈ AnnulusCircuitEvent T c y s (2*s)) :
    ∃ t : T.G.Walk a w, ∀ z ∈ t.support, ω z = c ∧ T.pos z ∈ U := by
  obtain ⟨l, hn, hnd, hadj, hcol, hsep⟩ := hc
  obtain ⟨v, cycle, _, hmem, htrace⟩ := Frame.close_cycle (T := T) (l := l) ⟨hn, hnd, hadj⟩
  have meet {m n : T.V} (t : T.G.Walk m n) (hm : ‖T.pos m - y‖ < s)
      (hn' : 2*s ≤ ‖T.pos n - y‖) : ∃ z ∈ cycle.support, z ∈ t.support := by
    have hmn : n ≠ m := by rintro rfl; linarith [norm_nonneg (T.pos n - y)]
    have h : Separates T {n} {m} {m} cycle := by
      intro i hi j hj γ hγ h₀ h₁
      obtain rfl := Finset.mem_singleton.mp hi
      obtain rfl := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hj).1
      obtain ⟨r, hr, k, hk⟩ := hsep γ hγ (by rw [h₀]; exact hm)
        (by rw [h₁]; exact hn'.not_gt)
      refine ⟨r, hr, htrace _ ?_⟩
      refine ⟨⟨k.val, by simp⟩, ?_⟩
      simpa only [List.getElem_map, List.length_map] using hk
    exact h.meet (Finset.Subset.refl _) (by simp) (by simp [hmn]) t
  obtain ⟨z, hz, hzp⟩ := meet p.reverse hb ha
  obtain ⟨z', hz', hzq⟩ := meet q hu hw
  have hzp' : z ∈ p.support := by simpa using hzp
  have color (b : T.V) (hb : b ∈ cycle.support) : ω b = c ∧ T.pos b ∈ U := by
    have h := hcol b (hmem b hb)
    exact ⟨h.1, hin h.2.2⟩
  refine ⟨(p.takeUntil z hzp').append (((cycle.takeUntil z hz).reverse.append
    (cycle.takeUntil z' hz')).append (q.dropUntil z' hzq)), ?_⟩
  intro b hb
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hb
  rcases hb with h | ((h | h) | h)
  · exact hp _ (p.support_takeUntil_subset_support hzp' h)
  · exact color _ (cycle.support_takeUntil_subset_support hz h)
  · exact color _ (cycle.support_takeUntil_subset_support hz' h)
  · exact hq _ (q.support_dropUntil_subset_support hzq h)

private theorem extend_one (hr : 20 * T.dMax ≤ r) (hscale : 4*r ≤ R)
    (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/8192)
    (ha : IsArmIn T Set.univ (word4Alt i) x (r/8) (R/8) ω l)
    (hb : ∀ v ∈ l.getLast?, ‖T.pos v - point x R (α i)‖ < s)
    (he : ω ∈ extra T x R s α i) :
    ω ∈ RadialArm.event T ((T.pos '' {z | z ∈ l}) ∪ region x R s (α i))
      (word4Alt i) x (r/4) R := by
  have hR : 0 < R := by linarith [T.dMax_pos]
  have hport := point_norm (α i) x hR
  obtain ⟨hn, _, hw, hc, _, ⟨a, hadj, hstart⟩, _⟩ := ha
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l hne hw
  have h₀ : ‖T.pos (l.head hne) - x‖ < r/4 := by
    rw [List.head_eq_getElem]
    linarith [(Annular.near_bound hadj x).2, T.dMax_pos]
  have h₁ : 2*s ≤ ‖T.pos (l.head hne) - point x R (α i)‖ := by
    have ht := norm_sub_le (T.pos (l.head hne) - x) (T.pos (l.head hne) - point x R (α i))
    rw [sub_sub_sub_cancel_left] at ht
    linarith
  obtain ⟨hcir, k, ⟨hkn, _, hkw, hkc, _⟩, hki, hko⟩ := he
  have hk : k ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨q, hq⟩ := walk_of_isVertexWalk k hk hkw
  have h₂ := hki _ (List.head?_eq_some_head hk)
  have h₃ := hko _ (List.getLast?_eq_some_getLast hk)
  have h₄ : R ≤ ‖T.pos (k.getLast hk) - x‖ := by
    have ht := norm_sub_le (T.pos (k.getLast hk) - x) (point x R (α i) - x)
    rw [sub_sub_sub_cancel_right] at ht
    linarith
  obtain ⟨t, ht⟩ := join (U := T.pos '' {z | z ∈ l} ∪ region x R s (α i)) p q h₁
    (hb _ (List.getLast?_eq_some_getLast hne)) (by linarith [T.dMax_pos]) (by linarith)
    (by rw [hp]; exact fun z hz => ⟨(hc z hz).1, Or.inl ⟨z, hz, rfl⟩⟩)
    (by rw [hq]; exact fun z hz => ⟨(hkc z hz).1, Or.inr (Or.inr (hkc z hz).2)⟩)
    (fun _ h => Or.inr (Or.inl h)) hcir
  exact RadialArm.of_walk t (by linarith) ht h₀ h₄

/-- No pairwise disjointness is needed after adding the circuits
and the outgoing arms. -/
theorem glue (hR : 2*T.dMax ≤ R) (hr : 20*T.dMax ≤ r) (hscale : 6*r ≤ R)
    (hδ : δ ≤ 1/5) (j : Fin (size r R)) (hx : ‖x - center r R j‖ + T.dMax ≤ r/20)
    (hm : 64*T.dMax ≤ s) (hs : s ≤ R/8192) (hα : ∀ i, near i (α i))
    (h : ω ∈ isolated T x r R s α) (he : ∀ i, ω ∈ extra T x R s α i) :
    ω ∈ (quad T hR).EB r δ j ∩ (quad T hR).EW r δ j := by
  obtain ⟨paths, ha, _, hb, _⟩ := h
  have hr' : 0 < r := by linarith [T.dMax_pos]
  have landOne (i : Fin 4) : view (T := T) (word4Alt i) ω ∈ Cluster.crossing T.G
      (quad T hR).disk (side T (R/2) (exterior T R i)) ((quad T hR).core r δ j) := by
    obtain ⟨k, ⟨n, hnd, hw, hc, hi, hu, hv⟩, _⟩ :=
      extend_one hr (by linarith) hm hs (ha i) (hb i) (he i)
    refine arm_lands (l := k) hR hr' hscale hδ j hx
      ⟨n, hnd, hw, fun v hv => ⟨(hc v hv).1, trivial⟩, hi, hu, hv⟩ ?_
    intro v hmem hfar
    rcases (hc v hmem).2 with ⟨u, hu, heq⟩ | hreg
    · obtain rfl := T.pos_injective heq
      have hupper := ((ha i).vertex_bound (by linarith) hu).2
      exfalso
      linarith
    · exact (region_sector (by linarith [T.dMax_pos]) hs (hα i) hreg).1
  exact ⟨⟨landOne 2, landOne 0⟩, landOne 3, landOne 1⟩

/-! ### Uniform cost of the joining events -/

/-- Realize the final Corridors object with no assumed gluing or
monotonicity. The input q is a single-color circuit and tube bound. -/
theorem corridors_of_bounds {q : ℝ}
    (hQ : 2*T.dMax ≤ R) (hr : 20*T.dMax ≤ r) (hscale : 6*r ≤ R)
    (hδ : δ ≤ 1/5) (j : Fin (size r R)) (hx : ‖x - center r R j‖ + T.dMax ≤ r/20)
    (hm : 64*T.dMax ≤ s) (hs : s ≤ R/8192) (hα : ∀ i, near i (α i))
    (hb : ∀ i, Annular.Bound halfParam (word4Alt i) (extra T x R s α i) q) :
    ∃ e : Corridors T (isolated T x r R s α) ((quad T hQ).EB r δ j ∩ (quad T hQ).EW r δ j),
      q ^ 4 ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  have hp : 0 < s := by linarith [T.dMax_pos]
  have hR : r ≤ R := by linarith [T.dMax_pos]
  have hB : Annular.Bound halfParam true (extra T x R s α 0 ∩ extra T x R s α 2) (q*q) :=
    (hb 0).inter (hb 2)
  have hW : Annular.Bound halfParam false (extra T x R s α 1 ∩ extra T x R s α 3) (q*q) :=
    (hb 1).inter (hb 3)
  have hdis : Disjoint (sites T x R s α 0 ∪ sites T x R s α 2)
      (sites T x R s α 1 ∪ sites T x R s α 3) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨sites_disjoint hp hs hα (by decide), sites_disjoint hp hs hα (by decide)⟩,
      sites_disjoint hp hs hα (by decide), sites_disjoint hp hs hα (by decide)⟩
  refine ⟨⟨_, _, _, _, _, isolated_dep (by linarith), pair_dep hp hs 0 2, pair_dep hp hs 1 3,
    hdis, hB.mono.upper, hW.mono.lower,
    fun ξ => (pair_preserves (i := 0) (k := 2) hm hR rfl rfl ξ).upper,
    fun ξ => (pair_preserves (i := 1) (k := 3) hm hR rfl rfl ξ).lower, ?_⟩, ?_⟩
  · rintro ω ⟨⟨h, h₀, h₂⟩, h₁, h₃⟩
    apply glue hQ hr hscale hδ j hx hm hs hα h
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · rw [show q^4 = q*q*(q*q) by ring]
    exact mul_le_mul hB.lower hW.lower hW.nn measureReal_nonneg

private theorem extra_bound {q d : ℝ} (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/8192)
    (hq : 0 < q) (hd : 0 < d)
    (hcir : d ≤ T.critMeasure.real (AnnulusCircuitEvent T (word4Alt i) (point x R (α i)) s (2*s)))
    (hrect : q ≤ T.critMeasure.real (RadialArm.crossing T (word4Alt i)
      (α i) (point x R (α i)) (s/2) (2*R) (s/32))) :
    Annular.Bound halfParam (word4Alt i) (extra T x R s α i) (d*q) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hab : s/2 ≤ 2*R := by linarith [T.dMax_pos]
  refine (Annular.circuit_bound hd.le hcir).inter
    ⟨fun _ _ he h => RadialArm.preserves he h, ⟨_, RadialArm.depends hab⟩, hq.le, ?_⟩
  exact hrect.trans (measureReal_mono (μ := T.critMeasure)
    (RadialArm.crossing_subset_tube (by linarith) (by linarith) hab))


/-- One circuit and one rectangular crossing suffice at each port,
uniformly over all angles and centers. -/
theorem uniform_bounds (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η)
    (hsmall : η ≤ 1/8192) :
    ∃ q L : ℝ, 0 < q ∧ 1 ≤ L ∧ ∀ {R : ℝ}, L ≤ R → 64*T.dMax ≤ η*R ∧
      ∀ (x : ℂ) (α : Fin 4 → ℝ) (i : Fin 4),
        Annular.Bound halfParam (word4Alt i) (extra T x R (η*R) α i) q := by
  obtain ⟨c, b, d, hc, _, hrect, hd, _, hcir⟩ := hrs
  let ρ := 64/η
  let M := max (64*T.dMax) (max (3*b 7) (32*b ρ))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hq := (hc ρ hρ).1
  refine ⟨d * c ρ, max 1 (M/η), mul_pos hd hq, le_max_left _ _, ?_⟩
  intro R hR
  have hR' : 1 ≤ R := (le_max_left _ _).trans hR
  have hM : M ≤ η*R := by
    rw [mul_comm η R, ← div_le_iff₀ hη]
    exact (le_max_right _ _).trans hR
  obtain ⟨hm, h₁, h₂⟩ := (show 64*T.dMax ≤ η*R ∧ 3*b 7 ≤ η*R ∧ 32*b ρ ≤ η*R by
    simpa only [M, max_le_iff] using hM)
  have hs : η*R ≤ R/8192 := by
    linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R by linarith)]
  refine ⟨hm, ?_⟩
  intro x α i
  apply extra_bound hm hs hq hd (hcir _ _ _ h₁)
  have hbox := hrect ρ (α i) (η*R/32)
    (RadialArm.center (α i) (point x R (α i)) (η*R/2) (2*R)) hρ (by linarith)
  rw [show ρ*(η*R/32) = 2*R by unfold ρ; field_simp; ring] at hbox
  cases word4Alt i
  · exact hbox.2.2.1
  · exact hbox.1

end Shifted

/-- Four isolated incoming arms suffice for the two core-connection
events. The constant and threshold are uniform over the ports, the
nearby maximizing center, the grid box and the protected thickness. -/
theorem landing {η : ℝ} (hrs : AllScalesRSWStatement T) (hη : 0 < η) (hs : η ≤ 1/8192) :
    ∃ q s₀ : ℝ, 0 < q ∧ 1 ≤ s₀ ∧ ∀ {r R δ : ℝ} (hR : 2*T.dMax ≤ R),
      s₀ ≤ r → 256*r ≤ R → δ ≤ 1/5 →
        ∀ (j : Fin (size r R)) (x : ℂ) (α : Fin 4 → ℝ),
          ‖x - center r R j‖ ≤ T.dLambda → (∀ i, near i (α i)) →
            q * T.critMeasure.real (isolated T x r R (η*R) α) ≤
              T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j) := by
  obtain ⟨p, L, hp, hL, h⟩ := Shifted.uniform_bounds hrs hη hs
  refine ⟨p^4, max L (20*(T.dLambda + T.dMax)), pow_pos hp _, hL.trans (le_max_left _ _), ?_⟩
  intro r R δ hR hr hscale hδ j x α hx hα
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  have hr' := hL.trans hr₁
  obtain ⟨hm, hb⟩ := h (show L ≤ R by linarith)
  have hnear : ‖x - center r R j‖ + T.dMax ≤ r/20 := by linarith
  have hm' : 20*T.dMax ≤ r := by linarith [norm_nonneg (x - center r R j)]
  have hs' : η*R ≤ R/8192 := by
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ R by linarith)]
  obtain ⟨e, he⟩ := Shifted.corridors_of_bounds hR hm' (by linarith) hδ j hnear hm hs' hα (hb x α)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans (e.prob halfParam)

end

end PercolationRSW.Garban.Grid.Ports
