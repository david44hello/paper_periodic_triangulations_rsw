-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.QuadDisk
public import PercolationRSW.ArmRecoding
public import PercolationRSW.OneArmJoin

@[expose] public section

/-!
# Landing the four arms of Proposition 2.18

The arms are indexed east, north, west, south. They are unrestricted inside
the circle of radius R/4. Beyond it we prescribe narrow sectors relative to
the grid center. We stop each walk at the last site before its first exit
from the actual induced disk. This also works at the top and bottom, where
the disk can extend beyond the square.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.Garban.Grid.QuadDisk

open MeasureTheory PeriodicTriangulation SimpleGraph
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R δ : ℝ} {ω : T.V → Bool} {x z : ℂ}
  {i : Fin 4} {v : T.V}

/-- Narrow closed cones in displacement coordinates. -/
def sector (i : Fin 4) (z : ℂ) : Prop :=
  ![8 * |z.im| ≤ z.re, 8 * |z.re| ≤ z.im, 8 * |z.im| ≤ -z.re, 8 * |z.re| ≤ -z.im] i

/-- Four disjoint alternating arms with prescribed directions in the outer
part of the annulus. Both endpoint conventions are those of IsArmIn. -/
def sectorArms (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ l : Fin 4 → List T.V,
    (∀ i, IsArmIn T Set.univ (word4Alt i) x (r/4) R ω (l i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
    ∀ i, ∀ v ∈ l i, R/4 ≤ ‖T.pos v - x‖ → sector i (T.pos v - x)}

/-- The weaker bounds actually needed for cutting a walk. -/
def lane (R : ℝ) (i : Fin 4) (z : ℂ) : Prop :=
  ![-R/4 ≤ z.re ∧ |z.im| ≤ R/4, -R/4 ≤ z.im ∧ |z.re| ≤ R/4,
    z.re ≤ R/4 ∧ |z.im| ≤ R/4, z.im ≤ R/4 ∧ |z.re| ≤ R/4] i

theorem lane_of_small (h : ‖z‖ ≤ R/4) : lane R i z := by
  have hx := (Complex.abs_re_le_norm _).trans h
  have hy := (Complex.abs_im_le_norm _).trans h
  fin_cases i
  · exact ⟨by linarith [(abs_le.mp hx).1], hy⟩
  · exact ⟨by linarith [(abs_le.mp hy).1], hx⟩
  · exact ⟨(abs_le.mp hx).2, hy⟩
  · exact ⟨(abs_le.mp hy).2, hx⟩

theorem lane_of_sector (hz : ‖z‖ ≤ 2 * R) (hs : sector i z) : lane R i z := by
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  have hR := (norm_nonneg z).trans hz
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  fin_cases i
  · change 8 * |z.im| ≤ z.re at hs
    exact ⟨by linarith [abs_nonneg z.im], by linarith⟩
  · change 8 * |z.re| ≤ z.im at hs
    exact ⟨by linarith [abs_nonneg z.re], by linarith⟩
  · change 8 * |z.im| ≤ -z.re at hs
    exact ⟨by linarith [abs_nonneg z.im], by linarith⟩
  · change 8 * |z.re| ≤ -z.im at hs
    exact ⟨by linarith [abs_nonneg z.re], by linarith⟩

/-- Exterior labels used in the definition of the four sides. -/
def exterior (T : PeriodicTriangulation) (R : ℝ) : Fin 4 → T.V → Prop :=
  ![east T (R/2), Escape T (R/2) 1, west T (R/2), Escape T (R/2) (-1)]

private lemma center_bounds (hr : 0 < r) (hR : 0 ≤ R) (j : Fin (size r R))
    (hx : ‖x - center r R j‖ ≤ r/2) : |x.re| ≤ R/6 ∧ |x.im| ≤ R/6 := by
  let ij : Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm j
  have h (k : Fin (width r R)) {a : ℝ} (ha : |a - coord r R k.val| ≤ r/2) : |a| ≤ R/6 := by
    have hi : (k : ℝ) + 1 ≤ (width r R : ℝ) := by exact_mod_cast k.isLt
    have hw : (width r R : ℝ) ≤ R / (3 * r) := Nat.floor_le (by positivity)
    have hkr := (le_div_iff₀ (by positivity : 0 < 3*r)).mp (hi.trans hw)
    rw [abs_le, coord] at ha
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) hr.le]
  exact ⟨h ij.1 ((Complex.abs_re_le_norm _).trans hx),
    h ij.2 ((Complex.abs_im_le_norm _).trans hx)⟩

private lemma lane_outside (hm : 32 * T.dMax ≤ R)
    (hc : |x.re| ≤ R/6 ∧ |x.im| ≤ R/6) (h : lane R i (T.pos v - x))
    (hf : R - T.dMax ≤ ‖T.pos v - x‖) : v ∉ disk T (R/2) := by
  intro hd
  obtain ⟨ha, hb⟩ := disk_bounds (by linarith [T.dMax_pos]) hd
  have hx : |(T.pos v - x).re| ≤ R/2 + R/6 := by
    rw [Complex.sub_re]
    exact (abs_sub _ _).trans (add_le_add ha hc.1)
  have hy : |(T.pos v - x).im| ≤ R/2 + T.dMax + R/6 := by
    rw [Complex.sub_im]
    exact (abs_sub _ _).trans (add_le_add hb hc.2)
  have ht := hf.trans (Complex.norm_le_abs_re_add_abs_im _)
  have small : |(T.pos v - x).im| ≤ R/4 ∨ |(T.pos v - x).re| ≤ R/4 := by
    fin_cases i
    · exact Or.inl h.2
    · exact Or.inr h.2
    · exact Or.inl h.2
    · exact Or.inr h.2
  rcases small with h' | h' <;> linarith [T.dMax_pos]

/-- An exit in one of the four lanes has the correct exterior label.
For a vertical exit, membership in the strip and the definition of the
disk force one of the two escape predicates. -/
theorem lane_exit (hR : 2 * T.dMax ≤ R)
    (hc : |x.re| ≤ R/6 ∧ |x.im| ≤ R/6) (h : lane R i (T.pos v - x))
    (hn : ∃ w, T.G.Adj v w) (hd : v ∉ disk T (R/2)) : exterior T R i v := by
  have hr : 0 < R := by linarith [T.dMax_pos]
  have hx := abs_le.mp hc.1
  have hy := abs_le.mp hc.2
  have ha : T.dMax ≤ R/2 := by linarith
  have sq (hr' : |(T.pos v).re| ≤ R/2) (hi' : |(T.pos v).im| ≤ R/2) : False :=
    hd (square_subset ha hn hr' hi')
  have strip (hx' : |(T.pos v - x).re| ≤ R/4) : |(T.pos v).re| ≤ R/2 := by
    rw [Complex.sub_re, abs_le] at hx'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have height' (hy' : |(T.pos v - x).im| ≤ R/4) : |(T.pos v).im| ≤ R/2 := by
    rw [Complex.sub_im, abs_le] at hy'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  fin_cases i
  · change R/2 < (T.pos v).re
    have h' : -R/4 ≤ (T.pos v - x).re := h.1
    rw [Complex.sub_re] at h'
    exact lt_of_not_ge fun he => sq (abs_le.mpr ⟨by linarith, he⟩) (height' h.2)
  · change Escape T (R/2) 1 v
    have h' : -R/4 ≤ (T.pos v - x).im := h.1
    rw [Complex.sub_im] at h'
    by_contra he
    refine hd ((mem_disk ha).mpr ⟨hn, strip h.2, ?_, he⟩)
    rintro ⟨w, _, p, hp⟩
    linarith [(hp v p.start_mem_support).2]
  · change (T.pos v).re < -(R/2)
    have h' : (T.pos v - x).re ≤ R/4 := h.1
    rw [Complex.sub_re] at h'
    exact lt_of_not_ge fun hw => sq (abs_le.mpr ⟨hw, by linarith⟩) (height' h.2)
  · change Escape T (R/2) (-1) v
    have h' : (T.pos v - x).im ≤ R/4 := h.1
    rw [Complex.sub_im] at h'
    by_contra he
    refine hd ((mem_disk ha).mpr ⟨hn, strip h.2, he, ?_⟩)
    rintro ⟨w, _, p, hp⟩
    linarith [(hp v p.start_mem_support).2]

/-- Stop at the last in-domain site before the first exit. No part of the
walk after this exit needs to stay outside. -/
theorem first_exit {a : ℝ} {P : T.V → Prop} {u w : T.V}
    (p : T.G.Walk u w) (hu : u ∈ disk T a) (hw : w ∉ disk T a)
    (hcol : ∀ v ∈ p.support, ω v = true)
    (hex : ∀ v ∈ p.support, (∃ t, T.G.Adj v t) → v ∉ disk T a → P v) :
    Cluster.Connected T.G (disk T a) (side T a P) ω u := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons u v w e p ih =>
    have h₀ := hcol u (Walk.cons e p).start_mem_support
    have hsub : ∀ z ∈ p.support, z ∈ (Walk.cons e p).support :=
      fun _ hz => List.mem_cons_of_mem _ hz
    by_cases hv : v ∈ disk T a
    · obtain ⟨t, ht, q, hq⟩ := ih hv hw (fun z hz => hcol z (hsub z hz))
        (fun z hz => hex z (hsub z hz))
      refine ⟨t, ht, .cons e q, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨hu, h₀⟩
      · exact hq _ h
    · have he := hex v (hsub v p.start_mem_support) ⟨u, e.symm⟩ hv
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, v, he, e⟩, .nil, by simpa using And.intro hu h₀⟩

/-- A monochromatic walk starting close to a grid center and staying
in a lane supplies a connection to the corresponding side of the disk. -/
theorem walk_lands (hR : 2 * T.dMax ≤ R)
    (hr : 0 < r) (hscale : 6 * r ≤ R) (hδ : δ ≤ 1/5) (j : Fin (size r R))
    (hx : ‖x - center r R j‖ + T.dMax ≤ r/20) {u w : T.V} (p : T.G.Walk u w)
    (hu : ‖T.pos u - x‖ ≤ r/4 + T.dMax)
    (hw : R - T.dMax ≤ ‖T.pos w - x‖)
    (hcol : ∀ z ∈ p.support, ω z = word4Alt i)
    (hlane : ∀ z ∈ p.support, lane R i (T.pos z - x)) :
    view (T := T) (word4Alt i) ω ∈ Cluster.crossing T.G (quad T hR).disk
      (side T (R/2) (exterior T R i)) ((quad T hR).core r δ j) := by
  have hm : 20 * T.dMax ≤ r := by linarith [norm_nonneg (x - center r R j)]
  have hc := center_bounds (x := x) hr (by linarith : 0 ≤ R) j (by linarith [T.dMax_pos])
  have hn : ∃ z, T.G.Adj u z := by
    cases p with
    | nil => exfalso; linarith
    | cons e _ => exact ⟨_, e⟩
  have hrad : Frame.radius (T.pos u - center r R j) ≤ (1 - 2 * δ) * r / 2 := by
    have ht := norm_add_le (T.pos u - x) (x - center r R j)
    rw [sub_add_sub_cancel] at ht
    exact (Frame.radius_le _).trans (by linarith [mul_le_mul_of_nonneg_right hδ hr.le])
  have hd : u ∈ (quad T hR).disk := by
    have ha := (Complex.abs_re_le_norm _).trans hu
    have hb := (Complex.abs_im_le_norm _).trans hu
    rw [Complex.sub_re, abs_le] at ha
    rw [Complex.sub_im, abs_le] at hb
    apply quad_contains hR u hn
    · rw [abs_le]
      constructor <;> linarith [abs_le.mp hc.1]
    · rw [abs_le]
      constructor <;> linarith [abs_le.mp hc.2]
  refine ⟨u, (Frame.mem_square (Q := quad T hR) (δ := 2 * δ)).mpr ⟨hd, hrad⟩, ?_⟩
  refine first_exit p hd (lane_outside (by linarith) hc (hlane w p.end_mem_support) hw)
    ?_ (fun v hv => lane_exit hR hc (hlane v hv))
  intro v hv
  have hv' := hcol v hv
  cases h : word4Alt i <;> simp [view, flipConfig, hv', h]

/-- The endpoint witnesses in IsArmIn may be neighbors of the actual
endpoints. The core and the outer clearance absorb both errors. -/
theorem arm_lands (hR : 2 * T.dMax ≤ R)
    (hr : 0 < r) (hscale : 6 * r ≤ R) (hδ : δ ≤ 1/5) (j : Fin (size r R))
    (hx : ‖x - center r R j‖ + T.dMax ≤ r/20) {l : List T.V}
    (h : IsArmIn T Set.univ (word4Alt i) x (r/4) R ω l)
    (hs : ∀ v ∈ l, R/4 ≤ ‖T.pos v - x‖ → sector i (T.pos v - x)) :
    view (T := T) (word4Alt i) ω ∈ Cluster.crossing T.G (quad T hR).disk
      (side T (R/2) (exterior T R i)) ((quad T hR).core r δ j) := by
  have hwide : r/4 ≤ R := by linarith
  obtain ⟨hlen, _, hw, hc, _, ⟨u, hu, hu'⟩, _⟩ := id h
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨p, he⟩ := walk_of_isVertexWalk l hne hw
  apply walk_lands hR hr hscale hδ j hx p
  · rw [List.head_eq_getElem]
    have ha : ‖T.pos (l[0]'(by omega)) - T.pos u‖ ≤ T.dMax := by
      rcases hu with rfl | hu
      · simpa using T.dMax_nonneg
      · exact T.edge_dist_le_dMax hu.symm
    have ht := norm_add_le (T.pos (l[0]'(by omega)) - T.pos u) (T.pos u - x)
    rw [sub_add_sub_cancel] at ht
    linarith
  · exact (h.outer_bounds hwide (List.getLast?_eq_some_getLast hne)).2.1
  · rw [he]
    exact fun z hz => (hc z hz).1
  · rw [he]
    intro z hz
    rcases le_total ‖T.pos z - x‖ (R/4) with hsmall | hlarge
    · exact lane_of_small hsmall
    · exact lane_of_sector ((h.vertex_bound hwide hz).2.trans (by linarith)) (hs z hz hlarge)

/-- Enough room is left to move the center by one lattice diameter. -/
theorem sectorArms_subset_near (hR : 2 * T.dMax ≤ R)
    (hr : 0 < r) (hscale : 6 * r ≤ R) (hδ : δ ≤ 1/5) (j : Fin (size r R))
    (hx : ‖x - center r R j‖ + T.dMax ≤ r/20) :
    sectorArms T x r R ⊆ (quad T hR).EB r δ j ∩ (quad T hR).EW r δ j := by
  rintro ω ⟨l, hl, _, hs⟩
  have h (k : Fin 4) := arm_lands hR hr hscale hδ j hx (hl k) (hs k)
  exact ⟨⟨h 2, h 0⟩, h 3, h 1⟩

/-- The four restricted arms imply both core connection events on the
induced quadrilateral. No side contacts are required in the hypothesis. -/
theorem sectorArms_subset (hR : 2 * T.dMax ≤ R)
    (hr : 0 < r) (hm : 20 * T.dMax ≤ r) (hscale : 6 * r ≤ R)
    (hδ : δ ≤ 1/5) (j : Fin (size r R)) :
    sectorArms T (center r R j) r R ⊆ (quad T hR).EB r δ j ∩ (quad T hR).EW r δ j := by
  exact sectorArms_subset_near hR hr hscale hδ j (by rw [sub_self, norm_zero]; linarith)

/-- The landing inequality of Quad.Cover from the prescribed-sector
comparison, with the same constant for every allowed thickness. -/
theorem land (hR : 2 * T.dMax ≤ R)
    (hr : 0 < r) (hm : 20 * T.dMax ≤ r) (hscale : 6 * r ≤ R)
    (hδ : δ ≤ 1/5) (j : Fin (size r R)) {p : ℝ}
    (hp : p * alphaArm T halfParam word4Alt r R ≤
      T.critMeasure.real (sectorArms T (center r R j) r R)) :
    p * alphaArm T halfParam word4Alt r R ≤
      T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  exact hp.trans (measureReal_mono (sectorArms_subset hR hr hm hscale hδ j))

/-! ### Disjoint straight tubes at comparable radii -/

/-- Counterclockwise from east. The fourth angle uses the negative branch. -/
def axisAngle : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi, -(Real.pi / 2)]

/-- Longitudinal and transverse coordinates. -/
def frame (i : Fin 4) (z : ℂ) : ℂ :=
  ![z, ⟨z.im, -z.re⟩, -z, ⟨-z.im, z.re⟩] i

theorem frame_eq_coord (i : Fin 4) (z : ℂ) :
    frame i z = RadialArm.coord (axisAngle i) z := by
  fin_cases i
  · simp [frame, RadialArm.coord, axisAngle]
  · change (⟨z.im, -z.re⟩ : ℂ) = RadialArm.coord (Real.pi / 2) z
    rw [RadialArm.coord, Complex.ofReal_div, Complex.ofReal_ofNat, ← neg_mul, ← neg_div,
      Complex.exp_neg_pi_div_two_mul_I]
    apply Complex.ext <;> simp
  · change -z = RadialArm.coord Real.pi z
    rw [RadialArm.coord, Complex.exp_neg_pi_mul_I, neg_one_mul]
  · change (⟨-z.im, z.re⟩ : ℂ) = RadialArm.coord (-(Real.pi / 2)) z
    rw [RadialArm.coord, Complex.ofReal_neg, neg_mul, neg_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    apply Complex.ext <;> simp

theorem sector_iff : sector i z ↔ 8 * |(frame i z).im| ≤ (frame i z).re := by
  fin_cases i <;> simp [sector, frame]

private theorem disjoint_tubes {s : ℝ} (hs : s < r/4) (x : ℂ) :
    Pairwise fun i k => Disjoint (RadialArm.tube (axisAngle i) x r s)
      (RadialArm.tube (axisAngle k) x r s) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro z hi hk
  change r/4 ≤ (RadialArm.coord (axisAngle i) (z-x)).re ∧
    |(RadialArm.coord (axisAngle i) (z-x)).im| ≤ s at hi
  change r/4 ≤ (RadialArm.coord (axisAngle k) (z-x)).re ∧
    |(RadialArm.coord (axisAngle k) (z-x)).im| ≤ s at hk
  rw [← frame_eq_coord] at hi hk
  fin_cases i <;> fin_cases k <;> first
    | exact hik rfl
    | simp [frame, abs_le] at hi hk; linarith

private theorem tubes_subset {s : ℝ} (hr : 0 < r) (hs : s ≤ r/128) :
    (⋂ i, RadialArm.event T (RadialArm.tube (axisAngle i) x (r/4) s)
      (word4Alt i) x (r/4) R) ⊆ sectorArms T x r R := by
  intro ω h
  have path (i) := Set.mem_iInter.mp h i
  unfold RadialArm.event at path
  simp only [Set.mem_ofPred_eq] at path
  choose l hl _ _ using path
  have hm (i) (v) (hv : v ∈ l i) := (hl i).choose_spec.2.2.1 v hv
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hn, hnd, hw, hc, hi, ha, hb⟩ := hl i
    exact ⟨hn, hnd, hw, fun v hv => ⟨(hc v hv).1, Set.mem_univ _⟩, hi, ha, hb⟩
  · have hd := disjoint_tubes (show s < r/4/4 by linarith) x
    exact fun i k hik v hv hv' => Set.disjoint_left.mp (hd hik) (hm i v hv).2 (hm k v hv').2
  · intro i v hv _
    rw [sector_iff, frame_eq_coord]
    obtain ⟨h₁, h₂⟩ := (hm i v hv).2
    linarith

/-- The short-annulus corridor data, proved from four actual rectangular
crossings. The single aspect ratio 32768 allows R/r up to 256 even with
inner radius r/4 and the narrow cones above. -/
theorem short_corridors (hrs : AllScalesRSWStatement T) :
    ∃ q s₀ : ℝ, 0 < q ∧ 1 ≤ s₀ ∧
      ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → r ≤ R → R ≤ 256 * r →
        ∃ e : ArmSeparation.Corridors T Set.univ (sectorArms T x r R),
          q ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  obtain ⟨c, a, _, hc, _, box, _⟩ := hrs
  let s₀ := max 1 (32768 * max (a 32768) (2 * T.dMax))
  have hq := (hc 32768 (by norm_num)).1
  refine ⟨c 32768 ^ 4, s₀, pow_pos hq _, le_max_left _ _, ?_⟩
  intro x r R hr hR hshort
  let s := R / 32768
  have hr' : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hab : r/4 ≤ R := by linarith
  have hs : s ≤ r/128 := by unfold s; linarith
  have hmin : max (a 32768) (2 * T.dMax) ≤ s := by
    have h₁ := (le_max_right _ _).trans hr
    unfold s
    linarith
  have ha := (max_le_iff.mp hmin).1
  have hm := (max_le_iff.mp hmin).2
  have hd := disjoint_tubes (show s < r/4/4 by linarith) x
  obtain ⟨e, he⟩ := RadialArm.corridors_of_iInter halfParam hab hd
    (tubes_subset (T := T) (R := R) hr' hs)
  refine ⟨e, le_trans ?_ he.ge⟩
  refine RadialArm.iInter_lower hq.le hab hd ?_
  intro i
  have hcross := box 32768 (axisAngle i) s (RadialArm.center (axisAngle i) x (r/4) R)
    (by norm_num) ha
  rw [show 32768 * s = R by unfold s; ring] at hcross
  have h : c 32768 ≤ T.critMeasure.real
      (RadialArm.crossing T (word4Alt i) (axisAngle i) x (r/4) R s) := by
    cases word4Alt i
    · exact hcross.2.2.1
    · exact hcross.1
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  exact h.trans (measureReal_mono (μ := T.critMeasure)
    (RadialArm.crossing_subset_tube hm (by linarith) hab))

/-- In particular the full landing estimate at comparable radii uses
only all-scales rectangular RSW. -/
theorem short_land (hrs : AllScalesRSWStatement T) :
    ∃ p s : ℝ, 0 < p ∧ 1 ≤ s ∧ ∀ {r R δ : ℝ} (hR : 2 * T.dMax ≤ R),
      s ≤ r → 6 * r ≤ R → R ≤ 256 * r → δ ≤ 1/5 → ∀ j : Fin (size r R),
        p * alphaArm T halfParam word4Alt r R ≤
          T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j) := by
  obtain ⟨p, s, hp, hs, h⟩ := short_corridors hrs
  refine ⟨p, max s (20 * T.dMax), hp, hs.trans (le_max_left _ _), ?_⟩
  intro r R δ hR hr hscale hshort hδ j
  obtain ⟨ha, hm⟩ := max_le_iff.mp hr
  have hr' := zero_lt_one.trans_le (hs.trans ha)
  obtain ⟨e, he⟩ := h (center r R j) ha (by linarith) hshort
  have h₁ := e.prob halfParam
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  rw [probReal_univ, one_mul] at h₁
  exact land hR hr' hm hscale hδ j
    ((mul_le_of_le_one_right hp.le (alpha_le_one T word4Alt r R)).trans (he.trans h₁))

/-! ### From a same-center comparison to the supremum -/

/-- A comparison with ordinary arms at the *same* center suffices.
The lattice diameter is paid in the scale threshold only. -/
theorem land_of_comparison (hR : 2 * T.dMax ≤ R)
    (hr : 0 < r) (hm : 20 * (T.dLambda + T.dMax) ≤ r) (hscale : 6 * r ≤ R)
    (hδ : δ ≤ 1/5) (j : Fin (size r R)) {p : ℝ}
    (hp : ∀ x : ℂ, ‖x - center r R j‖ ≤ T.dLambda →
      p * T.critMeasure.real (armEvent T word4Alt x r R) ≤
        T.critMeasure.real (sectorArms T x r R)) :
    p * alphaArm T halfParam word4Alt r R ≤
      T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  obtain ⟨x, hx, he⟩ := ArmRecoding.exists_maximizer T halfParam word4Alt (center r R j)
    (show r < R by linarith)
  rw [he]
  exact (hp x hx).trans (measureReal_mono
    (sectorArms_subset_near hR hr hscale hδ j (x := x) (by linarith)))

section Long

open ArmSeparation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : Costs} {q : ℝ}

/-- The two passes and the final gluing for long annuli are the remaining
inputs. The final gluing must control the paths beyond R/4, which is
stronger than prescribing just the last vertices of the arms. -/
theorem land_of_long (hrs : AllScalesRSWStatement T) (hq : 0 < q) {s₀ : ℝ}
    (hlong : ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → ∀ k d, Window r R k d →
      Nonempty (LongData T halfParam ι κ a b q k d
        (armEvent T word4Alt x r R) (sectorArms T x r R))) :
    ∃ p s : ℝ, 0 < p ∧ 1 ≤ s ∧ ∀ {r R δ : ℝ} (hR : 2 * T.dMax ≤ R),
      s ≤ r → 6 * r ≤ R → δ ≤ 1/5 → ∀ j : Fin (size r R),
        p * alphaArm T halfParam word4Alt r R ≤
          T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j) := by
  obtain ⟨p, s, hp, hs, hshort⟩ := short_land hrs
  let C := factor a b (Fintype.card ι) (Fintype.card κ) q
  refine ⟨min p C, max s (max s₀ (20 * (T.dLambda + T.dMax))),
    lt_min hp (factor_pos a b _ _ hq), hs.trans (le_max_left _ _), ?_⟩
  intro r R δ hR hr hscale hδ j
  obtain ⟨hr', hrest⟩ := max_le_iff.mp hr
  obtain ⟨hs₀, hm⟩ := max_le_iff.mp hrest
  have hr₁ := hs.trans hr'
  have hpos := zero_lt_one.trans_le hr₁
  rcases le_or_gt R (256 * r) with h | h
  · have hn : 0 ≤ alphaArm T halfParam word4Alt r R := by
      obtain ⟨_, _, he⟩ := ArmRecoding.exists_maximizer T halfParam word4Alt 0
        (show r < R by linarith)
      exact he.symm ▸ measureReal_nonneg
    exact (mul_le_mul_of_nonneg_right (min_le_left p C) hn).trans (hshort hR hr' hscale h hδ j)
  · apply land_of_comparison hR hpos hm hscale hδ j
    intro x _
    exact (mul_le_mul_of_nonneg_right (min_le_right p C) measureReal_nonneg).trans
      (circular_comparison hr₁ hq (fun he => (he.not_ge h.le).elim) (hlong x hs₀))

end Long

/-! ### Joining shorter arms to outward tubes

Place a small disk at each of the four axial points on the circle R/8.
The incoming arms can wander freely except that each must avoid the
other three disks. A monochromatic circuit around its own endpoint
connects it to an outgoing tube of the same color. The added sites of
different colors are disjoint, and in the region of overlap the old
event is monotone in the required color.
-/

namespace Extension

open ArmSeparation

variable {s : ℝ} {y : ℂ} {c : Bool} {k : Fin 4} {l : List T.V}

/-- Center of the small joining annulus. -/
def port (x : ℂ) (R : ℝ) (i : Fin 4) : ℂ :=
  x + Complex.exp (axisAngle i * Complex.I) * ((R/8 : ℝ) : ℂ)

/-- A shorter arm tuple with a vacant neighborhood of each landing
relative to the other three paths. No restriction on the colors of
unused sites is made. -/
def incoming (T : PeriodicTriangulation) (x : ℂ) (r R s : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ l : Fin 4 → List T.V,
    (∀ i, IsArmIn T Set.univ (word4Alt i) x (r/8) (R/8) ω (l i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
    (∀ i, ∀ v ∈ (l i).getLast?, ‖T.pos v - port x R i‖ < s) ∧
    ∀ i k, i ≠ k → ∀ v ∈ l i, 2*s ≤ ‖T.pos v - port x R k‖}

/-- Outgoing arms begin in the inner disk of the joining annulus. -/
def tube (x : ℂ) (R s : ℝ) (i : Fin 4) : Set ℂ :=
  RadialArm.tube (axisAngle i) (port x R i) (s/2) (s/32)

def region (x : ℂ) (R s : ℝ) (i : Fin 4) : Set ℂ :=
  openDisk (port x R i) (2*s) ∪ tube x R s i

def extra (T : PeriodicTriangulation) (x : ℂ) (R s : ℝ) (i : Fin 4) : Set (T.V → Bool) :=
  AnnulusCircuitEvent T (word4Alt i) (port x R i) s (2*s) ∩
    RadialArm.event T (tube x R s i) (word4Alt i) (port x R i) (s/2) (2*R)

def sites (T : PeriodicTriangulation) (x : ℂ) (R s : ℝ) (i : Fin 4) : Finset T.V :=
  T.annulusVertsFinset (port x R i) s (2*s) ∪
    RadialArm.sites T (tube x R s i) (port x R i) (s/2) (2*R)

private lemma norm_frame (i : Fin 4) (z : ℂ) : ‖frame i z‖ = ‖z‖ := by
  rw [frame_eq_coord, RadialArm.norm_coord]

private lemma port_sub (i : Fin 4) (z x : ℂ) (R : ℝ) :
    frame i (z - port x R i) = frame i (z-x) - ((R/8 : ℝ) : ℂ) := by
  rw [frame_eq_coord, frame_eq_coord, port, ← sub_sub, RadialArm.coord, RadialArm.coord,
    mul_sub, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private lemma port_norm (i : Fin 4) (x : ℂ) (hR : 0 < R) :
    ‖port x R i - x‖ = R/8 := by
  rw [port, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma in_tube (h : z ∈ tube x R s i) :
    s/2/4 ≤ (frame i (z - port x R i)).re ∧ |(frame i (z - port x R i)).im| ≤ s/32 := by
  rw [frame_eq_coord]
  exact h

private lemma region_tube (hp : 0 < s) (hs : s ≤ R/512) :
    region x R s i ⊆ RadialArm.tube (axisAngle i) x (R/4) (2*s) := by
  intro z hz
  change R/4/4 ≤ (RadialArm.coord (axisAngle i) (z-x)).re ∧
    |(RadialArm.coord (axisAngle i) (z-x)).im| ≤ 2*s
  rw [← frame_eq_coord]
  rcases hz with hz | hz
  · change ‖z - port x R i‖ < 2*s at hz
    rw [← norm_frame i, port_sub] at hz
    have hx := (Complex.abs_re_le_norm _).trans hz.le
    have hy := (Complex.abs_im_le_norm _).trans hz.le
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hx
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hy
    exact ⟨by linarith, hy⟩
  · obtain ⟨hx, hy⟩ := in_tube hz
    rw [port_sub, Complex.sub_re, Complex.ofReal_re] at hx
    rw [port_sub, Complex.sub_im, Complex.ofReal_im, sub_zero] at hy
    exact ⟨by linarith, by linarith⟩

theorem region_disjoint (hp : 0 < s) (hs : s ≤ R/512) (x : ℂ) :
    Pairwise fun i k => Disjoint (region x R s i) (region x R s k) := by
  intro i k hik
  exact (disjoint_tubes (show 2*s < R/4/4 by linarith) x hik).mono
    (region_tube hp hs) (region_tube hp hs)

theorem region_sector (hp : 0 < s) (hs : s ≤ R/512) (h : z ∈ region x R s i) :
    sector i (z - x) := by
  rw [sector_iff, frame_eq_coord]
  obtain ⟨hx, hy⟩ := region_tube hp hs h
  linarith

/-- The part of an outgoing tube close enough to meet an old arm is
already in the corresponding small disk. -/
theorem region_near (hp : 0 < s) (h : z ∈ region x R s i) (hz : ‖z-x‖ ≤ R/8 + s) :
    ‖z - port x R i‖ < 2*s := by
  rcases h with h | h
  · exact h
  obtain ⟨hx, hy⟩ := in_tube h
  rw [← norm_frame i] at hz
  have ht := (Complex.re_le_norm _).trans hz
  have ha : (frame i (z - port x R i)).re ≤ s := by
    rw [port_sub, Complex.sub_re, Complex.ofReal_re]
    linarith
  rw [← norm_frame i]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [abs_of_nonneg (show 0 ≤ (frame i (z - port x R i)).re by linarith)]
  linarith

private lemma avoids (hm : 64 * T.dMax ≤ s) (hscale : r ≤ R)
    (ha : IsArmIn T Set.univ c x (r/8) (R/8) ω l)
    (hv : v ∈ l) (hd : 2*s ≤ ‖T.pos v - port x R k‖) :
    T.pos v ∉ region x R s k := by
  intro h
  have hh := (ha.vertex_bound (by linarith) hv).2
  exact hd.not_gt (region_near (by linarith [T.dMax_pos]) h (by linarith [T.dMax_pos]))

private lemma sites_inside (h : v ∈ sites T x R s i) : T.pos v ∈ region x R s i := by
  rcases Finset.mem_union.mp h with h | h
  · exact Or.inl (Finset.mem_filter.mp h).2.2
  · exact Or.inr (Finset.mem_filter.mp h).2

private lemma sites_disjoint (hp : 0 < s) (hs : s ≤ R/512) (hik : i ≠ k) :
    Disjoint (sites T x R s i) (sites T x R s k) :=
  Finset.disjoint_left.mpr fun _ hi hk => Set.disjoint_left.mp (region_disjoint hp hs x hik)
    (sites_inside hi) (sites_inside hk)

private lemma extra_dep (hp : 0 < s) (hs : s ≤ R/512) :
    DependsOnFinset (extra T x R s i) (sites T x R s i) := by
  intro ω σ h
  exact and_congr (dependsOnFinset_annulusCircuit _ _ _ _ _ ω σ
    fun v hv => h v (Finset.mem_union_left _ hv))
    (RadialArm.depends (by linarith : s/2 ≤ 2*R) ω σ fun v hv =>
      h v (Finset.mem_union_right _ hv))

private lemma incoming_dep (hw : r/8 + T.dMax ≤ R/8) :
    DependsOnFinset (incoming T x r R s)
      (T.annulusVertsFinset x (r/8 - T.dMax) (R/8 + T.dMax)) := by
  intro ω σ he
  simp only [incoming, Set.mem_ofPred_eq, ArmLanding.arm_congr hw he]

/-- Changing sites toward color c only in regions of that color
preserves the shorter tuple with its original witnesses. -/
theorem incoming_preserves (hm : 64 * T.dMax ≤ s) (hscale : r ≤ R)
    {P : Finset T.V} (hP : ∀ v ∈ P, ∃ k, word4Alt k = c ∧ T.pos v ∈ region x R s k)
    (ξ : T.V → Bool) : Annular.Preserves c (sectionOn P ξ (incoming T x r R s)) := by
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
    have hik : i = k := by
      by_contra hne
      exact avoids hm hscale (ha i) hz (hfar i k hne z hz) hr
    rw [ite_eq_left hmem, hik, hk] at h ⊢
    exact he z h
  · rw [ite_eq_right hmem] at h ⊢
    exact h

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

/-- Keep the domain constraint when trimming a walk whose endpoints
may be one edge from the specified radii. -/
private theorem trim_in {a b : T.V} {U : Set ℂ}
    (t : T.G.Walk a b) (ht : ∀ z ∈ t.support, ω z = c ∧ T.pos z ∈ U)
    (hgap : r + 2*T.dMax ≤ R)
    (hin : ∃ y, (y = a ∨ T.G.Adj y a) ∧ ‖T.pos y - x‖ < r)
    (hout : R ≤ ‖T.pos b - x‖) :
    ∃ l, IsArmIn T U c x r R ω l := by
  let σ : T.V → Bool := fun z => if T.pos z ∈ U then ω z else !c
  have hlink : Annular.Link T σ c a b := by
    refine ⟨t, fun z hz => ?_⟩
    simp only [σ, ite_eq_left (ht z hz).2, (ht z hz).1]
  obtain ⟨l, hn, hd, hw, hc, hi, hu, hv⟩ :=
    Annular.arm_of_link hlink hgap hin ⟨_, Or.inl rfl, hout⟩
  refine ⟨l, hn, hd, hw, ?_, hi, hu, hv⟩
  intro z hz
  have h := (hc z hz).1
  by_cases hm : T.pos z ∈ U
  · exact ⟨by simpa only [σ, ite_eq_left hm] using h, hm⟩
  · cases c <;> simp [σ, hm] at h

private theorem extend_one (hr : 20 * T.dMax ≤ r) (hscale : 4*r ≤ R)
    (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/512)
    (ha : IsArmIn T Set.univ (word4Alt i) x (r/8) (R/8) ω l)
    (hb : ∀ v ∈ l.getLast?, ‖T.pos v - port x R i‖ < s)
    (he : ω ∈ extra T x R s i) :
    ∃ k, IsArmIn T ((T.pos '' {z | z ∈ l}) ∪ region x R s i)
      (word4Alt i) x (r/8) R ω k := by
  have hR : 0 < R := by linarith [T.dMax_pos]
  have hport := port_norm i x hR
  obtain ⟨hn, _, hw, hc, _, ⟨a, hadj, hstart⟩, _⟩ := ha
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l hne hw
  have h₀ : ‖T.pos (l.head hne) - x‖ < r/4 := by
    rw [List.head_eq_getElem]
    linarith [(Annular.near_bound hadj x).2, T.dMax_pos]
  have h₁ : 2*s ≤ ‖T.pos (l.head hne) - port x R i‖ := by
    have ht := norm_sub_le (T.pos (l.head hne) - x) (T.pos (l.head hne) - port x R i)
    rw [sub_sub_sub_cancel_left] at ht
    linarith
  obtain ⟨hcir, k, ⟨hkn, _, hkw, hkc, _⟩, hki, hko⟩ := he
  have hk : k ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨q, hq⟩ := walk_of_isVertexWalk k hk hkw
  have h₂ := hki _ (List.head?_eq_some_head hk)
  have h₃ := hko _ (List.getLast?_eq_some_getLast hk)
  have h₄ : R ≤ ‖T.pos (k.getLast hk) - x‖ := by
    have ht := norm_sub_le (T.pos (k.getLast hk) - x) (port x R i - x)
    rw [sub_sub_sub_cancel_right] at ht
    linarith
  obtain ⟨t, ht⟩ := join (U := T.pos '' {z | z ∈ l} ∪ region x R s i) p q h₁
    (hb _ (List.getLast?_eq_some_getLast hne)) (by linarith [T.dMax_pos]) (by linarith)
    (by rw [hp]; exact fun z hz => ⟨(hc z hz).1, Or.inl ⟨z, hz, rfl⟩⟩)
    (by rw [hq]; exact fun z hz => ⟨(hkc z hz).1, Or.inr (Or.inr (hkc z hz).2)⟩)
    (fun _ h => Or.inr (Or.inl h)) hcir
  refine trim_in t ht (by linarith) ⟨a, ?_, hstart⟩ h₄
  rwa [List.head_eq_getElem]

/-- The extension preserves the inner scale. It also controls the
entire path beyond R/5, allowing a second cut at R/4. -/
def continued (T : PeriodicTriangulation) (x : ℂ) (r R s : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ l : Fin 4 → List T.V,
    (∀ i, IsArmIn T Set.univ (word4Alt i) x (r/8) R ω (l i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
    ∀ i, ∀ v ∈ l i, R/5 ≤ ‖T.pos v - x‖ → T.pos v ∈ tube x R s i}

/-- Four circuits and four outward tube crossings give the stipulated
sector arms. Trimming is performed after joining, inside four disjoint
sets, and preserves both colors and all the geometric restrictions. -/
theorem glue (hr : 20 * T.dMax ≤ r) (hscale : 4*r ≤ R)
    (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/512)
    (h : ω ∈ incoming T x r R s) (he : ∀ i, ω ∈ extra T x R s i) :
    ω ∈ continued T x r R s := by
  obtain ⟨l, ha, hd, hb, hf⟩ := h
  have hp : 0 < s := by linarith [T.dMax_pos]
  have hR : r ≤ R := by linarith [T.dMax_pos]
  let U (i : Fin 4) := T.pos '' {z | z ∈ l i} ∪ region x R s i
  have hdis : Pairwise fun i k => Disjoint (U i) (U k) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    rintro _ (⟨u, hu, rfl⟩ | hu) (⟨v, hv, heq⟩ | hv)
    · obtain rfl := T.pos_injective heq
      exact hd i k hik _ hu hv
    · exact avoids hm hR (ha i) hu (hf i k hik _ hu) hv
    · subst_vars
      exact avoids hm hR (ha k) hv (hf k i hik.symm _ hv) hu
    · exact Set.disjoint_left.mp (region_disjoint hp hs x hik) hu hv
  have path (i) : ∃ k, IsArmIn T (U i) (word4Alt i) x (r/8) R ω k :=
    extend_one hr hscale hm hs (ha i) (hb i) (he i)
  choose a hl using path
  have hm' (i) (v) (hv : v ∈ a i) := (hl i).choose_spec.2.2.1 v hv
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hn, hnd, hw, hc, hi, hu, hv⟩ := hl i
    exact ⟨hn, hnd, hw, fun v hv => ⟨(hc v hv).1, Set.mem_univ _⟩, hi, hu, hv⟩
  · exact fun i k hik v hv hv' => Set.disjoint_left.mp (hdis hik)
      (hm' i v hv).2 (hm' k v hv').2
  · intro i v hv hv'
    rcases (hm' i v hv).2 with ⟨u, hu, heq⟩ | hreg
    · obtain rfl := T.pos_injective heq
      have hupper := ((ha i).vertex_bound (by linarith) hu).2
      exfalso
      linarith
    · rcases hreg with hnear | hout
      · change ‖T.pos v - port x R i‖ < 2*s at hnear
        have ht := norm_add_le (T.pos v - port x R i) (port x R i - x)
        rw [sub_add_sub_cancel, port_norm i x (by linarith)] at ht
        exfalso
        linarith
      · exact hout

theorem continued_sector (hr : 0 < r) (hp : 0 < s) (hs : s ≤ R/512) :
    continued T x r R s ⊆ sectorArms T x r R := by
  rintro ω ⟨l, ha, hd, ht⟩
  choose k hk _ he using fun i => (ha i).trim_inner (show r/8 ≤ r/4 by linarith)
  refine ⟨k, he, ?_, ?_⟩
  · exact fun i j hij v hv hv' => hd i j hij v ((hk i).subset hv) ((hk j).subset hv')
  · exact fun i v hv h => region_sector hp hs
      (Or.inr (ht i v ((hk i).subset hv) (by linarith)))

/-! ### The cost of the final extension -/

private theorem pair_dep (hp : 0 < s) (hs : s ≤ R/512) (i k : Fin 4) :
    DependsOnFinset (extra T x R s i ∩ extra T x R s k)
      (sites T x R s i ∪ sites T x R s k) := by
  intro ω σ h
  exact and_congr (extra_dep hp hs ω σ fun v hv => h v (Finset.mem_union_left _ hv))
    (extra_dep hp hs ω σ fun v hv => h v (Finset.mem_union_right _ hv))

private theorem pair_preserves (hm : 64 * T.dMax ≤ s) (hscale : r ≤ R)
    (hi : word4Alt i = c) (hk : word4Alt k = c) (ξ : T.V → Bool) :
    Annular.Preserves c (sectionOn (sites T x R s i ∪ sites T x R s k) ξ
      (incoming T x r R s)) := by
  apply incoming_preserves hm hscale _ ξ
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact ⟨i, hi, sites_inside h⟩
  · exact ⟨k, hk, sites_inside h⟩

/-- Realize the final Corridors object with no assumed gluing or
monotonicity. The input q is a single-color circuit and tube bound. -/
theorem corridors_of_bounds {q : ℝ}
    (hr : 20 * T.dMax ≤ r) (hscale : 4*r ≤ R) (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/512)
    (hb : ∀ i, Annular.Bound halfParam (word4Alt i) (extra T x R s i) q) :
    ∃ e : Corridors T (incoming T x r R s) (continued T x r R s),
      q ^ 4 ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  have hp : 0 < s := by linarith [T.dMax_pos]
  have hR : r ≤ R := by linarith [T.dMax_pos]
  have hB : Annular.Bound halfParam true (extra T x R s 0 ∩ extra T x R s 2) (q*q) :=
    (hb 0).inter (hb 2)
  have hW : Annular.Bound halfParam false (extra T x R s 1 ∩ extra T x R s 3) (q*q) :=
    (hb 1).inter (hb 3)
  have hdis : Disjoint (sites T x R s 0 ∪ sites T x R s 2)
      (sites T x R s 1 ∪ sites T x R s 3) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨sites_disjoint hp hs (by decide), sites_disjoint hp hs (by decide)⟩,
      sites_disjoint hp hs (by decide), sites_disjoint hp hs (by decide)⟩
  refine ⟨⟨_, _, _, _, _, incoming_dep (by linarith), pair_dep hp hs 0 2, pair_dep hp hs 1 3,
    hdis, hB.mono.upper, hW.mono.lower,
    fun ξ => (pair_preserves (i := 0) (k := 2) hm hR rfl rfl ξ).upper,
    fun ξ => (pair_preserves (i := 1) (k := 3) hm hR rfl rfl ξ).lower, ?_⟩, ?_⟩
  · rintro ω ⟨⟨h, h₀, h₂⟩, h₁, h₃⟩
    apply glue hr hscale hm hs h
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · rw [show q^4 = q*q*(q*q) by ring]
    exact mul_le_mul hB.lower hW.lower hW.nn measureReal_nonneg

private theorem extra_bound {q d : ℝ} (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/512)
    (hq : 0 < q) (hd : 0 < d)
    (hcir : d ≤ T.critMeasure.real (AnnulusCircuitEvent T (word4Alt i) (port x R i) s (2*s)))
    (hrect : q ≤ T.critMeasure.real (RadialArm.crossing T (word4Alt i)
      (axisAngle i) (port x R i) (s/2) (2*R) (s/32))) :
    Annular.Bound halfParam (word4Alt i) (extra T x R s i) (d*q) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hab : s/2 ≤ 2*R := by linarith [T.dMax_pos]
  refine (Annular.circuit_bound hd.le hcir).inter
    ⟨fun _ _ he h => RadialArm.preserves he h, ⟨_, RadialArm.depends hab⟩, hq.le, ?_⟩
  exact hrect.trans (measureReal_mono (μ := T.critMeasure)
    (RadialArm.crossing_subset_tube (by linarith) (by linarith) hab))

/-- Uniform cost for all large radii. The only fixed aspect ratio
used for the outgoing tubes is 64/η. -/
theorem continuing_corridors (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η)
    (hsmall : η ≤ 1/512) :
    ∃ q s₀ : ℝ, 0 < q ∧ 1 ≤ s₀ ∧ ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → 4*r ≤ R →
      64 * T.dMax ≤ η*R ∧
      ∃ e : Corridors T (incoming T x r R (η*R)) (continued T x r R (η*R)),
        q ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  obtain ⟨c, a, d, hc, _, hrect, hd, _, hcir⟩ := hrs
  let ρ := 64/η
  let b := max (64*T.dMax) (max (3*a 7) (32*a ρ))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hq := (hc ρ hρ).1
  refine ⟨(d * c ρ)^4, max 1 (max (20*T.dMax) (b/η)), pow_pos (mul_pos hd hq) _,
    le_max_left _ _, ?_⟩
  intro x r R hr hscale
  have hr' : 1 ≤ r := (le_max_left _ _).trans hr
  have hm := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hb : b ≤ η*R := by
    have h : b/η ≤ R := (le_max_right _ _).trans
      (((le_max_right _ _).trans hr).trans (by linarith))
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp h
  obtain ⟨hdm, h₁, h₂⟩ := (show 64*T.dMax ≤ η*R ∧ 3*a 7 ≤ η*R ∧ 32*a ρ ≤ η*R by
    simpa only [b, max_le_iff] using hb)
  have hs : η*R ≤ R/512 := by linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R by linarith)]
  refine ⟨hdm, corridors_of_bounds hm hscale hdm hs ?_⟩
  intro i
  apply extra_bound hdm hs hq hd (hcir _ _ _ h₁)
  have hx := hrect ρ (axisAngle i) (η*R/32)
    (RadialArm.center (axisAngle i) (port x R i) (η*R/2) (2*R)) hρ (by linarith)
  rw [show ρ*(η*R/32) = 2*R by unfold ρ; field_simp; ring] at hx
  cases word4Alt i
  · exact hx.2.2.1
  · exact hx.1

theorem corridors (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/512) :
    ∃ q s₀ : ℝ, 0 < q ∧ 1 ≤ s₀ ∧ ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → 6*r ≤ R →
      ∃ e : Corridors T (incoming T x r R (η*R)) (sectorArms T x r R),
        q ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  obtain ⟨q, s₀, hq, hs, hc⟩ := continuing_corridors hrs hη hsmall
  refine ⟨q, s₀, hq, hs, ?_⟩
  intro x r R hr hscale
  have hr₁ := hs.trans hr
  obtain ⟨hm, e, he⟩ := hc x hr (by linarith : 4*r ≤ R)
  have h := continued_sector (T := T) (x := x) (show 0 < r by linarith)
    (show 0 < η*R by linarith [T.dMax_pos])
    (show η*R ≤ R/512 by linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R by linarith)])
  exact ⟨{ e with glue := e.glue.trans h }, he⟩

/-- A probability bound at the smaller annulus with the specified
local exclusions suffices for the full prescribed-sector estimate. -/
theorem comparison (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/512) :
    ∃ q s₀ : ℝ, 0 < q ∧ 1 ≤ s₀ ∧ ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → 6*r ≤ R →
      q * T.critMeasure.real (incoming T x r R (η*R)) ≤
        T.critMeasure.real (sectorArms T x r R) := by
  obtain ⟨q, s₀, hq, hs, h⟩ := corridors hrs hη hsmall
  refine ⟨q, s₀, hq, hs, ?_⟩
  intro x r R hr hscale
  obtain ⟨e, he⟩ := h x hr hscale
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans (e.prob halfParam)

/-- Remaining two-pass hypotheses. The output of the second pass consists
of short arms only. There is no extension, monotonicity, or sector-arm
estimate in these data. -/
structure Passes (T : PeriodicTriangulation) (ι κ : Type*) (a b : Costs)
    (x : ℂ) (r R s : ℝ) (k d : ℕ) where
  radius : T.V → ℝ
  square : Event T
  fixed : Event T
  cut : armEvent T word4Alt x r R ⊆ square
  outward : Pass T halfParam ι a .outer radius (2 ^ k) d square fixed
  inward : Pass T halfParam κ b .inner radius (2 ^ k) d fixed (incoming T x r R s)

/-- All grid boxes share a single constant, uniformly in the thickness.
Only the long-annulus passes to the shorter incoming event remain. -/
theorem land_of_passes {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : Costs}
    (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/512) {s₀ : ℝ}
    (hp : ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → ∀ k d, Window r R k d →
      Nonempty (Passes T ι κ a b x r R (η*R) k d)) :
    ∃ p s : ℝ, 0 < p ∧ 1 ≤ s ∧ ∀ {r R δ : ℝ} (hR : 2 * T.dMax ≤ R),
      s ≤ r → 6 * r ≤ R → δ ≤ 1/5 → ∀ j : Fin (size r R),
        p * alphaArm T halfParam word4Alt r R ≤
          T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j) := by
  obtain ⟨q, s, hq, hs, hc⟩ := corridors hrs hη hsmall
  apply land_of_long (ι := ι) (κ := κ) (a := a) (b := b) (s₀ := max s₀ s) hrs hq
  intro x r R hr k d hw
  obtain ⟨hr₀, hr'⟩ := max_le_iff.mp hr
  obtain ⟨f⟩ := hp x hr₀ k d hw
  obtain ⟨e, he⟩ := hc x hr' (by linarith [hw.large] : 6*r ≤ R)
  exact ⟨⟨f.radius, f.square, f.fixed, _, f.cut, f.outward, f.inward, e, he⟩⟩

/-! ### The dyadic extension and the initial scale in an outer pass -/

/-- At the outer endpoint a narrow straight tube controls both the radial
and the transverse displacement from the desired landing. -/
private theorem endpoint_near (hm : 64 * T.dMax ≤ s)
    (ht : z ∈ RadialArm.tube (axisAngle i) x (R/32) (s/32))
    (hl : R/8 - T.dMax ≤ ‖z-x‖) (hu : ‖z-x‖ ≤ R/8 + 2*T.dMax)
    (hs : s ≤ R/512) :
    ‖z - port x R i‖ < s := by
  have h : R/32/4 ≤ (frame i (z-x)).re ∧ |(frame i (z-x)).im| ≤ s/32 := by
    rw [frame_eq_coord]
    exact ht
  have hd := T.dMax_pos
  have hh : 0 ≤ (frame i (z-x)).re := by linarith [h.1]
  rw [← norm_frame i] at hl hu
  have hre := (Complex.re_le_norm _).trans hu
  have hlo := hl.trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [abs_of_nonneg hh] at hlo
  rw [← norm_frame i, port_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, sub_zero]
  have ha : |(frame i (z-x)).re - R/8| ≤ s/2 :=
    abs_le.mpr ⟨by linarith [h.2], by linarith⟩
  linarith [h.2]

/-- It is enough to run in narrow tubes in the last fifth of the
radial distance to the landing circle. -/
private theorem incoming_of_tubes (hscale : r ≤ R) (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/512)
    {a : Fin 4 → List T.V}
    (ha : ∀ i, IsArmIn T Set.univ (word4Alt i) x (r/8) (R/8) ω (a i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k)
    (ht : ∀ i, ∀ v ∈ a i, R/10 ≤ ‖T.pos v - x‖ →
      T.pos v ∈ RadialArm.tube (axisAngle i) x (R/32) (s/32)) :
    ω ∈ incoming T x r R s := by
  have hp : 0 < s := by linarith [T.dMax_pos]
  refine ⟨a, ha, hd, ?_, ?_⟩
  · intro i v hv
    obtain ⟨_, hl, hu⟩ := (ha i).outer_bounds (by linarith) hv
    exact endpoint_near hm (ht i v (List.mem_of_mem_getLast? hv) (by linarith)) hl hu hs
  · intro i k hik v hv
    by_contra! hn
    have hfar : R/10 ≤ ‖T.pos v - x‖ := by
      have h := norm_sub_le (T.pos v - x) (T.pos v - port x R k)
      rw [sub_sub_sub_cancel_left, port_norm k x (by linarith)] at h
      linarith
    obtain ⟨hx, hy⟩ := ht i v hv hfar
    obtain ⟨hx', hy'⟩ := region_tube (x := x) (i := k) hp hs (a := T.pos v) (Or.inl hn)
    have h₁ : T.pos v ∈ RadialArm.tube (axisAngle i) x (R/32) (2*s) :=
      ⟨hx, hy.trans (by linarith)⟩
    have h₂ : T.pos v ∈ RadialArm.tube (axisAngle k) x (R/32) (2*s) :=
      ⟨le_trans (by linarith) hx', hy'⟩
    exact Set.disjoint_left.mp (disjoint_tubes (show 2*s < R/32/4 by linarith) x hik) h₁ h₂

theorem continued_double (hscale : 4*r ≤ R)
    (hm : 64 * T.dMax ≤ s) (hs : s ≤ R/512) :
    continued T x r R s ⊆ incoming T x r (2*R) (2*s) := by
  rintro ω ⟨l, ha, hd, ht⟩
  have hp : 0 < s := by linarith [T.dMax_pos]
  choose k hk _ he using fun i => (ha i).trim_outer (show 2*R/8 ≤ R by linarith)
  refine incoming_of_tubes (by linarith) (by linarith) (by linarith) he ?_ ?_
  · exact fun i j hij v hv hv' => hd i j hij v ((hk i).subset hv) ((hk j).subset hv')
  · intro i v hv h
    obtain ⟨hx, hy⟩ := in_tube (ht i v ((hk i).subset hv) (by linarith))
    rw [port_sub, Complex.sub_re, Complex.ofReal_re] at hx
    rw [port_sub, Complex.sub_im, Complex.ofReal_im, sub_zero] at hy
    unfold RadialArm.tube
    simp only [Set.mem_ofPred_eq, ← frame_eq_coord]
    exact ⟨by linarith, by linarith⟩

/-- The same gluing works for every dyadic extension, including the
first extension from ratio four. -/
theorem doubling (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/512) :
    ∃ C s₀ : ℝ, 1 ≤ C ∧ 1 ≤ s₀ ∧ ∀ (x : ℂ) {r R : ℝ}, s₀ ≤ r → 4*r ≤ R →
      T.critMeasure.real (incoming T x r R (η*R)) ≤
        C * T.critMeasure.real (incoming T x r (2*R) (η*(2*R))) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  obtain ⟨q, s₀, hq, hs, hc⟩ := continuing_corridors hrs hη hsmall
  refine ⟨max 1 q⁻¹, s₀, le_max_left _ _, hs, ?_⟩
  intro x r R hr hscale
  obtain ⟨hm, e, he⟩ := hc x hr hscale
  have hr' := zero_lt_one.trans_le (hs.trans hr)
  have hs' : η*R ≤ R/512 := by
    linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R by linarith)]
  rw [mul_left_comm η 2 R]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)
  rw [le_inv_mul_iff₀ hq, mul_comm q]
  exact ((mul_le_mul_of_nonneg_left he measureReal_nonneg).trans (e.prob halfParam)).trans
    (measureReal_mono (μ := T.critMeasure) (continued_double hscale hm hs'))

/-- Four straight tubes realize the initial ratio-four tuple, with
the same width parameter as in all the subsequent doublings. -/
theorem seed (hrs : AllScalesRSWStatement T) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/512) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ (x : ℂ) {r : ℝ}, s₀ ≤ r →
      c ≤ T.critMeasure.real (incoming T x r (4*r) (η*(4*r))) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  obtain ⟨c, a, _, hc, _, hrect, _⟩ := hrs
  let ρ := 4/η
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hq := (hc ρ hρ).1
  refine ⟨c ρ ^ 4, max 1 (max (64*T.dMax) (32*a ρ) / η), pow_pos hq _,
    le_max_left _ _, ?_⟩
  intro x r hr
  let R := 4*r
  let s := η*R
  have hr' : 1 ≤ r := (le_max_left _ _).trans hr
  have hR : r ≤ R := by unfold R; linarith
  have hmax : max (64*T.dMax) (32*a ρ) ≤ s := by
    unfold s
    rw [mul_comm η R, ← div_le_iff₀ hη]
    exact (le_max_right _ _).trans (hr.trans hR)
  obtain ⟨hm, ha⟩ := max_le_iff.mp hmax
  have hs : s ≤ R/512 := by
    unfold s
    linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R by linarith)]
  have hwidth : s/32 ≤ r/8/16 := by unfold R at hs; linarith
  have hab : r/8 ≤ R/8 := by linarith
  let U (i : Fin 4) := RadialArm.tube (axisAngle i) x (r/8) (s/32)
  have hd : Pairwise fun i k => Disjoint (U i) (U k) :=
    disjoint_tubes (by linarith) x
  have hsub : (⋂ i, RadialArm.event T (U i) (word4Alt i) x (r/8) (R/8)) ⊆
      incoming T x r R s := by
    intro ω h
    have path (i) := Set.mem_iInter.mp h i
    unfold RadialArm.event at path
    simp only [Set.mem_ofPred_eq] at path
    choose l hl _ _ using path
    have hmem (i) (v) (hv : v ∈ l i) := (hl i).choose_spec.2.2.1 v hv
    refine incoming_of_tubes (a := l) hR hm hs ?_ ?_ ?_
    · intro i
      obtain ⟨n, hn, hw, hc, hi, hu, hv⟩ := hl i
      exact ⟨n, hn, hw, fun v hv => ⟨(hc v hv).1, trivial⟩, hi, hu, hv⟩
    · exact fun i k hik v hv hv' => Set.disjoint_left.mp (hd hik)
        (hmem i v hv).2 (hmem k v hv').2
    · intro i v hv _
      rw [show R/32 = r/8 by unfold R; ring]
      exact (hmem i v hv).2
  refine le_trans ?_ (measureReal_mono (μ := T.critMeasure) hsub)
  refine RadialArm.iInter_lower (p := halfParam) hq.le hab hd ?_
  intro i
  have hbox := hrect ρ (axisAngle i) (s/32)
    (RadialArm.center (axisAngle i) x (r/8) (R/8)) hρ (by linarith)
  rw [show ρ*(s/32) = R/8 by unfold ρ s; field_simp; ring] at hbox
  refine le_trans ?_ (measureReal_mono (μ := T.critMeasure)
    (RadialArm.crossing_subset_tube (θ := axisAngle i) (by linarith : 2*T.dMax ≤ s/32)
      hwidth hab))
  cases word4Alt i
  · exact hbox.2.2.1
  · exact hbox.1

end Extension

end

end PercolationRSW.Garban.Grid.QuadDisk
