-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.ComparableArms
public import PercolationRSW.CriticalArms

@[expose] public section

/-!
# Buffered landings at bounded radius ratios

The angle of every point in a turning corridor has margin ε/4 in the
window at its own radius. On bands of relative depth ε/64, the weight is
at most ε/64 at the inner end and at least 1 - ε/32 at the outer end
since R ≥ 2r. Each angular boundary moves by at most 8 · ε/32 = ε/4.
-/

namespace PercolationRSW

open RadialArm RadialArm.ArcTubes PeriodicTriangulation

namespace RadialArm.ArcTubes

variable {A B : AngleArc} {ε r R φ : ℝ} {x z : ℂ}

private lemma near_first {t θ : ℝ} (ht : 0 ≤ t) (hu : t ≤ ε / 32)
    (hl : blend t A.lo B.lo + ε / 4 ≤ θ) (hh : θ ≤ blend t A.hi B.hi - ε / 4) :
    A.lo ≤ θ ∧ θ ≤ A.hi := by
  have h₁ : A.lo - B.lo ≤ 8 := by
    linarith [A.lo_lt_hi, A.hi_le, B.lo_nonneg, Real.pi_lt_four]
  have h₂ : B.hi - A.hi ≤ 8 := by
    linarith [A.lo_nonneg, A.lo_lt_hi, B.hi_le, Real.pi_lt_four]
  unfold blend at hl hh
  constructor
  · linarith only [hl, hu, mul_le_mul_of_nonneg_left h₁ ht]
  · linarith only [hh, hu, mul_le_mul_of_nonneg_left h₂ ht]

/-- The angular bounds extend past the circles to cover both endpoint vertices. -/
theorem corridor_bands (hr : 0 < r) (hR : 2 * r ≤ R) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hA : ε ≤ A.hi - A.lo) (hB : ε ≤ B.hi - B.lo)
    (hz : z ∈ corridor φ x A B r ε) :
    (‖z - x‖ ≤ (1 + ε / 64) * r →
      A.lo ≤ posAngle (coord φ (z - x)) ∧ posAngle (coord φ (z - x)) ≤ A.hi) ∧
    ((1 - ε / 64) * R ≤ ‖z - x‖ →
      B.lo ≤ posAngle (coord φ (z - x)) ∧ posAngle (coord φ (z - x)) ≤ B.hi) := by
  obtain ⟨hl, hh⟩ := angle_bounds (x := x) (z := z) (φ := φ) hr le_rfl
    (window_width hA hB r ‖z - x‖) he hz
  obtain ⟨hw, hw'⟩ := weight_mem r ‖z - x‖
  constructor
  · intro hin
    refine near_first (A := A) (B := B) hw ?_ hl hh
    exact min_le_of_left_le (max_le (by linarith [(div_le_iff₀ hr).mpr hin]) (by positivity))
  · intro hout
    have hq : 2 - ε / 32 ≤ ‖z - x‖ / r := by
      rw [le_div_iff₀ hr]
      linarith only [hout, mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ 1 - ε / 64)]
    have hw₁ : 1 - ε / 32 ≤ weight r ‖z - x‖ :=
      le_min (le_max_of_le_left (by linarith)) (by linarith)
    have flip (u v : ℝ) : blend (1 - weight r ‖z - x‖) u v = blend (weight r ‖z - x‖) v u := by
      unfold blend
      ring
    refine near_first (A := B) (B := A) (ε := ε) (sub_nonneg.mpr hw') (by linarith) ?_ ?_
    · rw [flip]
      exact hl
    · rw [flip]
      exact hh

variable {j N : ℕ} {I J : Fin j → AngleArc} {H : Set ℂ}
  {T : PeriodicTriangulation} {p : unitInterval} {a rStar L : ℝ} {f : ℝ → ℝ}

private lemma corridor_disjoint (x : ℂ) (φ : ℝ) (hr : 0 < r) (he : 0 < ε)
    (hi : ∀ i, ε ≤ (I i).hi - (I i).lo) (ho : ∀ i, ε ≤ (J i).hi - (J i).lo)
    (hi' : ∀ i k, i < k → (I i).hi < (I k).lo)
    (ho' : ∀ i k, i < k → (J i).hi < (J k).lo) :
    Pairwise fun i k => Disjoint (corridor φ x (I i) (J i) r ε)
      (corridor φ x (I k) (J k) r ε) := by
  have aux (i k : Fin j) (hik : i < k) :
      Disjoint (corridor φ x (I i) (J i) r ε) (corridor φ x (I k) (J k) r ε) := by
    refine Set.disjoint_left.mpr fun z hzi hzk => ?_
    have hu := (angle_bounds (x := x) (φ := φ) (z := z) hr le_rfl
      (window_width (hi i) (ho i) r ‖z - x‖) he hzi).2
    have hl := (angle_bounds (x := x) (φ := φ) (z := z) hr le_rfl
      (window_width (hi k) (ho k) r ‖z - x‖) he hzk).1
    have hgap : (window (I i) (J i) r ‖z - x‖).hi < (window (I k) (J k) r ‖z - x‖).lo :=
      blend_lt (weight_mem r _) (hi' i k hik) (ho' i k hik)
    linarith only [hu, hl, hgap, he]
  intro i k hik
  exact (lt_or_gt_of_ne hik).elim (aux i k) fun h => (aux k i h).symm

private lemma paths_buffered (word : Fin j → Bool) (hr : 0 < r) (hR : 2 * r ≤ R)
    (he : 0 < ε) (he₁ : ε ≤ 1)
    (hi : ∀ i, ε ≤ (I i).hi - (I i).lo) (ho : ∀ i, ε ≤ (J i).hi - (J i).lo)
    (hd : Pairwise fun i k => Disjoint (corridor φ x (I i) (J i) r ε)
      (corridor φ x (I k) (J k) r ε))
    (hH : ∀ i, corridor φ x (I i) (J i) r ε ⊆ H) :
    (⋂ i, event T (corridor φ x (I i) (J i) r ε) (word i) x r R) ⊆
      bufferedEvent T H (fun z => posAngle (coord φ (z - x))) word I J x (ε / 64) r R := by
  intro ω h
  have path (i : Fin j) := Set.mem_iInter.mp h i
  unfold event at path
  simp only [Set.mem_ofPred_eq] at path
  choose l arm first last using path
  have mem (i) (v) (hv : v ∈ l i) := ((arm i).choose_spec.2.2.1 v hv).2
  refine ⟨l, ?_, ?_, first, last, ?_⟩
  · intro i
    obtain ⟨hn, nd, walk, col, inside, near, far⟩ := arm i
    exact ⟨hn, nd, walk, fun v hv => ⟨(col v hv).1, hH i (col v hv).2⟩, inside, near, far⟩
  · exact fun i k hik v hv hv' => Set.disjoint_left.mp (hd hik) (mem i v hv) (mem k v hv')
  · exact fun i v hv => corridor_bands hr hR he he₁ (hi i) (ho i) (mem i v hv)

/-- Disjoint chains give the usual crossing rate with angular control at every
vertex in both bands. -/
theorem prepared_buffered (word : Fin j → Bool) (hr : 0 < r) (hR : 2 * r ≤ R)
    (hu : R ≤ 256 * r) (he : 0 < ε) (he₁ : ε ≤ 1) (ha : 0 < a) (hae : 200000 * a ≤ ε)
    (hN : 0 < (N : ℝ)) (hmesh : 2057 * 256 ≤ a * N)
    (hrsw : HasUniformEuclideanRSW T p rStar L f) (hs : rStar ≤ a * r) (hL : 4 * (a * r) ≤ L)
    (hi : ∀ i, ε ≤ (I i).hi - (I i).lo) (ho : ∀ i, ε ≤ (J i).hi - (J i).lo)
    (hi' : ∀ i k, i < k → (I i).hi < (I k).lo)
    (ho' : ∀ i k, i < k → (J i).hi < (J k).lo)
    (hH : ∀ i, corridor φ x (I i) (J i) r ε ⊆ H) :
    Prepared T p (tubeRate f N j)
      (bufferedEvent T H (fun z => posAngle (coord φ (z - x))) word I J x (ε / 64) r R) := by
  have hd := corridor_disjoint x φ hr he hi ho hi' ho'
  have hrR : r ≤ R := by linarith
  obtain ⟨e, eq⟩ := corridors_of_iInter p hrR hd
    (paths_buffered word hr hR he he₁ hi ho hd hH)
  refine ⟨e, ?_⟩
  rw [eq]
  have hstart : r / 2 + 5 * (a * r) < r := by
    linarith [mul_le_mul_of_nonneg_right (hae.trans he₁) hr.le]
  exact iInter_lower (pow_nonneg (mul_self_nonneg _) _) hrR hd fun i =>
    (chain_from φ x (I i) (J i) hr hu he₁ ha hae hN hmesh hstart).lower_of_rsw hrR hrsw hs hL

end RadialArm.ArcTubes

/-- The scale and comparison constant work simultaneously for all words of length
`j`, in the plane and in every rotated half-plane. -/
theorem buffered_short_uniform {T : PeriodicTriangulation} (br : BollobasRiordanLR T)
    (j : ℕ) {η η' : ℝ} (hp : 0 < η) (hp' : 0 < η') :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ (word : Fin j → Bool) (r R : ℝ),
      s ≤ r → 2 * r ≤ R → R ≤ 256 * r →
      BufferedAt T word η η' (min (min η η') 1 / 64) c r R := by
  obtain ⟨rStar, f, _, hf, hrsw⟩ := critical_uniform_rsw_of_br T br
  let ε := min (min η η') 1
  have he : 0 < ε := lt_min (lt_min hp hp') zero_lt_one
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
  have hc := tubeRate_pos (hf 4 (by norm_num)).1 N j
  refine ⟨tubeRate f N j, max 1 (rStar / a), hc, le_max_left _ _, ?_⟩
  intro word r R hs hR hu
  have hr := zero_lt_one.trans_le (max_le_iff.mp hs).1
  have hscale : rStar ≤ a * r := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (max_le_iff.mp hs).2
  have hrect := hrsw (4 * (a * r))
  constructor
  · intro x I J hi ho
    have h := prepared_buffered (φ := 0) (x := x) (H := Set.univ) (I := I) (J := J)
      word hr hR hu he he₁ ha hae hN₀ hmesh hrect hscale le_rfl
      (fun i => hei.trans (hi.2.1 i)) (fun i => heo.trans (ho.2.1 i))
      (ordered hp hi.2.2.1) (ordered hp' ho.2.2.1) (fun _ => Set.subset_univ _)
    simpa [coord, critMeasure] using h.separation (F := armEvent T word x r R) hc.le
  · intro φ t I J hi ho
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    have wi (i) := hei.trans (hi.2.1 i).2.2
    have wo (i) := heo.trans (ho.2.1 i).2.2
    have hH (i) : corridor φ x (I i) (J i) r ε ⊆ rotHalfPlane φ := by
      intro z hz
      have hπ : (window (I i) (J i) r ‖z - x‖).hi ≤ Real.pi := by
        have hiπ : (I i).hi ≤ Real.pi := by linarith [(hi.2.1 i).2.1]
        have hoπ : (J i).hi ≤ Real.pi := by linarith [(ho.2.1 i).2.1]
        exact (blend_mono (weight_mem r _) hiπ hoπ).trans (blend_const _ _).le
      have hx : 0 ≤ (coord φ x).im := (on_boundary φ t).ge
      exact (tube_subset_halfSector hr le_rfl (window_width (wi i) (wo i) r ‖z - x‖)
        he hπ hx hz).1
    exact (prepared_buffered word hr hR hu he he₁ ha hae hN₀ hmesh hrect hscale le_rfl
      wi wo (ordered hp hi.2.2) (ordered hp' ho.2.2) hH).separation
        (F := halfPlaneArmEvent T φ word x r R) hc.le

/-- Buffered separation on annuli with radius ratio between 2 and 256. -/
theorem buffered_short {T : PeriodicTriangulation} (br : BollobasRiordanLR T) {j : ℕ}
    (word : Fin j → Bool) {η η' : ℝ} (hp : 0 < η) (hp' : 0 < η') :
    ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧ ∀ r R : ℝ, s ≤ r → 2 * r ≤ R → R ≤ 256 * r →
      BufferedAt T word η η' δ c r R := by
  obtain ⟨c, s, hc, hs, h⟩ := buffered_short_uniform br j hp hp'
  exact ⟨min (min η η') 1 / 64, c, s, by positivity, hc, hs, h word⟩

end PercolationRSW
