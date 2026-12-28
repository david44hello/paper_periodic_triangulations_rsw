-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ThreePackingGeometry
public import PercolationRSW.GuardedSeparation

@[expose] public section

/-!
# Three-arm packing from guarded separation

A square around an opposite-color port is inside the relevant radial collar.
Inside that collar the angular condition applies to every site of the arm.
This supplies the needed clearance without any extra probability estimate.

At criticality use a common selection window of half-width 64R and an RSW
cutoff of 128R. Four applications of half-plane extension move the outer
landing to 16R. The ratio to the inner landing at 5r/2 is then at least 256
for the entire range 40r ≤ R in the critical cell condition.
-/

namespace PercolationRSW.HalfPlanePacking.ThreePackingGeometry

open MeasureTheory
open PeriodicTriangulation (halfParam)

noncomputable section

variable {T : PeriodicTriangulation} {a b r R s u φ t : ℝ} {w z : ℂ} {i : Fin 3} {c : Bool}

private theorem norm_port (i : Fin 3) (hu : 0 < u) : ‖port i u‖ = 80*u := by
  have h : ‖port i u‖ ^ 2 = (80*u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases i <;> simp [port, east, north, west] <;> ring
  nlinarith [norm_nonneg (port i u)]

private theorem norm_near (hu : 0 < u) (h : gap (port i u) w ≤ 16*u) :
    56*u ≤ ‖w‖ ∧ ‖w‖ ≤ 104*u := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp h
  have he : ‖w - port i u‖ ^ 2 ≤ (24*u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hx' hy'
    nlinarith only [hx', hy', sq_nonneg u]
  have hd : ‖w - port i u‖ ≤ 24*u := by nlinarith
  have h' := abs_le.mp ((abs_norm_sub_norm_le w (port i u)).trans hd)
  rw [norm_port i hu] at h'
  constructor <;> linarith

/-- The entire square of radius 16 about each port is in the collar
between radii 2/3 and 3/2 times the annulus boundary radius. -/
theorem pockets_in_collar (hu : 0 < u) (h : pockets c u w) :
    56*u ≤ ‖w‖ ∧ ‖w‖ ≤ 104*u := by
  cases c
  · exact norm_near (i := 1) hu h
  · change gap (east u) w ≤ 16*u ∨ gap (west u) w ≤ 16*u at h
    exact h.elim (norm_near (i := 0) hu) (norm_near (i := 2) hu)

private theorem opposite (hu : 0 < u) (hl : 56*u ≤ 80*s) (hh : 80*s ≤ 104*u)
    (h : gap (port i s) w ≤ s) : ¬pockets (!(word3BWB i)) u w := by
  intro hk
  fin_cases i
  · change gap (east s) w ≤ s at h
    change gap (north u) w ≤ 16*u at hk
    have hx : |w.re - 64*s| ≤ s := (max_le_iff.mp h).1
    have hy : |w.re - 0| ≤ 16*u := (max_le_iff.mp hk).1
    linarith [abs_le.mp hx, abs_le.mp hy]
  · change gap (north s) w ≤ s at h
    change gap (east u) w ≤ 16*u ∨ gap (west u) w ≤ 16*u at hk
    have hx : |w.re - 0| ≤ s := (max_le_iff.mp h).1
    rcases hk with he | hw
    · have hy : |w.re - 64*u| ≤ 16*u := (max_le_iff.mp he).1
      linarith [abs_le.mp hx, abs_le.mp hy]
    · have hy : |w.re - -64*u| ≤ 16*u := (max_le_iff.mp hw).1
      linarith [abs_le.mp hx, abs_le.mp hy]
  · change gap (west s) w ≤ s at h
    change gap (north u) w ≤ 16*u at hk
    have hx : |w.re - -64*s| ≤ s := (max_le_iff.mp h).1
    have hy : |w.re - 0| ≤ 16*u := (max_le_iff.mp hk).1
    linarith [abs_le.mp hx, abs_le.mp hy]

/-- Apply the angular estimate at the actual site radius, which may differ
from the prescribed landing radius throughout the collar. -/
theorem sector_avoids (hu : 0 < u) (hw : 0 ≤ (coord φ z w).im)
    (h : w ∈ RadialArm.halfSector φ z (arcs i)) :
    ¬pockets (!(word3BWB i)) u (coord φ z w) := by
  intro hk
  obtain ⟨hl,hh⟩ := pockets_in_collar hu hk
  let s := ‖coord φ z w‖ / 80
  have hs : 0 ≤ s := by unfold s; positivity
  have he : 80*s = ‖coord φ z w‖ := by unfold s; ring
  have hg : gap (port i s) (coord φ z w) ≤ s := near_of_arc hs hw
    (by rw [he, sub_self, abs_zero]; positivity) ⟨h.2.1.le,h.2.2.le⟩
  exact opposite hu (by rw [he]; exact hl) (by rw [he]; exact hh) hg hk

/-- No modifications to the witnesses from the guarded construction. -/
theorem collared_subset_cleared (ha : 0 < a) (hb : 0 < b) :
    Annular.collared T φ word3BWB arcs arcs (boundaryPoint φ t) (80*a) (80*b) ⊆
      cleared T φ t a b := by
  rintro ω ⟨l,hl,hd,hi,ho,hc⟩
  refine ⟨l,hl,hd,hi,ho,?_⟩
  intro i v hv
  have hy : 0 ≤ (coord φ (boundaryPoint φ t) (T.pos v)).im := by
    rw [coord, boundaryPoint, mul_sub, undo_rotation, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (show 0 < (Complex.exp (-(φ * Complex.I)) * T.pos v).im from
      ((hl i).choose_spec.2.2.1 v hv).2).le
  have he : ‖coord φ (boundaryPoint φ t) (T.pos v)‖ = ‖T.pos v - boundaryPoint φ t‖ :=
    RadialArm.norm_coord _ _
  constructor
  · intro h
    have hr := (pockets_in_collar ha h).2
    rw [he] at hr
    exact sector_avoids ha hy ((hc i v hv).1 (by linarith)) h
  · intro h
    have hr := (pockets_in_collar hb h).1
    rw [he] at hr
    exact sector_avoids hb hy ((hc i v hv).2 (by linarith)) h

theorem collared_subset_prepared (ha : 0 < a) (hb : 2*a ≤ b) (hd : 2*T.dMax ≤ a) :
    Annular.collared T φ word3BWB arcs arcs (boundaryPoint φ t) (80*a) (80*b) ⊆
      prepared T φ (boundaryPoint φ t) a b :=
  (collared_subset_cleared ha (by linarith)).trans (cleared_subset_prepared ha hb hd)

/-! ## The full critical cell range -/

/-- A uniform comparison for the adjusted annulus from the critical
extension estimate. Only the inner endpoint is trimmed after a doubling. -/
theorem four_doublings (h : CriticalArmSepQMStatement T) :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ a R : ℝ, s ≤ a → 40*(32*a) ≤ R → ∀ φ t : ℝ,
      let z := boundaryPoint φ t
      c * T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z (3*(32*a)) R) ≤
        T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z (80*a) (80*(R/5))) := by
  obtain ⟨q,_,s,_,hq,_,hs,_,_,_,_,_,hhalf⟩ :=
    h (j := 3) (by decide) word3BWB (1/200) (1/200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  have hs' := (max_le_iff.mp hs).1
  refine ⟨q^4, s, by positivity, hs', ?_⟩
  intro a R ha hR φ t
  have ha' := zero_lt_one.trans_le (hs'.trans ha)
  let P (r R : ℝ) :=
    T.critMeasure.real (halfPlaneArmEvent T φ word3BWB (boundaryPoint φ t) r R)
  have ext := (hhalf φ t).2.1
  have step (B r' : ℝ) (hB : R ≤ B) (hr' : 48*a ≤ r') :
      q * P (3*(32*a)) B ≤ P r' (2*B) :=
    (ext (3*(32*a)) B (by linarith) (by linarith)).1.trans
      (measureReal_mono (halfPlaneArmEvent_mono_inner (by linarith)))
  let p := P (3*(32*a))
  have h₁ : q * p R ≤ p (2*R) := step R _ le_rfl (by linarith)
  have h₂ : q * p (2*R) ≤ p (4*R) := by
    rw [show 4*R = 2*(2*R) by ring]; exact step _ _ (by linarith) (by linarith)
  have h₃ : q * p (4*R) ≤ p (8*R) := by
    rw [show 8*R = 2*(4*R) by ring]; exact step _ _ (by linarith) (by linarith)
  have h₄ : q * p (8*R) ≤ P (80*a) (80*(R/5)) := by
    rw [show 80*(R/5) = 2*(8*R) by ring]; exact step _ _ (by linarith) (by linarith)
  change q^4 * p R ≤ P (80*a) (80*(R/5))
  calc
    _ = q * (q * (q * (q * p R))) := by ring
    _ ≤ q * (q * (q * p (2*R))) := by gcongr
    _ ≤ q * (q * p (4*R)) := by gcongr
    _ ≤ q * p (8*R) := by gcongr
    _ ≤ _ := h₄

/-- Guarded separation supplies all exterior probabilities, uniformly in both
radii and in the location and orientation of the boundary. -/
theorem prepared_of_guarded (hBR : BollobasRiordanLR T) (h : Annular.GuardedData T) :
    ∃ η a₀ : ℝ, 0 < η ∧ 1 ≤ a₀ ∧ ∀ a R : ℝ, a₀ ≤ a → 40*(32*a) ≤ R → ∀ φ t : ℝ,
      let z := boundaryPoint φ t
      η * T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z (3*(32*a)) R) ≤
        T.critMeasure.real (prepared T φ z a (R/5)) := by
  obtain ⟨q,s,hq,hs,he⟩ := four_doublings (h.critical hBR)
  obtain ⟨c,m,hc,_,hg⟩ := h.half_clear (j := 3) (by decide) word3BWB
    (η := 1/200) (η' := 1/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  refine ⟨c*q, max s (max m (2*T.dMax)), mul_pos hc hq, hs.trans (le_max_left _ _), ?_⟩
  intro a R ha hR φ t
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp ha
  obtain ⟨hm,hd⟩ := max_le_iff.mp ha₂
  have ha' := zero_lt_one.trans_le (hs.trans ha₁)
  have hp := hg φ t (80*a) (80*(R/5)) arcs arcs (by linarith) (by linarith)
    arcs_separated arcs_separated
  dsimp only
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (he a R ha₁ hR φ t) hc.le).trans
    (hp.trans (measureReal_mono (collared_subset_prepared ha' (by linarith) hd)))

/-- The three-arm component of CriticalFive.Cells. The construction uses
the same RSW profile at every rotation and the same constants for all scales. -/
theorem cells_of_guarded (hBR : BollobasRiordanLR T) (h : Annular.GuardedData T)
    (s : ℝ) (F : ℝ → ℝ) (hrsw : ∀ L, HasUniformEuclideanRSW T halfParam s L F) :
    ∃ η δ r₀ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
        ∃ (D : Window T) (L : ℝ), D.angle = φ ∧ ThreeData D halfParam s L F η δ r R true := by
  obtain ⟨η,a₀,hη,h₀,hp⟩ := prepared_of_guarded hBR h
  obtain ⟨hs,hF,_⟩ := hrsw 1
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hd := T.dMax_pos
  refine ⟨η, price F, 32 * max s a₀, hη, price_pos (fun ρ hρ => (hF ρ hρ).1), ?_⟩
  intro r R hr hR φ
  have ha : max s a₀ ≤ r/32 := by linarith
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp ha
  have hq := hp (r/32) R ha₂ (by linarith) φ
  have hh := threeData_at (T := T) (φ := φ) (a := r/32) (b := R/5) (R := R)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ha₁ F
    (by linarith) (by linarith) hq
  rw [show 32*(r/32) = r by ring, show 640*(R/5) = 128*R by ring] at hh
  exact ⟨_, 128*R, rfl, hh⟩

/-- The critical BWB three-arm upper estimate for all rotations, including
the comparable-scale range and the diagonal r = R. -/
theorem upper_of_guarded (hBR : BollobasRiordanLR T) (h : Annular.GuardedData T) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word3BWB r R ≤ C * (r/R)^2 :=
  upper_of_cells hBR (cells_of_guarded hBR h)

end

end PercolationRSW.HalfPlanePacking.ThreePackingGeometry
