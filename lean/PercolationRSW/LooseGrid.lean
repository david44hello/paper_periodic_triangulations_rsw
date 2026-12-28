-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PivotalExterior
public import PercolationRSW.LooseSides
public import PercolationRSW.TwoExits
public import PercolationRSW.LooseScales
public import PercolationRSW.FlatObstruction

@[expose] public section

/-!
# A strict four-arm exponent from the two-arm estimate and gluing

The order at the exits of the local three paths is not an input.
The flat-side cost is controlled by two opposite colors in either order
and one disjoint arm. We choose the corner radius first and then make
the thickness small enough for the remaining power to absorb the number
of flat-side tests.
-/

namespace PercolationRSW.Garban.Grid

open MeasureTheory PeriodicTriangulation QuadDisk

noncomputable section

variable {T : PeriodicTriangulation} {r R t δ p u C B s K ρ : ℝ}

def cornerCost (u C t : ℝ) := C * (8*t)^u
def sideCost (u C B δ t : ℝ) := 4*B*C * (6*δ/t)^(1+u)

theorem errors {hR : 2*T.dMax ≤ R} {j : Fin (size r R)}
    (hr : 0 < r) (hscale : 100*r ≤ R)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (ht : 0 < t) (ht' : t ≤ 1/9) (hsep : 48 * δ ≤ t)
    (hm : 20 * (T.dMax + T.dLambda) ≤ δ*r)
    (hside : ∀ (c : Bool) (z : Side),
      T.critMeasure.real (z.loose T c (3*δ*r) (t*r/2)) ≤ sideCost u C B δ t)
    (hcorner : ∀ c : Bool,
      alphaArm T halfParam (fun _ : Fin 1 => c) (2*t*r) (r/4) ≤ cornerCost u C t)
    (hC : 0 < C) (hB : 0 < B)
    (hg : GoodScale T (1+u/2) r R) (hc : OuterJoin T s K) (hs : s ≤ r)
    (hp : 0 < p)
    (hland : p * alphaArm T halfParam word4Alt r R ≤
      T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j))
    (hring : ρ ≤ T.critMeasure.real ((quad T hR).A r δ j))
    (he : (4*C*(8*t)^u + 4*(4*B*C)*(6*δ/t)^(1+u)/δ)*(K*16^(1+u/2)/p) ≤ 1/4) :
    (quad T hR).BoxBounds r δ ρ p (1/4) j := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  let Q := quad T hR
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hmesh : 20*T.dMax ≤ δ*r := by linarith
  have hmesh' : 20*T.dMax ≤ r := Flat.mesh hm hr hsmall
  have hfull : Q.Full r δ j := quad_full hR hr (by linarith) hδ j
  have hpiv : p * alphaArm T halfParam word4Alt r R ≤ T.critMeasure.real (Q.F r δ j) :=
    hland.trans (measureReal_mono
      (hfull.landings hr (by linarith) hδ hmesh' (by linarith [T.dMax_pos])))
  have hK : 0 < K := zero_lt_one.trans_le hc.2.1
  have hcompare : T.critMeasure.real (outer T (center r R j) r R) ≤
      (K*16^(1+u/2)/p) * T.critMeasure.real (Q.F r δ j) := by
    refine (hg.outer_le hc hs hr hmesh' hscale _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpiv (by positivity :
      0 ≤ K*16^(1+u/2)/p))
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  obtain ⟨hb, hw⟩ := Flat.both_local Q j hr hscale hδ hsmall ht' (by linarith)
    hm (quad_central hR) (quad_complete hR)
  have err (c : Bool) (E : Set (T.V → Bool))
      (hcov : LocalCoverLoose T (center r R j) c r δ 4 t (Q.F r δ j \ E)) :
      T.critMeasure.real (Q.F r δ j \ E) ≤ 1/4 * T.critMeasure.real (Q.F r δ j) := by
    have out : Q.F r δ j \ E ⊆ outer T (center r R j) r R :=
      fun _ h => pivotal_outer hr hscale hδ hmesh' j h.1
    have hv : 0 ≤ sideCost u C B δ t := by unfold sideCost; positivity
    have hu : 0 ≤ cornerCost u C t := by unfold cornerCost; positivity
    refine (hcov.estimate out hr hscale hδ ht' hsep hmesh hv (hcorner c) (hside c)).trans ?_
    refine (mul_le_mul_of_nonneg_left hcompare (by positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    unfold cornerCost sideCost
    simpa only [mul_assoc] using he
  exact ⟨hring, hpiv, err true _ hb, err false _ hw⟩

/-- Single common lower coefficient for four arms crossing from each
core to its own four sides of the induced quadrilateral. -/
def FourLandings (T : PeriodicTriangulation) : Prop :=
  ∃ p s : ℝ, 0 < p ∧ 1 ≤ s ∧ ∀ {r R δ : ℝ} (hR : 2 * T.dMax ≤ R),
    s ≤ r → 6 * r ≤ R → δ ≤ 1/5 → ∀ j : Fin (size r R),
      p * alphaArm T halfParam word4Alt r R ≤
        T.critMeasure.real ((quad T hR).EB r δ j ∩ (quad T hR).EW r δ j)

set_option maxHeartbeats 800000 in
/-- Conditional on gluing and the four landings, the actual disk, its
complementarity, all side covers and the comparison at good scales are
constructed in the proof. -/
theorem FourLandings.strict (h : FourLandings T)
    (hRsw : AllScalesRSWStatement T) (hReimer : ReimerInequality T halfParam)
    (hc : OuterJoin T s K) (hf : CriticalFiveArmStatement T) :
    FourArmStrictStatement T := by
  obtain ⟨u, C, hu, hC, hone⟩ := thm_prop_2_14_part1_one_arm_decay T hRsw
  obtain ⟨_, B, r₅, hb, hb', _, htwo⟩ := hf
  have hB := hb.trans_le hb'
  obtain ⟨p, s₀, hp, _, hland⟩ := h
  have hK := zero_lt_one.trans_le hc.2.1
  obtain ⟨t, δ, ht, ht', hδ, hsmall, hsep, he⟩ :=
    choose_loose hu hC (show 0 < 4*B*C by positivity)
      (show 0 < K * 16^(1+u/2) / p by positivity)
  obtain ⟨sA, a, ha, hA⟩ := Frame.ring hRsw δ hδ hsmall
  let d := max 1 (max r₅ (20 * (T.dMax + T.dLambda)))
  let c := Real.sqrt (C * 4 ^ u) / (a * (3 / 4) * p * Real.sqrt (1 / 36))
  suffices ∃ M : ℝ, 0 < M ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T halfParam word4Alt r R ≤ M * (r/R)^(1+u/2) by
    obtain ⟨M, hM, h⟩ := this
    exact ⟨u/2, M, by linarith, hM, h⟩
  refine of_good_scales (le_max_left 1 (max (max (max s s₀) sA) (d / δ))) (by positivity)
    (by unfold c; positivity : 0 < c) ?_
  intro r R hstart hscale hgood
  obtain ⟨hr₁, hs⟩ := max_le_iff.mp hstart
  have hr : 0 < r := by linarith
  obtain ⟨hss, hd'⟩ := max_le_iff.mp hs
  obtain ⟨hss', hsa⟩ := max_le_iff.mp hss
  obtain ⟨hs', hstart⟩ := max_le_iff.mp hss'
  have hd : d ≤ δ * r := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hd'
  obtain ⟨h₁, h₃⟩ := max_le_iff.mp hd
  obtain ⟨h₅, hm⟩ := max_le_iff.mp h₃
  have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hmesh : 20*T.dMax ≤ δ*r := by linarith
  have hm' : 20*T.dMax ≤ r := Flat.mesh hm hr hsmall
  have hR : 2*T.dMax ≤ R := by linarith [T.dMax_pos]
  have hshort : δ ≤ 1/5 := hsmall.le.trans (by norm_num)
  obtain ⟨hw, hw', hwide, _⟩ := loose_widths hr hδ ht' hsep hmesh
  have hwidth := mul_le_mul_of_nonneg_right hsep hr.le
  have hcorner (c : Bool) :
      alphaArm T halfParam (fun _ : Fin 1 => c) (2*t*r) (r/4) ≤ cornerCost u C t := by
    unfold cornerCost
    rw [← corner_power (r := r) hr]
    exact hone c (by linarith) (by linarith [T.dMax_pos])
  have hside (c : Bool) (z : Side) :
      T.critMeasure.real (z.loose T c (3*δ*r) (t*r/2)) ≤ sideCost u C B δ t := by
    have hpair := (htwo (show r₅ ≤ 3*δ*r by linarith)
      (show 3*δ*r ≤ t*r/2/2 by linarith)).2.2.2.2 z.φ
    have h₀ : 10*T.dMax ≤ 3*δ*r := by linarith [T.dMax_pos]
    unfold sideCost
    rw [← side_power ht hr]
    exact z.loose_le hReimer h₀ hwide (unordered_three_subset (φ := z.φ) (t := z.t) (c := c) h₀ hwide) hB
      (hone _ (by linarith) (by linarith [T.dMax_pos])) hpair.1 hpair.2.1
  refine Quad.bound (Q := quad T hR) ?_ hr (by linarith) hδ hm' ha hp
    (le_refl (1/4 : ℝ)) hC (hone true hr₁ (by linarith))
  intro j
  exact errors hr hscale hδ hsmall ht ht' hsep hm hside hcorner hC hB hgood hc hs' hp
    (hland hR hstart (by linarith) hshort j)
    (hA _ j hsa (quad_full hR hr (by linarith) hδ j)) he

end
end PercolationRSW.Garban.Grid
