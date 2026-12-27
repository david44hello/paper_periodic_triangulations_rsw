-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodJoin

@[expose] public section

/-!
# Paying for the five-arm switch

The first two monochrome tests force a white component and a crossing on
its black boundary. Sum over just the observed component and its boundary,
retaining the remote white bar. On each such event pay for two more tests
on the untouched sites. The switch lies in the prescribed cell. This
establishes the local mass estimate from guarded separation and RSW.
-/

namespace PercolationRSW.FiveQuad.Pool

open MeasureTheory SimpleGraph PeriodicTriangulation SwitchProbability
open SwitchConstruction SwitchArrival FiveArmSwitch Aim FloodWall
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {u v w z : T.V} {K : Finset T.V} {c : Bool}

variable {p : unitInterval} {q : ℝ}

local instance : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)

def goal (T : PeriodicTriangulation) (o : ℂ) (r R : ℝ) :=
  switchIn (domain T R) (ends T R) true (openDisk o (2*r))

theorem finish (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (prices : Prices T p budget r q) (hq : 0 ≤ q) (h : Ready T o r K) :
    P ((ext T o r R).atTrace (record T o r K)) * (q*q) ≤
      P ((ext T o r R).atTrace (record T o r K) ∩ goal T o r R) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  let e := ext T o r R
  let H := record T o r K
  have h' := (dark T o r K hp).two (light T o r K hp) prices hq (e.at_dep H)
    (e.at_local (dark_compatible hr) (dark_fresh hp))
    (e.at_local (upper_compatible hr) (upper_fresh hp)) (probes_apart hp)
  refine h'.trans (measureReal_mono ?_)
  rintro ω ⟨⟨he,hb⟩,hw⟩
  obtain ⟨k,hk,hd⟩ := routes he.1
  obtain ⟨m⟩ := h.wall
  exact ⟨he, joined m hr hR ho hp he.2.1 h.height hk hd he.2.2 hb hw⟩

theorem pay (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (prices : Prices T p budget r q) (hq : 0 ≤ q) :
    P (ext T o r R).event * q^4 ≤ P (goal T o r R) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  let e := ext T o r R
  let hist := fun i : ↥(indices T o r) => record T o r i.val
  let A := (cap T o r hp).success true ∩ (start T o r hp).success false
  have h₁ : P e.event * (q*q) ≤ P (e.event ∩ A) := by
    rw [show e.event ∩ A = (e.event ∩ (cap T o r hp).success true) ∩ (start T o r hp).success false
      from (Set.inter_assoc ..).symm]
    exact (cap T o r hp).two (start T o r hp) prices hq e.dep
      (e.local_of_compatible (cap_compatible hr)) (e.local_of_compatible (bottom_compatible hr))
      (start_apart hp)
  have h₂ : P (e.event ∩ A) * (q*q) ≤ P (e.event ∩ goal T o r R) := by
    apply alternatives e.dep (measurableSet_switchIn ..) hist record_disjoint
      (fun _ _ h => record_cover hr hp h) (mul_nonneg hq hq)
    intro i _
    exact finish hr hR ho prices hq (Finset.mem_filter.mp i.property).2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq hq)).trans
    (h₂.trans (measureReal_mono Set.inter_subset_right)))
  unfold e
  exact le_of_eq (by ring)

/-- The switching probability itself now has no independent construction
input. The common square is chosen at scale 64R. -/
theorem mass (hBR : BollobasRiordanLR T) (hg : Annular.GuardedData T) : MassAt T 64 := by
  obtain ⟨q,s,hq,hs,he⟩ := Aim.exterior hBR hg SwitchArrival.separated (by norm_num)
  obtain ⟨a,f,_,hf,hrsw⟩ := critical_uniform_rsw_of_br T hBR
  have hp := (hf budget.aspect budget.aspect_pos).1
  let d := f budget.aspect ^ budget.count
  have hd : 0 < d := pow_pos hp _
  refine ⟨d^4*q, max s (max (100*T.dMax) (max T.dLambda (a/budget.scale))), by positivity, ?_⟩
  intro r R hr hR x hx
  simp only [max_le_iff] at hr
  obtain ⟨hsr,hm,hΛ,hscale⟩ := hr
  have hr' := zero_lt_one.trans_le (hs.trans hsr)
  obtain ⟨y,hy,hex⟩ := he hsr hR x hx
  have hy' : ‖y‖ ≤ 64*R/100 := by
    have ha := hx (show x ∈ openDisk x (4*r) by simp [openDisk,hr'])
    change ‖x-0‖ < R/2 at ha
    rw [sub_zero] at ha
    have hh := norm_add_le (y-x) x
    rw [sub_add_cancel] at hh
    linarith
  have hprice : Prices T halfParam budget r d :=
    prices_of_rsw hrsw (by rw [mul_comm]; exact (div_le_iff₀ budget.scale_pos).mp hscale)
  have hprob := pay hm (by linarith : 2560*r ≤ 64*R) hy' hprice hd.le
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure; infer_instance
  rw [mul_assoc, mul_comm (d^4)]
  refine (mul_le_mul_of_nonneg_right (hex.trans (measureReal_mono routes_subset))
    (pow_nonneg hd.le 4)).trans (hprob.trans (measureReal_mono ?_))
  rintro ω ⟨v,hv,hw⟩
  refine ⟨v,?_,hw⟩
  change ‖T.pos v-y‖ < 2*r at hv
  change ‖T.pos v-x‖ < 4*r
  have ht := norm_add_le (T.pos v-y) (y-x)
  rw [sub_add_sub_cancel] at ht
  linarith

end

end PercolationRSW.FiveQuad.Pool

namespace PercolationRSW

variable {T : PeriodicTriangulation}

/-- All five-arm and half-plane bounds from one guarded separation input. -/
theorem critical_five_of_guarded (hBR : BollobasRiordanLR T) (hg : Annular.GuardedData T) :
    CriticalFiveArmStatement T :=
  (FiveQuad.Pool.mass hBR hg).critical (by norm_num) hBR (hg.long hBR) (hg.cells hBR)

/-- Theorem 1.1 follows from the two estimates and guarded separation
for long annuli with several arms. -/
theorem theorem_1_1_of_guarded (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T)
    (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (hg : Annular.GuardedData T) : Theorem_1_1_Statement T := by
  have hr := thm_thm_2_13_all_scales_rsw T hBR
  have hf := critical_five_of_guarded hBR hg
  exact ⟨hr, thm_prop_2_14_part1_one_arm_decay T hr, hf,
    Garban.Grid.Ports.strict hBR hReimer hf (hg.long hBR), hg.critical hBR⟩

end PercolationRSW
