-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatSource
public import PercolationRSW.PairSchedule

@[expose] public section

/-!
# Simultaneous first-success estimate on the original annulus

Disjoint supports of the successive pairs pay for the earlier failures.
The event charged at the first success contains only disjoint arms with
two separated, genuine free ends in the intervening band. Its definition
contains neither the original arms nor an exploration history.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli PeriodicTriangulation MeasureTheory
open ArmSeparation (Window Event)
open PairSchedule (innerRadius outerRadius count)

variable {T : PeriodicTriangulation} {p : unitInterval} {j k d : ℕ}
  {r R h η δ : ℝ} {word : Fin j → Bool} {half : Bool}

def atPair (T : PeriodicTriangulation) (half : Bool) (r R h η : ℝ)
    {j : ℕ} (word : Fin j → Bool) (i : ℕ) : Event T :=
  paired T half (innerRadius r i) (outerRadius R i) h η word

theorem first_sum (w : Window r R k d) (hr : 4*T.dMax ≤ r)
    (tests : PairSchedule.Tests T p r R d h η δ)
    (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ)))
    (hf : η ^ (1 / 16 : ℝ) ≤ h / 100) :
    (T.percMeasure p).real (source T half word r R) ≤
      (∑ i ∈ Finset.range (count d), δ^i *
        (T.percMeasure p).real (atPair T half r R h η word i)) + δ^count d := by
  have small : η ≤ 1/100 := hu.le.trans (by norm_num)
  refine PairSchedule.prob_le_first_sum tests w
    (U := fun i => band T (innerRadius r i) (outerRadius R i)) ?_ ?_ ?_
  · intro i hi
    exact paired_dep (tests i hi).1.input.size (tests i hi).2.input.size small
  · intro i _ v hv
    exact (Finset.mem_filter.mp hv).2
  · rintro i hi ω ⟨⟨hω,hin⟩,hout⟩
    obtain ⟨ha,hab,hb⟩ := PairSchedule.radii_bounds w hi
    have sz := (tests i hi).2.input.size
    have hpow := Real.rpow_le_rpow_of_exponent_ge he (by linarith : η ≤ 1)
      (by norm_num : (1/16 : ℝ) ≤ 3/4)
    have hrad : rad η (8*outerRadius R i) (3/4) ≤ outerRadius R i/4 := by
      unfold rad
      linarith [mul_le_mul_of_nonneg_right (hpow.trans hf)
        (show 0 ≤ 8*outerRadius R i by linarith [sz.rp]),sz.small,sz.rp]
    exact paired_subset hr ha hb hab he hrad (tests i hi).1 (tests i hi).2
      ⟨hω,hin,hout⟩

/-- Both domains and every word, including words with adjacent equal
letters, use one choice of constants. The test is entirely internal. -/
theorem critical_first_sum (T : PeriodicTriangulation) (br : BollobasRiordanLR T)
    (re : ReimerInequality T halfParam) (hδ : 0 < δ) :
    ∃ h η s : ℝ, 0 < h ∧ h ≤ 1/10000 ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      η^(1/16 : ℝ) ≤ h/100 ∧ max 1 (10*(T.dMax+T.dLambda)) ≤ s ∧
      ∀ {j : ℕ} (word : Fin j → Bool) (half : Bool) {r R : ℝ} {k d : ℕ},
        s ≤ r → Window r R k d →
          T.critMeasure.real (source T half word r R) ≤
            (∑ i ∈ Finset.range (count d), δ^i *
              T.critMeasure.real (atPair T half r R h η word i)) + δ^count d := by
  obtain ⟨s,f,_,hf,rsw⟩ := critical_uniform_rsw_of_br T br
  obtain ⟨h,η,hh,hb,he,hu,hfit,base⟩ := PairSchedule.uniform_tests hδ hf
  obtain ⟨a,ha,ht⟩ := base s
  refine ⟨h,η,max (max 1 (10*(T.dMax+T.dLambda))) (max a (4*T.dMax)),hh,hb,he,hu,hfit,
    le_max_left _ _,?_⟩
  intro j word half r R k d hr hw
  obtain ⟨_,hr',hr''⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hr
  obtain ⟨tests⟩ := ht (rsw R) re (by linarith) (by linarith [hw.large]) hw
  exact first_sum hw hr'' tests he hu hfit

end PercolationRSW.ArmSweep.Flat
