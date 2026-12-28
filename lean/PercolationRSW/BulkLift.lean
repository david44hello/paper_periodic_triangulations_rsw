-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrder
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Real angle lifts for square annuli

Use the covering of the additive circle to lift an arbitrary continuous curve
avoiding the origin. The lifted coordinates are angle and square radius.
Prescribing the terminal angle allows the different arms to be lifted using
the same cut on the outer rim.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Set GuardAnnuli Real

variable {z w : ℂ} {p : unitInterval → ℂ} {θ : unitInterval → ℝ} {a b : ℝ}

theorem angle_bounds (z : ℂ) : 0 ≤ posAngle z ∧ posAngle z < 2 * π := by
  unfold posAngle
  split <;> constructor <;> linarith [z.arg_le_pi, z.neg_pi_lt_arg, pi_pos]

theorem coe_angle (z : ℂ) : (posAngle z : Real.Angle) = z.arg := by
  unfold posAngle
  split <;> simp [Real.Angle.coe_add, Real.Angle.coe_two_pi]

theorem ne_zero_of_box_pos (hz : 0 < box z) : z ≠ 0 := by
  rintro rfl
  simp [box] at hz

/-- A ray meets a square of positive radius at just one point. -/
theorem eq_of_box_angle (hz : 0 < box z) (hr : box z = box w)
    (he : (z.arg : Real.Angle) = w.arg) : z = w := by
  have ha := congrArg Real.Angle.toReal he
  rw [Real.Angle.toReal_coe,Real.Angle.toReal_coe,Complex.toIocMod_arg,Complex.toIocMod_arg] at ha
  have hm := (Complex.arg_eq_arg_iff (ne_zero_of_box_pos hz)
    (ne_zero_of_box_pos (hz.trans_eq hr))).mp ha
  let c := ‖w‖ / ‖z‖
  have hc : 0 ≤ c := by unfold c; positivity
  have e : (c : ℂ) * z = w := by simpa [c] using hm
  have h : box ((c : ℂ) * z) = c * box z := by
    simp [box, Complex.mul_re, Complex.mul_im, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]
  rw [e,← hr] at h
  have ec : c = 1 := mul_right_cancel₀ hz.ne' (h.symm.trans (one_mul _).symm)
  simpa [ec] using e

/-- A real angle along a curve. This definition does not fix a branch. -/
structure Lift (p : unitInterval → ℂ) (θ : unitInterval → ℝ) : Prop where
  continuous : Continuous θ
  angle : ∀ t, (θ t : Real.Angle) = (p t).arg

theorem lift_start (hp : Continuous p) (hn : ∀ t, p t ≠ 0)
    (ha : (a : Real.Angle) = (p 0).arg) :
    ∃ θ, Lift p θ ∧ θ 0 = a := by
  have cov : IsCoveringMap (Real.Angle.coe : ℝ → Real.Angle) :=
    AddCircle.isCoveringMap_coe (2 * π)
  let f : C(unitInterval, Real.Angle) :=
    ⟨fun t => (p t).arg, continuous_iff_continuousAt.mpr
      (fun t => (Complex.continuousAt_arg_coe_angle (hn t)).comp hp.continuousAt)⟩
  exact ⟨cov.liftPath f a ha.symm,
    ⟨(cov.liftPath f a ha.symm).continuous,fun t => congrFun (cov.liftPath_lifts f a ha.symm) t⟩,
    cov.liftPath_zero f a ha.symm⟩

theorem lift_end (hp : Continuous p) (hn : ∀ t, p t ≠ 0)
    (hb : (b : Real.Angle) = (p 1).arg) :
    ∃ θ, Lift p θ ∧ θ 1 = b := by
  obtain ⟨φ,hφ,h₀⟩ := lift_start (p := p ∘ unitInterval.symm) (a := b)
    (hp.comp unitInterval.continuous_symm) (fun t => hn _) (by simpa using hb)
  refine ⟨φ ∘ unitInterval.symm,⟨hφ.continuous.comp unitInterval.continuous_symm,?_⟩,
    by simpa using h₀⟩
  intro t
  simpa using hφ.angle (unitInterval.symm t)

theorem Lift.turn (h : Lift p θ) : Lift p (fun t => θ t + 2 * π) := by
  refine ⟨h.continuous.add continuous_const,fun t => ?_⟩
  rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero,h.angle]

/-- A traversal may return to either boundary arbitrarily often. -/
structure Traversal (a b : ℝ) (p : unitInterval → ℂ) : Prop where
  continuous : Continuous p
  start : box (p 0) = a
  finish : box (p 1) = b
  band : ∀ t, box (p t) ∈ Icc a b

theorem Traversal.lift (h : Traversal a b p) (ha : 0 < a) :
    ∃ θ, Lift p θ ∧ θ 1 = posAngle (p 1) :=
  lift_end h.continuous (fun t => ne_zero_of_box_pos (ha.trans_le (h.band t).1)) (coe_angle _)

end PercolationRSW.ArmSweep.Flat.BulkLift
