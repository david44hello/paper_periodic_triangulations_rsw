-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatEstimate
public import PercolationRSW.PairSumBare
public import PercolationRSW.RigidMotionPasses

@[expose] public section

/-!
# A fixed-ratio comparison suffices for the synchronized estimate

The test parameters are chosen before any arm reaches a free window.
The route to a prescribed pattern is needed only between a square and
a concentric circle at a fixed multiple of its radius. Later growth is
along the fixed rays. This order of choices separates the geometric
cost per step from the accuracy of the free landings.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open Annular Annular.Turn PeriodicTriangulation
open ArmSeparation (Window)
open PairSchedule (innerRadius outerRadius count)

variable {T : PeriodicTriangulation} {φ ε α h η r R a b δ K C : ℝ} {x : ℂ}
  {j k d : ℕ} {word : Fin j → Bool} {A : Fin j → AngleArc} {half : Bool}

def target (T : PeriodicTriangulation) (half : Bool) (word : Fin j → Bool)
    (A : Fin j → AngleArc) (ε r R : ℝ) : Annular.Event T :=
  if half then bare T (rotHalfPlane 0) 0 word (halfEnds 0 0 A) ε r (R/6)
  else bare T Set.univ 0 word (bulkEnds 0 A) ε r (R/6)

theorem source_bulk :
    source (T.reframe 0 x) false word r R = block x (armEvent T word x) r R :=
  T.reframe_block_zero_armEvent x word r R

theorem source_half (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0) :
    source (T.reframe φ x) true word r R = block x (halfPlaneArmEvent T φ word x) r R :=
  T.reframe_block_halfPlaneArmEvent φ x word r R hx

theorem target_bulk :
    target (T.reframe 0 x) false word A ε r R =
      bare T Set.univ x word (bulkEnds x A) ε r (R/6) :=
  T.reframe_bare_bulk x word A ε r (R/6)

theorem target_half (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0) :
    target (T.reframe φ x) true word A ε r R =
      bare T (rotHalfPlane φ) x word (halfEnds φ x A) ε r (R/6) :=
  T.reframe_bare_halfPlane φ x word A ε r (R/6) hx

/-- This estimate concerns the actual ordered block event on the left,
even though no angular condition is imposed on the right. -/
theorem uniform_first_sum (T : PeriodicTriangulation) (br : BollobasRiordanLR T)
    (re : ReimerInequality T halfParam) (hδ : 0 < δ) :
    ∃ h η s : ℝ, 0 < h ∧ h ≤ 1/10000 ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      η^(1/16 : ℝ) ≤ h/100 ∧ max 1 (10*(T.dMax+T.dLambda)) ≤ s ∧
      ∀ (φ : ℝ) (x : ℂ) {j : ℕ} (word : Fin j → Bool) (half : Bool) {r R : ℝ} {k d : ℕ},
        s ≤ r → Window r R k d →
          T.critMeasure.real (source (T.reframe φ x) half word r R) ≤
            (∑ i ∈ Finset.range (count d), δ^i *
              T.critMeasure.real (atPair (T.reframe φ x) half r R h η word i)) + δ^count d := by
  obtain ⟨s,f,_,hf,rsw⟩ := critical_uniform_rsw_of_br T br
  obtain ⟨h,η,hh,hb,he,hu,hfit,base⟩ := PairSchedule.uniform_tests hδ hf
  obtain ⟨a,ha,ht⟩ := base s
  refine ⟨h,η,max (max 1 (10*(T.dMax+T.dLambda))) (max a (4*T.dMax)),hh,hb,he,hu,hfit,
    le_max_left _ _,?_⟩
  intro φ x j word half r R k d hr hw
  have hb' := (max_le_iff.mp (max_le_iff.mp hr).2)
  obtain ⟨tests⟩ := ht ((rsw R).reframe φ x) (re.reframe φ x)
    (by linarith [hb'.1]) (by linarith [hw.large]) hw
  exact first_sum hw (by rw [T.reframe_dMax]; exact hb'.2) tests he hu hfit

/-- We translate in the plane. In the half-plane we move its boundary
point to zero and take its inward normal to the positive imaginary axis. -/
def Positioned (half : Bool) (φ : ℝ) (x : ℂ) : Prop :=
  if half then ∃ t : ℝ, x = Complex.exp (φ * Complex.I) * (t : ℂ) else φ = 0

/-- All scale-dependent extension is separated from the fixed-ratio step.
The price K must be chosen before h and η. -/
def Growth (T : PeriodicTriangulation) (word : Fin j → Bool) (A : Fin j → AngleArc)
    (ε K s : ℝ) : Prop :=
  ∀ (φ : ℝ) (x : ℂ) (half : Bool), Positioned half φ x →
    ∀ (i : ℕ) (r R : ℝ), s ≤ r →
    256*(4^i*r) ≤ R/4^i →
    T.critMeasure.real (target (T.reframe φ x) half word A ε (4^i*r) (R/4^i)) ≤
      K^i * T.critMeasure.real (target (T.reframe φ x) half word A ε r R)

/-- The outstanding local comparison. Its source already has actual
separated box crossings at both ends. The endpoints need not yet have
the correct order. The two intervening radius ratios are fixed. -/
def Rebox (T : PeriodicTriangulation) (word : Fin j → Bool) (A : Fin j → AngleArc)
    (ε h η C s : ℝ) : Prop :=
  ∀ (φ : ℝ) (x : ℂ) (half : Bool) (a b : ℝ), s ≤ a → 256*a ≤ b →
    T.critMeasure.real (paired (T.reframe φ x) half a b h η word) ≤
      C * T.critMeasure.real (target (T.reframe φ x) half word A ε (a/32) (32*b))

theorem charge {s : ℝ} (hg : Growth T word A ε K s) (hb : Rebox T word A ε h η C s)
    (pos : Positioned half φ x) (hC : 0 ≤ C) (hr : s ≤ r)
    (hw : Window r R k d) (i : ℕ) (hi : i < count d) :
    T.critMeasure.real (atPair (T.reframe φ x) half r R h η word i) ≤
      C * K^i * T.critMeasure.real (target (T.reframe φ x) half word A ε r R) := by
  have hp := (PairSchedule.window_pos hw).1
  have hd := PairSchedule.radii_gap hw hi
  obtain ⟨ha,_,_⟩ := PairSchedule.radii_bounds hw hi
  have h₁ : innerRadius r i / 32 = 4^i*r := by unfold innerRadius; ring
  have h₂ : 32*outerRadius R i = R/4^i := by unfold outerRadius; ring
  have hm := hb φ x half _ _ (by linarith : s ≤ innerRadius r i) hd
  rw [h₁,h₂] at hm
  rw [mul_assoc]
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact hg φ x half pos i r R hr (by rw [← h₁,← h₂]; linarith)

end PercolationRSW.ArmSweep.Flat
