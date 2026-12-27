-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmSeparationInduction
public import PercolationRSW.FlatTrial

@[expose] public section

/-!
# Synchronized inner and outer separation trials

Each step multiplies the inner radius by four and divides the outer radius
by four. The intervening annulus can support the target of this step while
avoiding the supports of both tests at every earlier step.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairSchedule

open ArmSeparation (Event Window)
open GuardAnnuli (box)
open MeasureTheory PeriodicTriangulation
open scoped Classical

variable {r R : ℝ} {k d i j : ℕ}

def count (d : ℕ) : ℕ := (d - 12) / 4

def innerRadius (r : ℝ) (i : ℕ) : ℝ := 32 * r * 4 ^ i

def outerRadius (R : ℝ) (i : ℕ) : ℝ := R / (32 * 4 ^ i)

theorem active_span (hi : i < count d) : 4 * i + 16 ≤ d := by
  unfold count at hi
  omega

theorem window_pos (w : Window r R k d) : 0 < r ∧ 0 < R := by
  have hr : 0 < r := by linarith [w.near.2, pow_pos (by norm_num : (0 : ℝ) < 2) k]
  exact ⟨hr, by linarith [w.large]⟩

theorem inner_spacing (hr : 0 < r) (hj : j < i) :
    4 * innerRadius r j ≤ innerRadius r i := by
  unfold innerRadius
  rw [mul_left_comm, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

theorem outer_spacing (hR : 0 < R) (hj : j < i) :
    4 * outerRadius R i ≤ outerRadius R j := by
  unfold outerRadius
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 4 * (4 : ℝ) ^ j ≤ 4 ^ i := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hj
  linarith only [mul_le_mul_of_nonneg_left hp hR.le]

/-- The last active pair still has eight doublings between its radii. -/
theorem radii_gap (w : Window r R k d) (hi : i < count d) :
    256 * innerRadius r i ≤ outerRadius R i := by
  have hR : (2 : ℝ) ^ (d + 2) * r ≤ R := by
    rw [pow_add]
    linarith only [w.far.2,
      mul_le_mul_of_nonneg_left w.near.1 (by positivity : 0 ≤ (2 : ℝ) ^ d)]
  have he : 4 * i + 18 ≤ d + 2 := by
    have := active_span hi
    omega
  unfold innerRadius outerRadius
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (2 : ℝ) ^ (4 * i + 18) * r := by
      rw [show 4 * i + 18 = 2 * i + 2 * i + 18 by omega, pow_add, pow_add, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      ring
    _ ≤ 2 ^ (d + 2) * r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (window_pos w).1.le
    _ ≤ R := hR

theorem radii_bounds (w : Window r R k d) (hi : i < count d) :
    32 * r ≤ innerRadius r i ∧ 4 * innerRadius r i ≤ outerRadius R i ∧
      32 * outerRadius R i ≤ R := by
  obtain ⟨hr, hR⟩ := window_pos w
  have hp : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have ha : 32 * r ≤ innerRadius r i := le_mul_of_one_le_right (by positivity) hp
  refine ⟨ha, by linarith [radii_gap w hi], ?_⟩
  unfold outerRadius
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hp hR.le]

variable {T : PeriodicTriangulation} {p : unitInterval} {h η δ : ℝ}

/-- Only active indices require tests. The two directions share the
thickness and gate parameters and split the failure budget equally. -/
abbrev Tests (T : PeriodicTriangulation) (p : unitInterval) (r R : ℝ) (d : ℕ)
    (h η δ : ℝ) :=
  ∀ i, i < count d →
    Test T p false (innerRadius r i) h η (δ / 2) ×
    Test T p true (outerRadius R i) h η (δ / 2)

/-- To instantiate the schedule from `uniform_test`, it suffices to
provide tests at radii between `32 * r` and `R / 32`. -/
theorem tests_nonempty (w : Window r R k d)
    (ht : ∀ x : ℝ, 32 * r ≤ x → 32 * x ≤ R →
      ∀ out : Bool, Nonempty (Test T p out x h η (δ / 2))) :
    Nonempty (Tests T p r R d h η δ) := by
  refine ⟨fun i hi => ?_⟩
  obtain ⟨ha, hab, hb⟩ := radii_bounds w hi
  have hr := (window_pos w).1
  exact ⟨Classical.choice (ht _ ha (by linarith) false),
    Classical.choice (ht _ (by linarith) hb true)⟩

/-- One choice of parameters works for every schedule in the scale range
of the uniform rectangle estimate. Every active radius `x` satisfies
`32 * r ≤ x` and `16 * x ≤ L` under the stated cutoff conditions. -/
theorem uniform_tests {profile : ℝ → ℝ} (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < profile a ∧ profile a ≤ 1 / 2) :
    ∃ h η : ℝ, 0 < h ∧ h ≤ 1 / 10000 ∧ 0 < η ∧ η < (2 : ℝ) ^ (-(48 : ℤ)) ∧
      η ^ (1 / 16 : ℝ) ≤ h / 100 ∧ ∀ s : ℝ, ∃ a : ℝ, 1 ≤ a ∧
        ∀ {T : PeriodicTriangulation} {p : unitInterval} {r R L : ℝ} {k d : ℕ},
          HasUniformEuclideanRSW T p s L profile → ReimerInequality T p →
          a ≤ 32 * r → R ≤ 2 * L → Window r R k d → Nonempty (Tests T p r R d h η δ) := by
  obtain ⟨h, η, _, hh, hb, he, hu, hfit, hs⟩ := uniform_test (by positivity : 0 < δ / 2) hf
  refine ⟨h, η, hh, hb, he, hu, hfit, fun s => ?_⟩
  obtain ⟨a, ha, ht⟩ := hs s
  refine ⟨a, ha, ?_⟩
  intro T p r R L k d hRSW hre hr hL w
  apply tests_nonempty w
  intro x hx hx'
  exact (ht hRSW hre (hr.trans hx) (by linarith only [hx', hL])).2.2.2

variable (tests : Tests T p r R d h η δ)

def good (i : ℕ) : Event T :=
  if hi : i < count d then (tests i hi).1.event ∩ (tests i hi).2.event else ∅

def support (i : ℕ) : Finset T.V :=
  if hi : i < count d then (tests i hi).1.support ∪ (tests i hi).2.support else ∅

theorem good_eq (hi : i < count d) :
    good tests i = (tests i hi).1.event ∩ (tests i hi).2.event := dite_eq_left hi

theorem support_eq (hi : i < count d) :
    support tests i = (tests i hi).1.support ∪ (tests i hi).2.support := dite_eq_left hi

theorem good_dep (i : ℕ) (hi : i < count d) :
    DependsOnFinset (good tests i) (support tests i) := by
  rw [good_eq tests hi, support_eq tests hi]
  intro ω σ heq
  exact and_congr
    ((tests i hi).1.dep ω σ fun v hv => heq v (Finset.mem_union_left _ hv))
    ((tests i hi).2.dep ω σ fun v hv => heq v (Finset.mem_union_right _ hv))

theorem fail_le (i : ℕ) (hi : i < count d) :
    (T.percMeasure p).real (good tests i)ᶜ ≤ δ := by
  have inst : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  rw [good_eq tests hi, Set.compl_inter]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (tests i hi).1.fail (tests i hi).2.fail).trans (by linarith))

/-- A target can depend on the entire region between the two tests,
including the supports of the current tests. -/
def Localized (T : PeriodicTriangulation) (r R : ℝ) (i : ℕ) (U : Finset T.V) : Prop :=
  ∀ v ∈ U, 3 * innerRadius r i / 4 ≤ box (T.pos v) ∧ box (T.pos v) ≤ 5 * outerRadius R i / 4

theorem support_localized (w : Window r R k d) (hi : i < count d) :
    Localized T r R i (support tests i) := by
  obtain ⟨ha, hab, _⟩ := radii_bounds w hi
  have hr := (window_pos w).1
  rw [support_eq tests hi]
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨hl, hu⟩ := (tests i hi).1.localize v hv
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := (tests i hi).2.localize v hv
    constructor <;> linarith

/-- Both components of an earlier pair miss every localized target. -/
theorem disjoint_of_localized (w : Window r R k d) (hi : i < count d) (hj : j < i)
    {U : Finset T.V} (hu : Localized T r R i U) :
    Disjoint (support tests j) U := by
  obtain ⟨hr, hR⟩ := window_pos w
  rw [support_eq tests (hj.trans hi)]
  refine Finset.disjoint_left.mpr fun v hv hU => ?_
  obtain ⟨hl, hh⟩ := hu v hU
  rcases Finset.mem_union.mp hv with hv | hv
  · have ha : 0 < innerRadius r i := by unfold innerRadius; positivity
    linarith only [hl, ha, inner_spacing hr hj, ((tests j (hj.trans hi)).1.localize v hv).2]
  · have hb : 0 < outerRadius R i := by unfold outerRadius; positivity
    linarith only [hh, hb, outer_spacing hR hj, ((tests j (hj.trans hi)).2.localize v hv).1]

theorem support_disjoint (w : Window r R k d) (i : ℕ) (hi : i < count d) (j : ℕ)
    (hj : j < i) : Disjoint (support tests j) (support tests i) :=
  disjoint_of_localized tests w hi hj (support_localized tests w hi)

/-- Exact independence on every subfamily of active pairs. -/
theorem prob_trials_product (w : Window r R k d) (I : Finset ℕ) (hI : I ⊆ Finset.range (count d)) :
    (T.percMeasure p).real (⋂ i ∈ I, good tests i) =
      ∏ i ∈ I, (T.percMeasure p).real (good tests i) :=
  ArmSeparation.prob_trials_product p (good_dep tests) (support_disjoint tests w) I hI

/-- Charge the source to the first simultaneous success or to failure
of every pair. The source needs no localization, and the current target
may depend on both current tests. This also covers an empty schedule. -/
theorem prob_le_first_sum (w : Window r R k d)
    {A : Event T} {B : ℕ → Event T} {U : ℕ → Finset T.V}
    (hB : ∀ i < count d, DependsOnFinset (B i) (U i))
    (hU : ∀ i < count d, Localized T r R i (U i))
    (hsep : ∀ i (hi : i < count d), A ∩ (tests i hi).1.event ∩ (tests i hi).2.event ⊆ B i) :
    (T.percMeasure p).real A ≤
      (∑ i ∈ Finset.range (count d), δ ^ i * (T.percMeasure p).real (B i)) + δ ^ count d := by
  refine ArmSeparation.prob_le_first_sum p (good_dep tests) hB (support_disjoint tests w)
    (fun i hi _ hj => disjoint_of_localized tests w hi hj (hU i hi)) (fail_le tests) ?_
  rintro i hi ω ⟨hA, _, hg⟩
  rw [good_eq tests hi] at hg
  exact hsep i hi ⟨⟨hA, hg.1⟩, hg.2⟩

end PercolationRSW.ArmSweep.Flat.PairSchedule
