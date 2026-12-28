-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmSeparationInduction

@[expose] public section

/-!
# First success for synchronized trials at the two ends of a span

One trial tests both ends. Its failure budget depends only on the growth
factor `K` and the prior parameters `q, j`. The reboxing prefactor `C` and
the size of a finite landing grid can therefore be chosen after the trials
have been tuned.
-/

namespace PercolationRSW.ArmSeparation.PairSum

open MeasureTheory

noncomputable section

variable {d j : ℕ} {q K C x : ℝ}

/-- Each trial uses two doublings at each end, reserving twelve in the middle. -/
def trials (d : ℕ) : ℕ := (d - 12) / 4

/-- Includes the zero-trial case and the extra power in the prior. -/
theorem span_le (d : ℕ) : d + 1 ≤ 4 * trials d + 16 := by
  unfold trials
  omega

/-- A lower bound per doubling, truncated so that larger spans cost more. -/
def base (q : ℝ) (j : ℕ) : ℝ := min 1 (q ^ j)

theorem base_pos (hq : 0 < q) (j : ℕ) : 0 < base q j :=
  lt_min zero_lt_one (pow_pos hq j)

/-- Per-trial failure budget, chosen before any reboxing prefactor. -/
def budget (K q : ℝ) (j : ℕ) : ℝ := min (1 / (4 * K)) (base q j ^ 4)

theorem budget_pos (hK : 1 ≤ K) (hq : 0 < q) (j : ℕ) : 0 < budget K q j := by
  have := zero_lt_one.trans_le hK
  exact lt_min (by positivity) (pow_pos (base_pos hq j) _)

theorem budget_ratio (hK : 1 ≤ K) (q : ℝ) (j : ℕ) : budget K q j * K < 1 / 2 := by
  have h : 0 < K := zero_lt_one.trans_le hK
  calc
    _ ≤ 1 / (4 * K) * K := mul_le_mul_of_nonneg_right (min_le_left _ _) h.le
    _ = 1 / 4 := by field_simp
    _ < _ := by norm_num

/-- The first term pays for successes and the second for all trials failing. -/
def bound (C q : ℝ) (j : ℕ) : ℝ := 2 * C + (base q j ^ 16)⁻¹

theorem bound_pos (hC : 0 ≤ C) (hq : 0 < q) (j : ℕ) : 0 < bound C q j :=
  add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr (pow_pos (base_pos hq j) _))

/-- The all-fail probability is paid by the prior alone. -/
theorem absorb_tail (hK : 1 ≤ K) (hq : 0 < q) (hprior : (q ^ (d + 1)) ^ j ≤ x) :
    budget K q j ^ trials d ≤ (base q j ^ 16)⁻¹ * x := by
  have hb := base_pos hq j
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hb _)]
  calc
    _ ≤ (base q j ^ 4) ^ trials d * base q j ^ 16 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (budget_pos hK hq j).le (min_le_right _ _) _) (pow_nonneg hb.le _)
    _ = base q j ^ (4 * trials d + 16) := by rw [pow_add, pow_mul]
    _ ≤ base q j ^ (d + 1) := pow_le_pow_of_le_one hb.le (min_le_left _ _) (span_le d)
    _ ≤ (q ^ j) ^ (d + 1) := pow_le_pow_left₀ hb.le (min_le_right _ _) _
    _ = (q ^ (d + 1)) ^ j := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ x := hprior

/-- Numerical part of the comparison. A zero prefactor allows empty covers. -/
theorem sum_and_absorb {f : ℕ → ℝ} (hK : 1 ≤ K) (hq : 0 < q) (hC : 0 ≤ C)
    (hprior : (q ^ (d + 1)) ^ j ≤ x)
    (hrebox : ∀ i < trials d, f i ≤ C * K ^ i * x) :
    (∑ i ∈ Finset.range (trials d), budget K q j ^ i * f i) + budget K q j ^ trials d ≤
      bound C q j * x := by
  have hδ := (budget_pos hK hq j).le
  have hx := (pow_nonneg (pow_nonneg hq.le (d + 1)) j).trans hprior
  unfold bound
  rw [add_mul]
  refine add_le_add ?_ (absorb_tail hK hq hprior)
  calc
    _ ≤ ∑ i ∈ Finset.range (trials d), (budget K q j * K) ^ i * (C * x) := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine (mul_le_mul_of_nonneg_left (hrebox i (Finset.mem_range.mp hi))
        (pow_nonneg hδ i)).trans_eq ?_
      rw [mul_pow]
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (geom_sum_lt_two (mul_nonneg hδ (zero_le_one.trans hK)) (budget_ratio hK q j) _).le
        (mul_nonneg hC hx)

section Events

variable {T : PeriodicTriangulation} (p : unitInterval) {A F : Event T}
  {G B : ℕ → Event T} {S U : ℕ → Finset T.V}

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

/-- Treat the two ends together as one trial `G i`. The target `B i` need
only be independent of earlier trials, and separation is needed only at
the first success. The bound is uniform in the span and all event data. -/
theorem prob_le (hK : 1 ≤ K) (hq : 0 < q) (hC : 0 ≤ C)
    (hprior : (q ^ (d + 1)) ^ j ≤ 𝓟 F)
    (hG : ∀ i < trials d, DependsOnFinset (G i) (S i))
    (hB : ∀ i < trials d, DependsOnFinset (B i) (U i))
    (hd : ∀ i < trials d, ∀ k < i, Disjoint (S k) (S i))
    (hb : ∀ i < trials d, ∀ k < i, Disjoint (S k) (U i))
    (hf : ∀ i < trials d, 𝓟 (G i)ᶜ ≤ budget K q j)
    (hsep : ∀ i < trials d, A ∩ first G i ⊆ B i)
    (hrebox : ∀ i < trials d, 𝓟 (B i) ≤ C * K ^ i * 𝓟 F) :
    𝓟 A ≤ bound C q j * 𝓟 F :=
  (prob_le_first_sum p hG hB hd hb hf hsep).trans (sum_and_absorb hK hq hC hprior hrebox)

variable {ι : Type*} [Fintype ι] {D : ℕ → ι → Event T}

/-- For a supported target with a finite cover, no supports for the
individual grid events are required. This supplies `prob_le`'s last input. -/
theorem rebox_of_cover (hcover : ∀ i < trials d, B i ⊆ ⋃ t, D i t)
    (hrebox : ∀ i < trials d, ∀ t, 𝓟 (D i t) ≤ C * K ^ i * 𝓟 F) :
    ∀ i < trials d, 𝓟 (B i) ≤ ((Fintype.card ι : ℝ) * C) * K ^ i * 𝓟 F := by
  intro i hi
  rw [mul_assoc (Fintype.card ι : ℝ) C, mul_assoc (Fintype.card ι : ℝ)]
  exact prob_le_card_mul p (D i) (hcover i hi) (hrebox i hi)

/-- The grid index may depend on the configuration at first success.
Pair the two endpoint grids using a product index type. Even the supports
can vary with the index, provided each misses all earlier trials. -/
theorem prob_le_grid {V : ℕ → ι → Finset T.V}
    (hK : 1 ≤ K) (hq : 0 < q) (hC : 0 ≤ C)
    (hprior : (q ^ (d + 1)) ^ j ≤ 𝓟 F)
    (hG : ∀ i < trials d, DependsOnFinset (G i) (S i))
    (hD : ∀ i < trials d, ∀ t, DependsOnFinset (D i t) (V i t))
    (hd : ∀ i < trials d, ∀ k < i, Disjoint (S k) (S i))
    (hb : ∀ i < trials d, ∀ k < i, ∀ t, Disjoint (S k) (V i t))
    (hf : ∀ i < trials d, 𝓟 (G i)ᶜ ≤ budget K q j)
    (hsep : ∀ i < trials d, A ∩ first G i ⊆ ⋃ t, D i t)
    (hrebox : ∀ i < trials d, ∀ t, 𝓟 (D i t) ≤ C * K ^ i * 𝓟 F) :
    𝓟 A ≤ bound ((Fintype.card ι : ℝ) * C) q j * 𝓟 F := by
  refine prob_le p (B := fun i => ⋃ t, D i t) (U := fun i => Finset.univ.biUnion (V i))
    hK hq (mul_nonneg (Nat.cast_nonneg _) hC) hprior hG ?_ hd ?_ hf hsep
    (rebox_of_cover p (fun _ _ => Set.Subset.rfl) hrebox)
  · intro i hi ω ω' heq
    simp only [Set.mem_iUnion]
    exact exists_congr fun t => hD i hi t ω ω' fun v hv =>
      heq v (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hv⟩)
  · intro i hi k hk
    rw [Finset.disjoint_biUnion_right]
    exact fun t _ => hb i hi k hk t

end Events

end

end PercolationRSW.ArmSeparation.PairSum
