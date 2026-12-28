-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.AnnularBlocks

@[expose] public section

/-!
# Removing defects from a family of annular events

At most d changed sites cost at most a constant times (1 + log(R/r))^d,
provided the two clean blocks can be joined at bounded cost. The subannuli
are restrictions with possible continuations, so there is no assumption
about how the endpoint angles of trimmed paths behave.
-/

namespace PercolationRSW.Annular

open MeasureTheory

noncomputable section

variable {T : PeriodicTriangulation} {x : ℂ} {A : Family T} {r R m s K : ℝ}
  {ω : T.V → Bool} {p : unitInterval}

private theorem restrict_changes {B : Event T} {S D : Finset T.V} {σ : T.V → Bool} {d : ℕ}
    (dep : DependsOnFinset B S) (hσ : σ ∈ B) (hd : D.card ≤ d)
    (he : ∀ v ∈ S, v ∉ D → ω v = σ v) : ω ∈ faults B d := by
  classical
  let τ := fun v => if v ∈ S then σ v else ω v
  refine ⟨D, hd, τ, (dep σ τ fun v hv => by simp [τ, hv]).mp hσ, ?_⟩
  intro v hv
  by_cases hs : v ∈ S
  · simpa [τ, hs] using he v hs hv
  · simp [τ, hs]

def cut (x : ℂ) (A : Family T) (d : ℕ) (r R m : ℝ) : Event T :=
  block x A r (m / 2) ∩ faults (block x A (4 * m) R) d

/-- Locate the innermost change inside the support. A change outside that
support is irrelevant, and an unchanged configuration can use the first cut. -/
theorem first_fault {n d : ℕ} (hr : 4 * T.dMax ≤ r) (hR : 2 * r ≤ R)
    (hsc : ∀ i < n, r / 2 ≤ scale r i ∧ scale r i ≤ 2 * R)
    (hcover : ∀ y : ℝ, r / 2 ≤ y → y < 2 * R →
      ∃ i < n, scale r i ≤ y ∧ y < 2 * scale r i) :
    faults (block x A r R) (d + 1) ⊆
      ⋃ i ∈ Finset.range n, cut x A d r R (scale r i) := by
  classical
  have hd := T.dMax_pos
  rintro ω ⟨D, hD, σ, hσ, he⟩
  let S := D ∩ collar T x r R
  by_cases hex : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := S.exists_min_image (fun v => ‖T.pos v - x‖) hex
    obtain ⟨hwD, hwC⟩ := Finset.mem_inter.mp hw
    obtain ⟨hl, hu⟩ := mem_collar hwC
    obtain ⟨i, hi, hiw, hwi⟩ := hcover ‖T.pos w - x‖ (by linarith) (by linarith)
    obtain ⟨ha, hb⟩ := hsc i hi
    obtain ⟨h₁, h₂⟩ := block_split (by linarith) ha hb hσ
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, ?_, ?_⟩
    · refine (dep_block ω σ ?_).mpr h₁
      intro v hv
      apply he v
      intro hvD
      have hvS : v ∈ S :=
        Finset.mem_inter.mpr ⟨hvD, collar_subset le_rfl (by linarith) hv⟩
      linarith [hmin v hvS, (mem_collar hv).2]
    · have hcard : (D.erase w).card ≤ d := by
        have := Finset.card_erase_lt_of_mem hwD
        omega
      refine restrict_changes dep_block h₂ hcard ?_
      intro v hv hvD
      apply he v
      intro hv'
      apply hvD
      refine Finset.mem_erase.mpr ⟨?_, hv'⟩
      rintro rfl
      linarith [(mem_collar hv).1]
  · have hω : ω ∈ block x A r R := by
      refine (dep_block ω σ ?_).mpr hσ
      exact fun v hv => he v fun h => hex ⟨v, Finset.mem_inter.mpr ⟨h, hv⟩⟩
    obtain ⟨i, hi, _, _⟩ := hcover r (by linarith) (by linarith)
    obtain ⟨ha, hb⟩ := hsc i hi
    obtain ⟨h₁, h₂⟩ := block_split (by linarith) ha hb hω
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, h₁, ∅, by simp, ω, h₂, fun _ _ => rfl⟩

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)

theorem prob_cut {d : ℕ} (hm : 2 * T.dMax ≤ m) :
    P (cut x A d r R m) =
      P (block x A r (m / 2)) * P (faults (block x A (4 * m) R) d) :=
  percMeasure_inter_eq_mul_of_disjoint T p (collar_disjoint hm)
    dep_block (dep_block.faults_dep d)

theorem Join.compare (h : Join p x A s K) (hs : 4 * T.dMax ≤ s)
    (hr : s ≤ r) (hR : 2 * r ≤ R) : P (block x A r R) ≤ K * P (A r R) :=
  (prob_split p (m := r) (by linarith [T.dMax_pos]) (by linarith [T.dMax_pos])
    (by linarith [T.dMax_pos])).trans
      (h r R r hr hR (by linarith [T.dMax_pos]) (by linarith [T.dMax_pos]))

private theorem short_bound {d : ℕ} {a : ℝ} (h : R < 2 * a)
    (hK : 1 ≤ K) (hlog : 0 ≤ Real.log (R / r)) :
    P (faults (block x A a R) d) ≤
      (3 * K * (1 + Real.log (R / r))) ^ d * P (block x A a R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  rw [block_short h, probReal_univ, mul_one]
  exact (measureReal_mono (Set.subset_univ _)).trans
    (probReal_univ.le.trans (one_le_pow₀ (by nlinarith)))

private theorem Join.cut_bound {d : ℕ} (h : Join p x A s K) (hs : 4 * T.dMax ≤ s)
    (hK : 1 ≤ K) (hr : s ≤ r) (hR : 2 * r ≤ R) (ha : r / 2 ≤ m) (hb : m ≤ 2 * R)
    (ih : ∀ a : ℝ, s ≤ a → 2 * a ≤ R → P (faults (block x A a R) d) ≤
      (3 * K * (1 + Real.log (R / a))) ^ d * P (block x A a R)) :
    P (cut x A d r R m) ≤
      (3 * K * (1 + Real.log (R / r))) ^ d * (K * P (A r R)) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hd := T.dMax_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hm0 : 0 < 4 * m := by linarith
  have hlog := Real.log_nonneg ((one_le_div hr0).mpr (show r ≤ R by linarith))
  have hK0 : 0 ≤ K := by linarith
  let B := 3 * K * (1 + Real.log (R / r))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hout : P (faults (block x A (4 * m) R) d) ≤ B ^ d * P (block x A (4 * m) R) := by
    by_cases hw : 2 * (4 * m) ≤ R
    · have hlog' := Real.log_nonneg ((one_le_div hm0).mpr (show 4 * m ≤ R by linarith))
      have hle := Real.log_le_log (div_pos hR0 hm0)
        (div_le_div_of_nonneg_left hR0.le hr0 (show r ≤ 4 * m by linarith))
      refine (ih _ (by linarith) hw).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ 3 * K)) d
    · exact short_bound (lt_of_not_ge hw) hK hlog
  rw [prob_cut (by linarith : 2 * T.dMax ≤ m)]
  refine (mul_le_mul_of_nonneg_left hout measureReal_nonneg).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h r R m hr hR ha hb) (pow_nonneg hB d)

/-- The first-change decomposition and the disjoint product law give a
uniform bound for d changes. This estimate also applies when the full
event has probability zero. -/
theorem Join.faults_bound (h : Join p x A s K) (hs : 4 * T.dMax ≤ s) (hK : 1 ≤ K)
    (d : ℕ) (hr : s ≤ r) (hR : 2 * r ≤ R) :
    P (faults (block x A r R) d) ≤
      (3 * K * (1 + Real.log (R / r))) ^ d * P (block x A r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    have hr0 : 0 < r := by linarith [T.dMax_pos]
    have hlog := Real.log_nonneg ((one_le_div hr0).mpr (show r ≤ R by linarith))
    have hK0 : 0 ≤ K := by linarith
    obtain ⟨n, hn, hsc, hcov⟩ := scales hr0 hR
    let B := 3 * K * (1 + Real.log (R / r))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsum := measureReal_biUnion_finset_le (μ := T.percMeasure p)
      (Finset.range n) (fun i => cut x A d r R (scale r i))
    refine (measureReal_mono (first_fault (hs.trans hr) hR hsc hcov) (measure_ne_top _ _)).trans
      (hsum.trans ?_)
    calc
      _ ≤ ∑ _i ∈ Finset.range n, B ^ d * (K * P (A r R)) :=
          Finset.sum_le_sum fun i hi =>
            h.cut_bound hs hK hr hR (hsc i (Finset.mem_range.mp hi)).1
              (hsc i (Finset.mem_range.mp hi)).2 (fun _ => ih)
      _ = (n : ℝ) * (B ^ d * (K * P (A r R))) := by simp
      _ ≤ 3 * (1 + Real.log (R / r)) * (B ^ d * (K * P (block x A r R))) := by
        refine mul_le_mul hn (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (measureReal_mono (subset_block le_rfl le_rfl) (measure_ne_top _ _)) hK0)
            (pow_nonneg hB d)) (by positivity) (by positivity)
      _ = _ := by dsimp [B]; rw [pow_succ]; ring

theorem Join.defect_bound (h : Join p x A s K) (hs : 4 * T.dMax ≤ s) (hK : 1 ≤ K)
    (d : ℕ) (hr : s ≤ r) (hR : 2 * r ≤ R) :
    P (faults (A r R) d) ≤ ((3 * K) ^ d * K) * (1 + Real.log (R / r)) ^ d * P (A r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hr0 : 0 < r := by linarith [T.dMax_pos]
  have hlog := Real.log_nonneg ((one_le_div hr0).mpr (show r ≤ R by linarith))
  have hK0 : 0 ≤ K := by linarith
  refine (measureReal_mono (faults_mono (subset_block le_rfl le_rfl)) (measure_ne_top _ _)).trans
    ((h.faults_bound hs hK d hr hR).trans ?_)
  refine (mul_le_mul_of_nonneg_left (h.compare hs hr hR) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end

end PercolationRSW.Annular
