-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmFaults

@[expose] public section

/-!
# Buffered restrictions of ordered arms

Restrict an event by retaining all the colors in an annulus with a one-edge
collar. Outside that collar any continuation is allowed. For an ordered arm
event this avoids asserting that angular order is unchanged at a cut.
When the ratio is below two we discard the block altogether.

A defect in the first occupied dyadic shell leaves a clean inner block and
a disjoint outer block with one fewer defect. The constants below are uniform
in the radii, the center, the geometry and the Bernoulli parameter.
-/

namespace PercolationRSW.Annular

open MeasureTheory

noncomputable section

variable {T : PeriodicTriangulation}

abbrev Event (T : PeriodicTriangulation) := Set (T.V → Bool)
abbrev Family (T : PeriodicTriangulation) := ℝ → ℝ → Event T

def collar (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) : Finset T.V :=
  T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)

def block (x : ℂ) (A : Family T) (r R : ℝ) : Event T :=
  {ω | 2 * r ≤ R → ∃ a b, a ≤ r ∧ R ≤ b ∧ ∃ σ ∈ A a b,
    ∀ v ∈ collar T x r R, ω v = σ v}

variable {x : ℂ} {A : Family T} {r R a b m : ℝ} {ω : T.V → Bool}

theorem mem_collar {v : T.V} (hv : v ∈ collar T x r R) :
    r - T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R + T.dMax :=
  (Finset.mem_filter.mp hv).2

theorem collar_subset (ha : a ≤ r) (hb : R ≤ b) : collar T x r R ⊆ collar T x a b := by
  intro v hv
  have ⟨hl, hu⟩ := mem_collar hv
  obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hv
  -- The finite ball used here is a union over translated faces.
  unfold PeriodicTriangulation.ballVertsFinset at hmem
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hmem
  refine Finset.mem_filter.mpr ⟨?_, by linarith, by linarith⟩
  obtain ⟨⟨a', _, t, _, k, _, he⟩, _⟩ := hmem
  exact T.mem_ballVertsFinset_of_triVert x _ ((T.shiftF_verts a' t k).trans he) (by linarith)

theorem subset_block (ha : a ≤ r) (hb : R ≤ b) : A a b ⊆ block x A r R :=
  fun ω h _ => ⟨a, b, ha, hb, ω, h, fun _ _ => rfl⟩

theorem block_mono (ha : a ≤ r) (hb : R ≤ b) : block x A a b ⊆ block x A r R := by
  intro ω h hwide
  obtain ⟨u, v, hu, hv, σ, hσ, he⟩ := h (by linarith)
  exact ⟨u, v, hu.trans ha, hb.trans hv, σ, hσ,
    fun w hw => he w (collar_subset ha hb hw)⟩

theorem dep_block : DependsOnFinset (block x A r R) (collar T x r R) := by
  have imp : ∀ σ τ : T.V → Bool, (∀ v ∈ collar T x r R, σ v = τ v) →
      σ ∈ block x A r R → τ ∈ block x A r R := by
    intro σ τ he h hwide
    obtain ⟨a, b, ha, hb, z, hz, he'⟩ := h hwide
    exact ⟨a, b, ha, hb, z, hz, fun v hv => (he v hv).symm.trans (he' v hv)⟩
  exact fun σ τ he => ⟨imp σ τ he, imp τ σ fun v hv => (he v hv).symm⟩

theorem block_short (h : R < 2 * r) : block x A r R = Set.univ :=
  Set.eq_univ_of_forall fun _ hw => (h.not_ge hw).elim

theorem block_split (hm : 0 ≤ m) (hr : r / 2 ≤ m) (hR : m ≤ 2 * R) :
    block x A r R ⊆ block x A r (m / 2) ∩ block x A (4 * m) R :=
  Set.subset_inter (block_mono le_rfl (by linarith))
    (block_mono (by linarith) le_rfl)

/-- Uniform gluing across a gap of bounded ratio. The empty end blocks
encode extension at the inner and outer boundary. This is a geometric
hypothesis, not a consequence of independence. -/
def Join (p : unitInterval) (x : ℂ) (A : Family T) (s K : ℝ) : Prop :=
  ∀ r R m : ℝ, s ≤ r → 2 * r ≤ R → r / 2 ≤ m → m ≤ 2 * R →
    (T.percMeasure p).real (block x A r (m / 2)) *
      (T.percMeasure p).real (block x A (4 * m) R) ≤ K * (T.percMeasure p).real (A r R)

theorem collar_disjoint (hm : 2 * T.dMax ≤ m) :
    Disjoint (collar T x r (m / 2)) (collar T x (4 * m) R) := by
  apply Finset.disjoint_left.mpr
  intro v h₁ h₂
  linarith [(mem_collar h₁).2, (mem_collar h₂).1, T.dMax_nonneg]

theorem prob_split (p : unitInterval) (hm : 2 * T.dMax ≤ m) (hr : r / 2 ≤ m)
    (hR : m ≤ 2 * R) :
    (T.percMeasure p).real (block x A r R) ≤
      (T.percMeasure p).real (block x A r (m / 2)) *
      (T.percMeasure p).real (block x A (4 * m) R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold PeriodicTriangulation.percMeasure; infer_instance
  rw [← percMeasure_inter_eq_mul_of_disjoint T p (collar_disjoint hm) dep_block dep_block]
  exact measureReal_mono (block_split (by linarith [T.dMax_nonneg]) hr hR)

def scale (r : ℝ) (i : ℕ) : ℝ := (2 : ℝ) ^ i * (r / 2)

/-- The dyadic shells meeting [r/2,2R) form a consecutive list of length
at most three times one plus the logarithm of the radius ratio. -/
theorem scales (hr : 0 < r) (hR : 2 * r ≤ R) :
    ∃ n : ℕ, (n : ℝ) ≤ 3 * (1 + Real.log (R / r)) ∧
      (∀ i < n, r / 2 ≤ scale r i ∧ scale r i ≤ 2 * R) ∧
      ∀ y : ℝ, r / 2 ≤ y → y < 2 * R →
        ∃ i < n, scale r i ≤ y ∧ y < 2 * scale r i := by
  have hr' : 0 < r / 2 := by linarith
  have hpos : 0 < R := by linarith
  have hone : 1 ≤ R / r := (one_le_div hr).mpr (by linarith)
  have htwo : 1 < (2 : ℝ) := by norm_num
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near
    ((one_le_div hr').mpr (by linarith) : 1 ≤ (2 * R) / (r / 2)) htwo
  have hscale := (le_div_iff₀ hr').mp hN
  refine ⟨N + 1, ?_, ?_, ?_⟩
  · have hl := Real.log_le_log (by positivity) hN
    rw [Real.log_pow, show 2 * R / (r / 2) = 2 ^ 2 * (R / r) by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    push_cast at hl ⊢
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h
      linarith
    have hlog := Real.log_nonneg hone
    by_cases h : (N : ℝ) ≤ 2
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (N : ℝ) - 2 by linarith)]
  · intro i hi
    have hi' : i ≤ N := by omega
    unfold scale
    exact ⟨le_mul_of_one_le_left hr'.le (one_le_pow₀ htwo.le),
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ htwo.le hi') hr'.le).trans hscale⟩
  · intro y hy hy'
    obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((one_le_div hr').mpr hy) htwo
    have hin : i < N + 1 := by
      by_contra! h
      have ha := pow_le_pow_right₀ htwo.le h
      exact (not_lt_of_ge (ha.trans hi)) ((div_lt_div_of_pos_right hy' hr').trans hN')
    refine ⟨i, hin, (le_div_iff₀ hr').mp hi, ?_⟩
    rw [pow_succ] at hi'
    unfold scale
    linarith [(div_lt_iff₀ hr').mp hi']

end

end PercolationRSW.Annular
