-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.MainResult

@[expose] public section

/-!
# Landing corridors for long annuli

The guarded construction confines every site near either circle to
the assigned sector. A positive fraction of each radius suffices.
-/

namespace PercolationRSW

open MeasureTheory Annular PeriodicTriangulation

variable {T : PeriodicTriangulation} {j : ℕ} {word : Fin j → Bool} {I J : Fin j → AngleArc}
  {x : ℂ} {δ ε c d r R η η' : ℝ} {angle : ℂ → ℝ} {H : Set ℂ}

private theorem guarded_buffered {U W : Ends j} (hi : U.inArcs angle I)
    (ho : W.inArcs angle J) (hr : 0 < r) (hR : r ≤ R) :
    guarded T H x word U W δ r R ⊆ bufferedEvent T H angle word I J x (1/4) r R := by
  rintro ω ⟨L,h⟩
  choose l hl hm hf ht using fun i => (h.cross i).path hR
  refine ⟨l,hl,fun i k hik v hv hw => Set.disjoint_left.mp (h.disjoint hik)
    (hm i v hv) (hm k v hw),hf,ht,?_⟩
  intro i v hv
  exact ⟨fun h₁ => hi i _ (h.first i _ (hm i v hv) (by linarith)),
    fun h₂ => ho i _ (h.last i _ (hm i v hv) (by linarith))⟩

theorem buffered_many (br : BollobasRiordanLR T) (re : ReimerInequality T halfParam)
    (hj : 2 ≤ j) (w : Fin j → Bool) (hp : 0 < η) (hη : η < 1/(4*(j : ℝ)))
    (hp' : 0 < η') (hη' : η' < 1/(4*(j : ℝ))) :
    ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧
      ∀ r R : ℝ, s ≤ r → 256*r ≤ R → BufferedAt T w η η' δ c r R := by
  have route : ArmSweep.Flat.PermRouting T :=
    ArmSweep.Flat.JoinedPermRouting.paired (ArmSweep.Flat.joined_routes T) br
  have g : GuardedData T :=
    Turn.PricedData.guarded (ArmSweep.Flat.PermRouting.priced route br re) br
  obtain ⟨s,δ,θ,hs,_,_,_,hb,hh⟩ := g hj w η η' hp hη hp' hη'
  have hs' := (max_le_iff.mp hs).1
  refine ⟨1/4,θ.rate,s,by norm_num,θ.rate_pos,hs',?_⟩
  intro r R hr hR
  have hr' := zero_lt_one.trans_le (hs'.trans hr)
  have hrR : r ≤ R := by linarith
  constructor
  · intro x I J hi ho
    exact ((hb x r R I J hr hR hi ho).map (subset_block le_rfl le_rfl)
      (guarded_buffered (bulk_angular x I) (bulk_angular x J) hr' hrR)).lower (hs'.trans hr) hR
  · intro φ t I J hi ho
    exact ((hh φ t r R I J hr hR hi ho).map (subset_block le_rfl le_rfl)
      (guarded_buffered (half_angular φ _ I) (half_angular φ _ J) hr' hrR)).lower (hs'.trans hr) hR

/-- The same arms witness any smaller nonnegative relative depth. -/
theorem bufferedEvent_mono (h : ε ≤ δ) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    bufferedEvent T H angle word I J x δ r R ⊆ bufferedEvent T H angle word I J x ε r R := by
  rintro ω ⟨l,hl,hd,hf,ht,ha⟩
  refine ⟨l,hl,hd,hf,ht,?_⟩
  intro i v hv
  exact ⟨fun hi => (ha i v hv).1 (hi.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl h) hr)), fun ho => (ha i v hv).2
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) hR).trans ho)⟩

theorem BufferedAt.mono (ha : BufferedAt T word η η' δ c r R) (h : ε ≤ δ) (hd : d ≤ c)
    (hr : 0 ≤ r) (hR : 0 ≤ R) : BufferedAt T word η η' ε d r R := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure
    infer_instance
  constructor
  · intro x I J hi ho
    exact (mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans
      ((ha.1 x I J hi ho).trans (measureReal_mono (bufferedEvent_mono h hr hR)))
  · intro φ t I J hi ho
    exact (mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans
      ((ha.2 φ t I J hi ho).trans (measureReal_mono (bufferedEvent_mono h hr hR)))

/-- Uniformity over the finitely many words of a fixed length. -/
theorem buffered_uniform
    (h : ∀ w : Fin j → Bool, ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧
      ∀ r R : ℝ, s ≤ r → 2*r ≤ R → BufferedAt T w η η' δ c r R) :
    ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧
      ∀ (word : Fin j → Bool) (r R : ℝ), s ≤ r → 2*r ≤ R →
        BufferedAt T word η η' δ c r R := by
  classical
  choose e q s he hq hs hab using h
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  refine ⟨e i,q k,s m,he i,hq k,hs m,?_⟩
  intro w r R hr hR
  have hr' : 0 ≤ r := by linarith [hs m]
  exact (hab w r R ((hm w (Finset.mem_univ _)).trans hr) hR).mono
    (hi w (Finset.mem_univ _)) (hk w (Finset.mem_univ _)) hr' (by linarith)

end PercolationRSW
