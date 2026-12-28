-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepTrace

@[expose] public section

/-!
# A guarded greedy sweep in a buffered half-square

Uniform over finite candidate families satisfying the stated deterministic
geometry. There is no assumption on how many crossings occur, how many
different prefixes are possible, or on the success probabilities of the
conditional circuit tests. The failure bound is for one localized trial.
-/

namespace PercolationRSW.ArmSweep

open MeasureTheory PeriodicTriangulation GuardAnnuli ReimerArms

noncomputable section
open scoped Classical

variable {T : PeriodicTriangulation} {p : unitInterval} {ω : T.V → Bool}
  {n k m l : ℕ} {F : Family T.V n} {f : History n k}
  {N ε s L η : ℝ} {profile : ℝ → ℝ}

/-- Concrete scale requirements on a list of candidate crossings. -/
structure Fits (T : PeriodicTriangulation) (N ε : ℝ) (F : Family T.V n) : Prop where
  location : ∀ i z, z ∈ F.seen i → inside T (2*N) z ∧ box (T.pos z) ≤ 2*N
  near : ∀ i, nearOuter T ε (2*N) (T.pos (F.tip i))
  base : ∀ i, ∃ u ∈ F.path i, innerSite T ε (2*N) u
  crossing : ∀ (i : Fin n) (ω : T.V → Bool), F.Monochrome ω i →
    bufferedCrossing T N ε (ω (F.tip i)) ω (F.path i)

theorem Fits.overflow_subset (g : Fits T N ε F) :
    F.overflow m ⊆ manyBuffered T N ε m := by
  rintro σ ⟨h, hh⟩
  exact ⟨fun i => σ (F.tip (h i).1), fun i => F.path (h i).1,
    fun i => g.crossing _ _ (hh i).1.1, hh.disjoint⟩

theorem Fits.overflow_local (g : Fits T N ε F) (m : ℕ) :
    Local (2*N) (F.overflow m) := by
  let S := Finset.univ.biUnion F.seen
  have imp (ω σ : T.V → Bool) (he : ∀ v ∈ S, ω v = σ v)
      (h : ω ∈ F.overflow m) : σ ∈ F.overflow m := by
    obtain ⟨f, hf⟩ := h
    refine ⟨f, hf.stable ?_⟩
    intro v hv
    obtain ⟨i, hi⟩ := Family.sites_mem.mp hv
    exact he _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hi⟩)
  refine ⟨S, fun ω σ he => ⟨imp ω σ he, imp σ ω fun v hv => (he v hv).symm⟩, ?_⟩
  intro v hv
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  exact (g.location i v hi).1

def trial (T : PeriodicTriangulation) (F : Family T.V n) (m : ℕ) (N ε η : ℝ) :=
  good (F.overflow m) (logAt T F) ε η (2*N) (m := m)

theorem Fits.trial_local (g : Fits T N ε F) (sc : Scales s L η (2*N) l)
    (hR : HasUniformEuclideanRSW T p s L profile) (he : ε ∈ Set.Icc 0 T.dMax) (m : ℕ) :
    Local (2*N) (trial T F m N ε η) := by
  refine good_local sc hR he (g.overflow_local m) ?_ ?_
  · intro j a v hv
    obtain ⟨i, hi⟩ := Family.sites_mem.mp hv
    exact (g.location _ v hi).1
  · exact fun _ _ => g.near _

theorem finish (h : ω ∈ trial T F m N ε η) :
    ∃ k < m, ∃ f : History n k, F.Run ω f ∧
      ∀ i, F.Monochrome ω i → ∃ v ∈ F.path i, v ∈ F.total f :=
  Family.finish h.1.1

/-- The actual record of the ith selected path, with no later information. -/
def record (T : PeriodicTriangulation) (F : Family T.V n) (f : History n k) (i : Fin k) :
    Trace T :=
  logAt T F i ⟨i, fun b => f (Fin.castLE (show i.val + 1 ≤ k from i.isLt) b)⟩

theorem record_site (F : Family T.V n) (f : History n k) (i : Fin k) :
    (record T F f i).site = F.tip (f i).1 := rfl

theorem record_color (F : Family T.V n) (f : History n k) (i : Fin k) :
    (record T F f i).color = (f i).2 := rfl

theorem mem_seen {i : Fin k} {z : T.V} :
    z ∈ (record T F f i).seen ↔ ∃ j ≤ i, z ∈ F.seen (f j).1 := by
  rw [record, logAt, Family.sites_mem]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨Fin.castLE i.isLt j, Nat.le_of_lt_succ j.isLt, hj⟩
  · rintro ⟨j, hji, hj⟩
    exact ⟨⟨j, Nat.lt_succ_of_le hji⟩, hj⟩

theorem guarded (h : ω ∈ trial T F m N ε η) (hf : F.Run ω f) (hk : k ≤ m) (i : Fin k) :
    ω ∈ (record T F f i).guarded η (2*N) := by
  let j := Fin.castLE hk i
  let a : Index n m := ⟨j, fun b => f (Fin.castLE i.isLt b)⟩
  have he : ω ∈ (logAt T F j a).event := mem_logAt.mpr ⟨rfl, hf.prefix i.isLt⟩
  have aux := guarded_of_good (t := logAt T F (m := m)) (j := j) (i := a) h he
  have same (t u : Trace T) (hs : t.seen = u.seen) (ht : t.site = u.site)
      (hc : t.color = u.color) : t.guarded η (2*N) = u.guarded η (2*N) := by
    unfold Trace.guarded
    rw [hs, ht, hc]
  rw [same (record T F f i) (logAt T F j a) rfl rfl rfl]
  exact aux

theorem unseen (hf : F.Run ω f) {i j : Fin k} (hij : i < j) :
    ∀ z ∈ F.path (f j).1, z ∉ (record T F f i).seen := by
  intro z hz hs
  obtain ⟨b, hb, hseen⟩ := mem_seen.mp hs
  exact hf.unseen (hb.trans_lt hij) _ hz hseen

/-- The cleared neighborhood is free of every later chosen path, not
only its tip. -/
theorem clearance (g : Fits T N ε F) (sc : Scales s L η (2*N) l)
    (hR : HasUniformEuclideanRSW T p s L profile) (he : ε ≤ T.dMax)
    (h : ω ∈ trial T F m N ε η) (hf : F.Run ω f) (hk : k ≤ m)
    {i j : Fin k} (hij : i < j) :
    ∀ z ∈ F.path (f j).1, 1.1 * rad η (2*N) (1/2) ≤ ‖T.pos z - T.pos (F.tip (f i).1)‖ := by
  obtain ⟨u, hu, hi⟩ := g.base (f j).1
  obtain ⟨_, hw, _⟩ := g.crossing _ _ (hf j).1.1
  exact (record T F f i).clearance sc hR he (g.near _) (guarded h hf hk i)
    hw (hf j).1.1 (unseen hf hij) hu hi

theorem tip_clearance (g : Fits T N ε F) (sc : Scales s L η (2*N) l)
    (hR : HasUniformEuclideanRSW T p s L profile) (he : ε ≤ T.dMax)
    (h : ω ∈ trial T F m N ε η) (hf : F.Run ω f) (hk : k ≤ m)
    {i j : Fin k} (hij : i ≠ j) :
    1.1 * rad η (2*N) (1/2) ≤ ‖T.pos (F.tip (f j).1) - T.pos (F.tip (f i).1)‖ := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact clearance g sc hR he h hf hk hlt _ (F.onPath _)
  · rw [norm_sub_rev]
    exact clearance g sc hR he h hf hk hlt _ (F.onPath _)

/-- The two budgets for a single trial. First bound the number of
crossings using Reimer, then choose the same annular scales for every
candidate family, color, and possible record. -/
theorem uniform_trial (T : PeriodicTriangulation) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < profile a ∧ profile a ≤ 1/2) :
    ∃ (m l : ℕ) (η : ℝ), 0 < m ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      ∀ {p : unitInterval} {s L N ε : ℝ}, HasUniformEuclideanRSW T p s L profile →
        ReimerInequality T p → max 1 (20*s) ≤ η*(2*N) → 2*N ≤ L →
        ε ∈ Set.Icc 0 T.dMax → Scales s L η (2*N) l ∧
        ∀ {n} {F : Family T.V n}, Fits T N ε F →
          Local (2*N) (trial T F m N ε η) ∧
          (T.percMeasure p).real (trial T F m N ε η)ᶜ ≤ δ := by
  obtain ⟨hq, hqu⟩ := hf 4 (by norm_num)
  obtain ⟨hb, hbu⟩ := hf 1 (by norm_num)
  have hle : profile 4 ^ 4 * profile 1 ≤ 1 :=
    (mul_le_mul (pow_le_pow_left₀ hq.le hqu 4) hbu hb.le (by positivity)).trans (by norm_num)
  obtain ⟨m, hm, htail⟩ := exists_cutoff (mul_pos (pow_pos hq 4) hb) hle hδ
  obtain ⟨η, l, hη, hu, hs, hbudget⟩ := choose_scales m hδ (hf 54 (by norm_num))
  refine ⟨m, l, η, hm, hη, hu, ?_⟩
  intro p s L N ε hR hReimer hn hN he
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have sc := hs hn hN
  refine ⟨sc, ?_⟩
  intro n F g
  have hbase : 3 * s ≤ N := by
    have hpos := sc.M_pos
    have hh := (max_le_iff.mp hn).2
    nlinarith [sc.lt_one]
  have ht := (measureReal_mono (μ := T.percMeasure p) g.overflow_subset).trans
    (manyBuffered_of_rsw hReimer hR hbase (by linarith) he.2 m)
  refine ⟨g.trial_local sc hR he m, ?_⟩
  refine (prob_good_compl sc hR (F.overflow m) (logAt T F) ε (exclusive F)).trans ?_
  exact (add_le_add_left (ht.trans (htail m le_rfl)) _).trans hbudget

end
end PercolationRSW.ArmSweep
