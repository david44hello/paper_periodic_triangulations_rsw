-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatChoiceLocal
public import PercolationRSW.FlatRates
public import PercolationRSW.FlatAnchor

@[expose] public section

/-!
# Uniform trials in the original square

The short side of the blocking rectangle is h times the panel scale 8R.
One may take h = t/(8R), or fix a common lower bound for this ratio.
The mesh condition for choosing a panel follows before any panel or
catalogue is supplied.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open MeasureTheory GuardAnnuli PeriodicTriangulation

variable {T : PeriodicTriangulation} {out : Bool} {f : Face} {p : unitInterval}
  {R t s L h η δ : ℝ} {profile : ℝ → ℝ} {l : ℕ}

namespace Panel

variable (P : Panel T out R t f)

/-- The strip estimate transported to the original percolation law. -/
theorem prob_good_compl (K : P.D.Catalogue) (hs : Size T R t)
    (hR : HasUniformEuclideanRSW T p s L profile) (hReimer : ReimerInequality T p)
    (sc : Scales s L η (8*R) l) (hh : 0 < h) (hw : h ≤ t/(8*R))
    (hbase : s ≤ h*(8*R)) (hL : 16*R ≤ L) (m : ℕ) :
    (T.percMeasure p).real (K.good m η)ᶜ ≤
      2 * (1 - profile (2/h)) ^ ((m+1)/2) + (3 * m + 4) * (1 - profile 54 ^ 4)^l := by
  have hwidth := (le_div_iff₀ sc.M_pos).mp hw
  have hsmall : h ≤ 1/100 := by
    apply le_of_mul_le_mul_right _ sc.M_pos
    linarith [hs.small, sc.M_pos]
  have hdeep : 4*h*P.D.M ≤ P.D.b - P.D.a := by
    rw [P.scale]
    linarith [P.trial_depth hs]
  have hU : HasUniformEuclideanRSW (f.moved out R T) p s L profile :=
    hR.reframe (f.direction out).angle (f.origin out R)
  rw [← P.scale] at sc hbase
  have htail := K.overflow_le hReimer hU hh hsmall hdeep hbase (by rw [P.scale]; linarith) m
  exact (K.prob_good_compl sc hU m).trans (add_le_add htail le_rfl)

/-- All inputs to one panel trial, independent of how its catalogue is chosen. -/
structure Trial (p : unitInterval) (s L η δ : ℝ) (m l : ℕ) : Prop where
  sc : Scales s L η P.D.M l
  gap : 20 * rad η P.D.M (1/16) ≤ P.D.b - P.D.a
  room : P.D.M + η*P.D.M + (f.moved out R T).dMax ≤ collar R t
  prob : ∀ K : P.D.Catalogue, (T.percMeasure p).real (K.good m η)ᶜ ≤ δ
  support : ∀ K : P.D.Catalogue, ∃ S : Finset T.V, DependsOnFinset (K.good m η) S ∧
    ∀ v ∈ S, R - 9*t ≤ box (T.pos v) ∧ box (T.pos v) ≤ R + 9*t

variable {P} {m : ℕ} {ω : T.V → Bool}

/-- A successful trial produces fewer than m targets, already ordered
along the exit in the coordinates of the panel. -/
theorem Trial.launch_ordered (A : P.Trial p s L η δ m l) (K : P.D.Catalogue)
    (hR : HasUniformEuclideanRSW T p s L profile) (hg : ω ∈ K.good m η) :
    ∃ B : P.D.Launch η (collar R t) ω, B.front.k < m ∧
      ∀ i j, i < j → (B.endpoint i).im + rad η (8*R) (1/2) < (B.endpoint j).im := by
  have hU : HasUniformEuclideanRSW (f.moved out R T) p s L profile :=
    hR.reframe (f.direction out).angle (f.origin out R)
  obtain ⟨k, hk, run, hr, stop, guards, heights⟩ :=
    Strip.Catalogue.good_finish A.sc hU A.gap hg
  obtain ⟨E⟩ := K.guarded_trees A.sc hU A.gap hr heights guards
  obtain ⟨B, he, ho⟩ := E.launch_ordered A.sc hU A.room hr stop
  rw [P.scale] at ho
  exact ⟨B, he.trans_lt hk, ho⟩

theorem Trial.launch (A : P.Trial p s L η δ m l) (K : P.D.Catalogue)
    (hR : HasUniformEuclideanRSW T p s L profile) (hg : ω ∈ K.good m η) :
    Nonempty (P.D.Launch η (collar R t) ω) := by
  obtain ⟨B, _⟩ := A.launch_ordered K hR hg
  exact ⟨B⟩

end Panel

/-- The cutoffs precede the base scale and work for either direction,
every face and every panel. The upper scale pays for a rectangle of
length twice the panel scale. -/
theorem uniform_panel_trial (hh : 0 < h) (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < profile a ∧ profile a ≤ 1/2) :
    ∃ (m l : ℕ) (η : ℝ), 0 < m ∧ 0 < l ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      η^(1/16 : ℝ) ≤ h/100 ∧
      ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
        ∀ {T : PeriodicTriangulation} {p : unitInterval} {R t L : ℝ},
          HasUniformEuclideanRSW T p s L profile → ReimerInequality T p →
          h ≤ t/(8*R) → 1000*t ≤ R → r₀ ≤ 8*R → 16*R ≤ L →
          Size T R t ∧ Scales s L η (8*R) l ∧ rad η (8*R) (1/16) ≤ t/10 ∧
          ∀ {out : Bool} {f : Face} (P : Panel T out R t f), P.Trial p s L η δ m l := by
  obtain ⟨m, l, η, hm, hl, hη, hu, hfit, hcost, base⟩ := choose_trial_scales hh hδ hf
  refine ⟨m, l, η, hm, hl, hη, hu, hfit, fun s => ?_⟩
  obtain ⟨r₀, hr, hsc⟩ := base s
  refine ⟨r₀, hr, ?_⟩
  intro T p R t L hR hReimer hw ht hM hL
  obtain ⟨sc, _, hbase⟩ := hsc hM (show 8*R ≤ L by linarith)
  have hwidth := (le_div_iff₀ sc.M_pos).mp hw
  have hrad : rad η (8*R) (1/16) ≤ t/10 := by
    unfold rad
    linarith [mul_le_mul_of_nonneg_right hfit sc.M_pos.le, sc.rad_pos (1/16)]
  have hs : Size T R t := by
    have hmono := sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1)
    rw [show rad η (8*R) 1 = η*(8*R) by rw [rad, Real.rpow_one]] at hmono
    exact ⟨by linarith [(sc.mesh hR).1, T.dMax_pos], ht⟩
  refine ⟨hs, sc, hrad, ?_⟩
  intro out f P
  have sc' : Scales s L η P.D.M l := P.scale.symm ▸ sc
  exact ⟨sc', P.guard_gap hs hrad, P.guard_collar hs sc' hrad,
    fun K => (P.prob_good_compl K hs hR hReimer sc hh hw hbase hL m).trans hcost,
    fun K => P.good_local K sc' hrad m⟩

end PercolationRSW.ArmSweep.Flat
