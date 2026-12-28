-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatBelt
public import PercolationRSW.GuardAnnuli

@[expose] public section

/-!
# Local guards for a flat strip

The two ends of the exit side carry fixed pairs of circuits. At each
step only the actual prefix of the greedy sweep needs a completion.
The crossing count is kept as a separate term in the failure estimate.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open MeasureTheory PeriodicTriangulation GuardAnnuli ArmSeparation
open scoped Classical

variable {T : PeriodicTriangulation} {D : Strip T}
  {p : unitInterval} {s L η : ℝ} {f : ℝ → ℝ} {l m k : ℕ} {ω : T.V → Bool}

/-- A crossing starts beyond every guard band centered on the exit line. -/
theorem entry_mark_far (hd : 20 * rad η D.M (1/16) ≤ D.b - D.a)
    {u : T.V} (hu : u ∈ D.entry) (y : ℝ) :
    0.9 * rad η D.M (1/16) ≤ ‖T.pos u - (⟨D.b, y⟩ : ℂ)‖ := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (T.pos u - (⟨D.b, y⟩ : ℂ)))).1
  rw [Complex.sub_re] at h
  have hw : D.a + 20*T.dMax ≤ D.b := D.deep
  linarith [D.entry_bound hu, T.dMax_pos]

/-- One marked end excludes the whole monochromatic walk, in either color. -/
theorem corner_clearance (sc : Scales s L η D.M l)
    (hd : 20 * rad η D.M (1/16) ≤ D.b - D.a)
    {y : ℝ} (hc : ω ∈ corners T ⟨D.b, y⟩ η D.M)
    {w : List T.V} {color : Bool} {u : T.V} (hw : IsVertexWalk T.G w)
    (hm : ∀ v ∈ w, ω v = color) (hu : u ∈ w) (he : u ∈ D.entry) :
    ∀ v ∈ w, 1.1 * rad η D.M (1/8) ≤ ‖T.pos v - (⟨D.b, y⟩ : ℂ)‖ :=
  corners_exclude sc hc w color hw hm (by simp) u hu (entry_mark_far hd he y)

/-- An exit site is within one edge of the exit line. The extra tenth
of the inner guard radius absorbs that horizontal displacement. -/
theorem exit_height (sc : Scales s L η D.M l) (hR : HasUniformEuclideanRSW T p s L f)
    {v : T.V} (hv : v ∈ D.exitSites)
    (hc : 1.1 * rad η D.M (1/8) ≤ ‖T.pos v - (⟨D.b, D.c⟩ : ℂ)‖)
    (hd : 1.1 * rad η D.M (1/8) ≤ ‖T.pos v - (⟨D.b, D.d⟩ : ℂ)‖) :
    D.c + rad η D.M (1/8) ≤ (T.pos v).im ∧ (T.pos v).im ≤ D.d - rad η D.M (1/8) := by
  have hr := sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1)
  rw [show rad η D.M 1 = η*D.M by rw [rad, Real.rpow_one]] at hr
  have hm := (sc.mesh hR).1.trans hr
  obtain ⟨_, hx, hy, hz⟩ := hv.1
  have lo := hc.trans (Complex.norm_le_abs_re_add_abs_im _)
  have hi := hd.trans (Complex.norm_le_abs_re_add_abs_im _)
  simp only [Complex.sub_re, Complex.sub_im, abs_of_neg (sub_neg.mpr hx),
    abs_of_pos (sub_pos.mpr hy), abs_of_neg (sub_neg.mpr hz)] at lo hi
  constructor <;> linarith [D.exit_bound hv, T.dMax_pos]

namespace Catalogue

variable {K : D.Catalogue} {run : History K.n k}

/-- The flat sweep tests exactly the two corners on its exit side. -/
def good (K : D.Catalogue) (m : ℕ) (η : ℝ) : Event T :=
  (K.family.overflow m)ᶜ ∩
    (corners T ⟨D.b, D.c⟩ η D.M ∩ corners T ⟨D.b, D.d⟩ η D.M) ∩
    (⋃ j : Fin m, missed (logAt T K.family j) η D.M)ᶜ

theorem prob_good_compl (K : D.Catalogue) (sc : Scales s L η D.M l)
    (hR : HasUniformEuclideanRSW T p s L f) (m : ℕ) :
    (T.percMeasure p).real (K.good m η)ᶜ ≤
      (T.percMeasure p).real (K.family.overflow m) + (3 * m + 4) * (1 - f 54 ^ 4)^l := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have hm := prob_le_card_mul p (fun j : Fin m => missed (logAt T K.family j) η D.M)
    (Set.Subset.refl _) (fun j => prob_missed sc hR _ (exclusive K.family j))
  rw [Fintype.card_fin] at hm
  have fail (A B : Event T) : (T.percMeasure p).real (A ∩ B)ᶜ ≤
      (T.percMeasure p).real Aᶜ + (T.percMeasure p).real Bᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  have hc := (fail (corners T ⟨D.b, D.c⟩ η D.M) (corners T ⟨D.b, D.d⟩ η D.M)).trans
    (add_le_add (prob_corners_compl sc hR _) (prob_corners_compl sc hR _))
  have ht := (fail (K.family.overflow m)ᶜ _).trans (add_le_add le_rfl hc)
  unfold good
  refine (fail _ _).trans ((add_le_add ht le_rfl).trans ?_)
  rw [compl_compl, compl_compl]
  linarith

theorem run_lt (hg : ω ∈ K.good m η) (hr : K.family.Run ω run) : k < m :=
  lt_of_not_ge fun h => hg.1.1 ⟨_, hr.prefix h⟩

/-- Each recorded prefix has its own completion on its revealed sites. -/
theorem guarded (hg : ω ∈ K.good m η) (hr : K.family.Run ω run) (i : Fin k) :
    ω ∈ (record T K.family run i).guarded η D.M := by
  let j := Fin.castLE (run_lt hg hr).le i
  let a : Index K.n m := ⟨j, fun b => run (Fin.castLE i.isLt b)⟩
  have he : ω ∈ (logAt T K.family j a).event := mem_logAt.mpr ⟨rfl, hr.prefix i.isLt⟩
  by_contra h
  exact hg.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨a, he, h⟩⟩)

/-- Corner exclusion applies even to candidates that the sweep skips. -/
theorem path_clearance (sc : Scales s L η D.M l)
    (hd : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hg : ω ∈ K.good m η)
    {i : Fin K.n} (hm : K.family.Monochrome ω i) (v : T.V) (hv : v ∈ K.family.path i) :
    1.1 * rad η D.M (1/8) ≤ ‖T.pos v - (⟨D.b, D.c⟩ : ℂ)‖ ∧
    1.1 * rad η D.M (1/8) ≤ ‖T.pos v - (⟨D.b, D.d⟩ : ℂ)‖ := by
  have h := K.drawing.proper i
  obtain ⟨u, he, hu⟩ := h.start
  have hw : IsVertexWalk T.G (K.family.path i) := fun j hj => (h.walk j hj).1
  have hu' := List.mem_of_mem_head? hu
  exact ⟨corner_clearance sc hd hg.1.2.1 hw hm hu' he v hv,
    corner_clearance sc hd hg.1.2.2 hw hm hu' he v hv⟩

theorem tip_height (sc : Scales s L η D.M l) (hR : HasUniformEuclideanRSW T p s L f)
    (hd : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hg : ω ∈ K.good m η)
    (hr : K.family.Run ω run) (i : Fin k) :
    D.c + rad η D.M (1/8) ≤ (T.pos (K.family.tip (run i).1)).im ∧
    (T.pos (K.family.tip (run i).1)).im ≤ D.d - rad η D.M (1/8) := by
  obtain ⟨v, hv, he⟩ := (K.drawing.proper (run i).1).finish
  have eq := Option.some.inj (he.symm.trans (K.drawing.tip _))
  subst v
  have h := path_clearance sc hd hg (hr i).1.1 _ (K.family.onPath _)
  exact exit_height sc hR hv h.1 h.2

theorem record_bounds (sc : Scales s L η D.M l) (hR : HasUniformEuclideanRSW T p s L f)
    (hd : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hg : ω ∈ K.good m η)
    (hr : K.family.Run ω run) (i : Fin k) :
    ω ∈ (record T K.family run i).guarded η D.M ∧
    D.c + rad η D.M (1/8) ≤ (T.pos (record T K.family run i).site).im ∧
    (T.pos (record T K.family run i).site).im ≤ D.d - rad η D.M (1/8) :=
  ⟨guarded hg hr i, tip_height sc hR hd hg hr i⟩

/-- Stop the sweep and supply both families of inputs for the flat gates. -/
theorem good_finish (sc : Scales s L η D.M l) (hR : HasUniformEuclideanRSW T p s L f)
    (hd : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hg : ω ∈ K.good m η) :
    ∃ k < m, ∃ r : History K.n k, K.family.Run ω r ∧
      (∀ j, K.family.Monochrome ω j → ∃ v ∈ K.family.path j, v ∈ K.family.total r) ∧
      (∀ i, ω ∈ (record T K.family r i).guarded η D.M) ∧
      ∀ i, (T.pos (K.family.tip (r i).1)).im ∈
        Set.Icc (D.c + rad η D.M (1/8)) (D.d - rad η D.M (1/8)) := by
  obtain ⟨k, hk, r, hr, stop⟩ := Family.finish hg.1.1
  exact ⟨k, hk, r, hr, stop, guarded hg hr, tip_height sc hR hd hg hr⟩

/-! ## A common finite support for all cutoffs -/

def guardCenters (K : D.Catalogue) : Finset ℂ :=
  insert ⟨D.b, D.c⟩ (insert ⟨D.b, D.d⟩ (Finset.univ.image (T.pos ∘ K.family.tip)))

/-- Retain the actual visibility sets, even if they contain isolated
vertices. The circuits themselves use only incident vertices. -/
def guardSites (K : D.Catalogue) (η : ℝ) : Finset T.V :=
  (Finset.univ.biUnion K.family.seen) ∪
    K.guardCenters.biUnion (fun z => T.ballVertsFinset z (rad η D.M (1/16)))

private theorem tip_center (K : D.Catalogue) (i : Fin K.n) :
    T.pos (K.family.tip i) ∈ K.guardCenters :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

theorem guardSites_near (sc : Scales s L η D.M l) {v : T.V} (hv : v ∈ K.guardSites η) :
    ∃ z : ℂ, (D.a ≤ z.re ∧ z.re ≤ D.b ∧ D.c ≤ z.im ∧ z.im ≤ D.d) ∧
      box (T.pos v - z) ≤ rad η D.M (1/16) := by
  have belt {u : T.V} (hu : u ∈ D.belt) :
      D.a ≤ (T.pos u).re ∧ (T.pos u).re ≤ D.b ∧ D.c ≤ (T.pos u).im ∧ (T.pos u).im ≤ D.d :=
    ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩
  rcases Finset.mem_union.mp hv with hs | hb
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    have hu : v ∈ D.belt := ((K.seen i v).mp hi).elim (fun h => K.drawing.buffered i h)
      ((K.drawing.proper i).inside v)
    exact ⟨T.pos v, belt hu, by simpa [box] using (sc.rad_pos (1/16)).le⟩
  obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.mp hb
  have hr : ‖T.pos v - z‖ ≤ rad η D.M (1/16) := (Finset.mem_filter.mp h).2
  refine ⟨z, ?_, max_le ((Complex.abs_re_le_norm _).trans hr)
    ((Complex.abs_im_le_norm _).trans hr)⟩
  have hab : D.a ≤ D.b := by linarith [show D.a + 20*T.dMax ≤ D.b from D.deep, T.dMax_pos]
  have hcd : D.c ≤ D.d := by linarith [D.wide, T.dMax_pos]
  simp only [guardCenters, Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | rfl | ⟨i, _, rfl⟩
  · exact ⟨hab, le_rfl, le_rfl, hcd⟩
  · exact ⟨hab, le_rfl, hcd, le_rfl⟩
  · exact belt ((K.drawing.proper i).inside _ (K.family.onPath i))

private theorem sites_subset (K : D.Catalogue) (η : ℝ) (r : History K.n k) :
    K.family.sites r ⊆ K.guardSites η := by
  intro v hv
  obtain ⟨i, hi⟩ := Family.sites_mem.mp hv
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hi⟩)

theorem overflow_dep (K : D.Catalogue) (m : ℕ) (η : ℝ) :
    DependsOnFinset (K.family.overflow m) (K.guardSites η) := by
  intro σ τ he
  exact exists_congr fun r =>
    ⟨fun h => Family.Run.stable h fun v hv => he v (K.sites_subset η r hv),
     fun h => Family.Run.stable h fun v hv => (he v (K.sites_subset η r hv)).symm⟩

private theorem band_on_guardSites (sc : Scales s L η D.M l)
    {z : ℂ} (hz : z ∈ K.guardCenters) {u : ℝ} (hu : 1/16 ≤ u) {a : ℝ} {c : Bool} :
    DependsOnFinset (band T c z a (rad η D.M u)) (K.guardSites η) := by
  intro σ τ he
  refine band_dep σ τ (fun v hv => he v (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩)))
  obtain ⟨hb, _, hr⟩ := Finset.mem_filter.mp hv
  obtain ⟨w, hw⟩ := Square.incident_of_ball hb
  exact T.mem_ballVertsFinset_of_adj _ _ hw (by linarith [sc.rad_mono hu, sc.rad_pos u])

private theorem both_dep {A B : Event T} {S : Finset T.V}
    (ha : DependsOnFinset A S) (hb : DependsOnFinset B S) : DependsOnFinset (A ∩ B) S :=
  fun σ τ he => and_congr (ha σ τ he) (hb σ τ he)

theorem corners_dep (sc : Scales s L η D.M l) {z : ℂ} (hz : z ∈ K.guardCenters) :
    DependsOnFinset (corners T z η D.M) (K.guardSites η) :=
  both_dep (band_on_guardSites sc hz (by norm_num : (1/16 : ℝ) ≤ 3/32))
    (band_on_guardSites sc hz le_rfl)

theorem triple_dep (sc : Scales s L η D.M l) {z : ℂ} (hz : z ∈ K.guardCenters) (c : Bool) :
    DependsOnFinset (triple T c z η D.M) (K.guardSites η) :=
  both_dep (both_dep (band_on_guardSites sc hz (by norm_num : (1/16 : ℝ) ≤ 3/8))
    (band_on_guardSites sc hz (by norm_num : (1/16 : ℝ) ≤ 1/4)))
    (band_on_guardSites sc hz (by norm_num : (1/16 : ℝ) ≤ 3/4))

/-- The completion test itself uses only the unexamined part of the support. -/
theorem guarded_dep (K : D.Catalogue) (sc : Scales s L η D.M l)
    (r : History K.n k) (i : Fin k) :
    DependsOnFinset ((record T K.family r i).guarded η D.M)
      (K.guardSites η \ (record T K.family r i).seen) :=
  fresh_dep _ (triple_dep sc (K.tip_center (r i).1) _)

theorem missed_dep (K : D.Catalogue) (sc : Scales s L η D.M l) (j : Fin m) :
    DependsOnFinset (missed (logAt T K.family j) η D.M) (K.guardSites η) := by
  intro σ τ he
  simp only [missed, Set.mem_iUnion]
  refine exists_congr fun a => and_congr ((logAt T K.family j a).dep σ τ
    (fun v hv => he v (K.sites_subset η a.2 hv))) (not_congr ?_)
  have hc := K.tip_center (a.2 (Fin.last _)).1
  exact fresh_dep (logAt T K.family j a).seen
    (triple_dep sc hc (logAt T K.family j a).color) σ τ
    (fun v hv => he v (Finset.mem_sdiff.mp hv).1)

theorem good_dep (K : D.Catalogue) (sc : Scales s L η D.M l) (m : ℕ) :
    DependsOnFinset (K.good m η) (K.guardSites η) := by
  intro σ τ he
  refine and_congr (and_congr (not_congr (K.overflow_dep m η σ τ he))
    (and_congr (corners_dep sc (K := K) (z := ⟨D.b, D.c⟩) ?_ σ τ he)
      (corners_dep sc (K := K) (z := ⟨D.b, D.d⟩) ?_ σ τ he))) (not_congr ?_)
  · simp [guardCenters]
  · simp [guardCenters]
  · simp only [Set.mem_iUnion]
    exact exists_congr fun j => K.missed_dep sc j σ τ he

theorem good_local (K : D.Catalogue) (sc : Scales s L η D.M l) (m : ℕ) :
    ∃ S, DependsOnFinset (K.good m η) S ∧ ∀ v ∈ S, ∃ z : ℂ,
      (D.a ≤ z.re ∧ z.re ≤ D.b ∧ D.c ≤ z.im ∧ z.im ≤ D.d) ∧
      box (T.pos v - z) ≤ 2 * rad η D.M (1/16) := by
  refine ⟨K.guardSites η, K.good_dep sc m, fun v hv => ?_⟩
  obtain ⟨z, hz, h⟩ := guardSites_near sc hv
  exact ⟨z, hz, by linarith [sc.rad_pos (1/16)]⟩

end Catalogue
end PercolationRSW.ArmSweep.Flat.Strip
