-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatBelt

@[expose] public section

/-!
# Disjoint gate trees for a rectangular sweep

The right edge of the strip has normal angle zero. A neighbourhood of
each chosen tip stays between the free walls and away from the entry.
Within that neighbourhood the drawing's barrier and the catalogue's
exit order give the two local rules of a screen.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open GuardAnnuli ScreenGates PeriodicTriangulation
open Square (gateNode gateNode_connected)
open scoped Classical

variable {T : PeriodicTriangulation} {D : Strip T} {η s L : ℝ} {k l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {K : D.Catalogue}
  {ω : T.V → Bool} {run : History K.n k}

private theorem normal_zero (z : ℂ) : normal 0 z = z.re := by simp [normal]

private theorem tangent_zero (z : ℂ) : tangent 0 z = z.im := by simp [tangent]

theorem box_eq_re {z : ℂ} (hx : D.a < z.re) (hy : D.wall z) : box z = z.re := by
  have hp := D.pos
  rw [box, abs_of_pos (by linarith [D.left] : 0 < z.re),
    abs_of_pos (by linarith [D.bottom, hy.1] : 0 < z.im)]
  exact max_eq_left (by linarith [D.left, D.top, hy.2])

namespace Catalogue

variable (K : D.Catalogue)

theorem tip_exit (j : Fin K.n) : K.family.tip j ∈ D.exitSites := by
  obtain ⟨v, hv, he⟩ := (K.drawing.proper j).finish
  rwa [← Option.some.inj (he.symm.trans (K.drawing.tip j))]

theorem seen_belt (j : Fin K.n) {v : T.V} (hv : v ∈ K.family.seen j) : v ∈ D.belt :=
  ((K.seen j v).mp hv).elim (fun h => K.drawing.buffered j h)
    ((K.drawing.proper j).inside v)

theorem seen_run {run : History K.n k} (hr : K.family.Run ω run) (i : Fin k) :
    (record T K.family run i).seen = K.family.seen (run i).1 := by
  refine seen_current _ ?_
  intro j hj
  rcases hj.eq_or_lt with h | h
  · subst j
    exact fun _ hv => hv
  · exact K.nested _ _ (hr.ordered h) (fun _ hv => hr.disjoint _ _ h.ne _ hv)

theorem tip_level (j : Fin K.n) :
    normal 0 (T.pos (K.family.tip j)) ∈ Set.Icc (D.b - T.dMax) D.b := by
  rw [normal_zero]
  exact ⟨(D.exit_bound (K.tip_exit j)).le, (K.tip_exit j).1.2.1.le⟩

/-- The flat entry gives the distant vertex needed by the two guard circuits. -/
theorem entry_far (sc : Scales s L η D.M l) (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a)
    (j : Fin K.n) {v : T.V} (hv : v ∈ D.entry) :
    0.9 * rad η D.M (1/4) ≤ ‖T.pos v - T.pos (K.family.tip j)‖ := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (T.pos v - T.pos (K.family.tip j)))).1
  rw [Complex.sub_re] at h
  have hd : D.a + 20*T.dMax ≤ D.b := D.deep
  linarith [D.entry_bound hv, D.exit_bound (K.tip_exit j),
    sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1/4), T.dMax_pos]

/-- The disk used to construct the gate has room on all three non-exit sides. -/
theorem neighborhood (sc : Scales s L η D.M l) (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a)
    (j : Fin K.n) (ht : (T.pos (K.family.tip j)).im ∈
      Set.Icc (D.c + rad η D.M (1/8)) (D.d - rad η D.M (1/8)))
    {z : ℂ} (hz : ‖z - T.pos (K.family.tip j)‖ ≤ 2 * rad η D.M (1/4)) :
    D.a + 10 * rad η D.M (1/16) < z.re ∧
      D.c + rad η D.M (1/8) / 2 < z.im ∧ z.im < D.d - rad η D.M (1/8) / 2 := by
  have hx := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  have hd : D.a + 20*T.dMax ≤ D.b := D.deep
  refine ⟨?_, ?_⟩
  · linarith [D.exit_bound (K.tip_exit j), sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1/4),
      T.dMax_pos]
  · have r := rad_gap sc (by norm_num : (1/8 : ℝ) + 1/32 ≤ 1/4)
    constructor <;> linarith [ht.1, ht.2, sc.rad_pos (1/8)]

theorem patch (sc : Scales s L η D.M l) (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a)
    (j : Fin K.n) (ht : (T.pos (K.family.tip j)).im ∈
      Set.Icc (D.c + rad η D.M (1/8)) (D.d - rad η D.M (1/8))) :
    Patch T (T.pos (K.family.tip j)) 0 D.ε η D.M := by
  refine ⟨fun z => by rw [normal_zero, tangent_zero]; rfl, K.tip_level j, ?_⟩
  intro z hz
  obtain ⟨hx, hy, hy'⟩ := K.neighborhood sc gap j ht hz
  have h : D.a < z.re := by linarith [sc.rad_pos (1/16)]
  have hw : D.wall z := by constructor <;> linarith [sc.rad_pos (1/8)]
  rw [box_eq_re h hw, normal_zero]
  exact ⟨rfl, by linarith [D.left, D.shift.2, D.pos, T.dMax_pos,
    show D.a + 20*T.dMax ≤ D.M - 4*T.dMax - D.ε from D.deep],
    by linarith [D.bottom, D.pos]⟩

/-- Membership in the trace agrees with visibility at this very crossing.
Only right-side neighbours invoke the drawing barrier. -/
theorem screen {run : History K.n k} (sc : Scales s L η D.M l)
    (hR : HasUniformEuclideanRSW T p s L profile) (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a)
    (hr : K.family.Run ω run) (i : Fin k) (ht : (T.pos (K.family.tip (run i).1)).im ∈
      Set.Icc (D.c + rad η D.M (1/8)) (D.d - rad η D.M (1/8))) :
    Screen T (T.pos (record T K.family run i).site) 0 D.b (0.9 * rad η D.M (1/4))
      (record T K.family run i).seen (K.family.path (run i).1) := by
  rw [K.seen_run hr i, record_site]
  let j := (run i).1
  let x := T.pos (K.family.tip j)
  have near {z : ℂ} (hz : ‖z - x‖ ≤ 2 * rad η D.M (1/4)) : D.a < z.re ∧ D.wall z := by
    obtain ⟨hx, hy, hy'⟩ := K.neighborhood sc gap j ht hz
    exact ⟨by linarith [sc.rad_pos (1/16)], by constructor <;> linarith [sc.rad_pos (1/8)]⟩
  have belt {u v : T.V} (e : T.G.Adj u v) (hu : ‖T.pos u - x‖ ≤ 2 * rad η D.M (1/4))
      (hb : normal 0 (T.pos u) ≤ D.b) : u ∈ D.belt := by
    rw [normal_zero] at hb
    exact ⟨(near hu).1, lt_of_le_of_ne hb (D.generic u ⟨v, e⟩).2, (near hu).2⟩
  have r := sc.rad_pos (1/4)
  refine ⟨K.tip_level j, K.family.visible j, ?_, ?_, ?_⟩
  · intro v hv
    rw [normal_zero]
    exact (K.seen_belt j hv).2.1.le
  · intro u v e hu hb h₁ h₂
    rcases (K.seen j v).mp h₂ with h | h
    · have hu' := belt e (by unfold x j; linarith) hb
      exact (h₁ ((K.seen j u).mpr (K.drawing.barrier j
        ⟨e, hu', K.drawing.buffered j h⟩ h))).elim
    · exact h
  · intro u v e hv hu hv'
    rw [normal_zero] at hv'
    have hw := (near (z := T.pos v) (by unfold x j; linarith)).2
    have hm : 200*T.dMax ≤ rad η D.M (1/4) := by
      refine le_trans ?_ (sc.rad_mono (by norm_num : (1/4 : ℝ) ≤ 1))
      simpa [rad] using (sc.mesh hR).1
    have hu' := belt e (by
      unfold x j
      linarith [norm_sub_le_norm_sub_add_norm_sub (T.pos u) (T.pos v)
        (T.pos (K.family.tip (run i).1)), T.edge_dist_le_dMax e]) hu
    rw [tangent_zero, Complex.sub_im]
    exact K.order j u ⟨hu', v, e, hw, hv'⟩ v e hw hv'

/-- Flat version of `Trace.clearance`. Apply the same two guard circuits
with the entry distance in place of the inner-square witness. -/
theorem clearance {run : History K.n k} (sc : Scales s L η D.M l)
    (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hr : K.family.Run ω run)
    {i j : Fin k} (hg : ω ∈ (record T K.family run i).guarded η D.M) (hij : i < j) :
    ∀ v ∈ K.family.path (run j).1,
      1.1 * rad η D.M (1/2) ≤ ‖T.pos v - T.pos (K.family.tip (run i).1)‖ := by
  have hj := K.drawing.proper (run j).1
  obtain ⟨u, hu, he⟩ := hj.start
  exact triple_excludes sc hg _ _ (fun a ha => (hj.walk a ha).1)
    (hr j).1.1 (ArmSweep.unseen hr hij) u (List.mem_of_mem_head? he)
    (K.entry_far sc gap _ hu)

theorem tip_clearance {run : History K.n k} (sc : Scales s L η D.M l)
    (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hr : K.family.Run ω run)
    (hg : ∀ i, ω ∈ (record T K.family run i).guarded η D.M)
    {i j : Fin k} (hij : i ≠ j) :
    1.1 * rad η D.M (1/2) ≤
      ‖T.pos (K.family.tip (run i).1) - T.pos (K.family.tip (run j).1)‖ := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [norm_sub_rev]
    exact K.clearance sc gap hr (hg i) h _ (K.family.onPath _)
  · exact K.clearance sc gap hr (hg j) h _ (K.family.onPath _)

/-- Visibility excludes the past and present crossings. The full later
crossings are unseen, so their clearance excludes the gate support. -/
theorem gate_clear {run : History K.n k} (sc : Scales s L η D.M l)
    (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hr : K.family.Run ω run)
    {i : Fin k} (hg : ω ∈ (record T K.family run i).guarded η D.M)
    (g : Gate (record T K.family run i) (K.family.path (run i).1) 0 D.b η D.M ω)
    (j : Fin k) : g.q.support.Disjoint (K.family.path (run j).1) := by
  intro v hv hv'
  rcases le_or_gt j i with h | h
  · exact g.unseen v hv (mem_seen.mpr ⟨j, h, K.family.visible _ v hv'⟩)
  · have hh := (g.radius v hv).2
    rw [record_site] at hh
    linarith [K.clearance sc gap hr hg h v hv',
      sc.rad_mono (by norm_num : (1/2 : ℝ) ≤ 3/4), sc.rad_pos (1/2)]

end Catalogue

/-- Simultaneous gates with their actual face hits. Each target includes
the entire selected crossing, even when the contact is an interior vertex. -/
structure GateTrees (K : D.Catalogue) (ω : T.V → Bool) (η : ℝ) (run : History K.n k) where
  gate : ∀ i, Gate (record T K.family run i) (K.family.path (run i).1) 0 D.b η D.M ω
  endpoint : Fin k → ℂ
  patch : ∀ i, Patch T (T.pos (K.family.tip (run i).1)) 0 D.ε η D.M
  actual : ∀ i, Actual T 0 η D.M (T.pos (K.family.tip (run i).1))
    (endpoint i) (gate i).q.support
  spaced : ∀ i j, i ≠ j → rad η D.M (1/2) < ‖endpoint i - endpoint j‖
  hit_margin : ∀ i, D.c + rad η D.M (1/8) / 2 < (endpoint i).im ∧
    (endpoint i).im < D.d - rad η D.M (1/8) / 2
  clear : ∀ i j, (gate i).q.support.Disjoint (K.family.path (run j).1)
  connected : ∀ i, ∀ v ∈ gateNode (gate i),
    ∃ w : T.G.Walk v (gate i).y, ∀ u ∈ w.support, u ∈ gateNode (gate i)
  color : ∀ i, ∀ v ∈ gateNode (gate i), ω v = (run i).2
  disjoint : ∀ i j, i ≠ j → Disjoint (gateNode (gate i)) (gateNode (gate j))
  radius : ∀ i, ∀ v ∈ (gate i).q.support, ‖T.pos v - endpoint i‖ < 2 * rad η D.M (3/4)
  depth : ∀ i, ∀ v ∈ (gate i).q.support, D.a + 10 * rad η D.M (1/16) < (T.pos v).re ∧
    D.c + rad η D.M (1/8) / 2 < (T.pos v).im ∧ (T.pos v).im < D.d - rad η D.M (1/8) / 2
  domain : ∀ i, ∀ v ∈ gateNode (gate i), D.a < (T.pos v).re ∧ D.wall (T.pos v)
  bound : ∀ i, ∀ v ∈ gateNode (gate i), box (T.pos v) ≤ D.M + η*D.M + T.dMax

namespace GateTrees

variable (E : GateTrees K ω η run)

abbrev angle (_E : GateTrees K ω η run) (_i : Fin k) : ℝ := 0

abbrev node (i : Fin k) : Set T.V := gateNode (E.gate i)

theorem mem_node {i : Fin k} {v : T.V} :
    v ∈ E.node i ↔ v ∈ K.family.path (run i).1 ∨ v ∈ (E.gate i).q.support := Iff.rfl

theorem crossing_mem (i : Fin k) {v : T.V} (h : v ∈ K.family.path (run i).1) :
    v ∈ E.node i := Or.inl h

theorem gate_mem (i : Fin k) {v : T.V} (h : v ∈ (E.gate i).q.support) :
    v ∈ E.node i := Or.inr h

theorem end_mem (i : Fin k) : (E.gate i).y ∈ E.node i :=
  E.gate_mem i (E.gate i).q.end_mem_support

theorem pairwise : Pairwise fun i j => Disjoint (E.node i) (E.node j) :=
  fun i j hij => E.disjoint i j hij

theorem node_targets : Assign.Targets T.G E.node (fun i => (E.gate i).y) :=
  ⟨E.pairwise, E.end_mem, E.connected⟩

theorem monochrome (i : Fin k) (v : T.V) (hv : v ∈ E.node i) :
    ω v = ω (E.gate i).y :=
  (E.color i v hv).trans (E.color i _ (E.end_mem i)).symm

theorem finite (i : Fin k) : (E.node i).Finite := by
  apply (K.family.path (run i).1 ++ (E.gate i).q.support).toFinset.finite_toSet.subset
  intro v hv
  exact List.mem_toFinset.mpr (List.mem_append.mpr (E.mem_node.mp hv))

theorem wall (i : Fin k) (v : T.V) (hv : v ∈ E.node i) : D.wall (T.pos v) :=
  (E.domain i v hv).2

theorem re_bound (i : Fin k) (v : T.V) (hv : v ∈ E.node i) :
    (T.pos v).re ≤ D.M + η*D.M + T.dMax := by
  rw [← box_eq_re (E.domain i v hv).1 (E.wall i v hv)]
  exact E.bound i v hv

theorem confined (i : Fin k) (v : T.V) (hv : v ∈ E.node i) :
    D.a < (T.pos v).re ∧ (T.pos v).re ≤ D.M + η*D.M + T.dMax ∧ D.wall (T.pos v) :=
  ⟨(E.domain i v hv).1, E.re_bound i v hv, E.wall i v hv⟩

theorem gate_bound (i : Fin k) (v : T.V) (hv : v ∈ (E.gate i).q.support) :
    box (T.pos v) ≤ D.M + η*D.M + T.dMax :=
  E.bound i v (E.gate_mem i hv)

theorem end_box (i : Fin k) : D.M + η*D.M < box (T.pos (E.gate i).y) :=
  (E.gate i).finish.trans_le ((E.patch i).frame.le _)

theorem end_re (i : Fin k) : D.M + η*D.M < (T.pos (E.gate i).y).re := by
  rw [← normal_zero]
  exact (E.gate i).finish

theorem hit_re (i : Fin k) : (E.endpoint i).re = D.M := by
  rw [← normal_zero]
  exact (E.actual i).face

theorem spaced_im (i j : Fin k) (hij : i ≠ j) :
    rad η D.M (1/2) < |(E.endpoint i).im - (E.endpoint j).im| := by
  have h := (E.spaced i j hij).trans_le (Complex.norm_le_abs_re_add_abs_im _)
  simpa only [Complex.sub_re, E.hit_re, sub_self, abs_zero, zero_add, Complex.sub_im] using h

/-- A later tip is unseen at an earlier step. The exit order, even
with its two-edge error, fixes the sign of the actual separation. -/
theorem spaced_of_lt (sc : Scales s L η D.M l)
    (hR : HasUniformEuclideanRSW T p s L profile) (hr : K.family.Run ω run)
    {i j : Fin k} (hij : i < j) :
    (E.endpoint i).im + rad η D.M (1/2) < (E.endpoint j).im := by
  have ht := K.tip_exit (run j).1
  obtain ⟨v, e, hw, hb⟩ := ht.2
  have ho := (K.order (run i).1 _ ht v e hw hb).2 (hr.unseen hij _ (K.family.onPath _))
  have he := (abs_le.mp ((Complex.abs_im_le_norm _).trans (T.edge_dist_le_dMax e))).1
  have hi := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (E.actual i).near)).2
  have hj := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (E.actual j).near)).1
  rw [Complex.sub_im] at he hi hj
  have hm : 200*T.dMax ≤ rad η D.M (1/2) := by
    refine le_trans ?_ (sc.rad_mono (by norm_num : (1/2 : ℝ) ≤ 1))
    simpa [rad] using (sc.mesh hR).1
  apply lt_of_not_ge
  intro h
  apply (E.spaced_im j i hij.ne').not_ge
  rw [abs_le]
  constructor <;> linarith [rad_gap sc (by norm_num : (1/2 : ℝ) + 1/32 ≤ 3/4), T.dMax_pos]

/-- In the middle half of the right face the wall margins also keep
the actual endpoints clear of all four square marks. -/
theorem marked (i : Fin k) (j : Bool × Bool) :
    rad η D.M (1/8) < ‖E.endpoint i - mark D.M j‖ := by
  have h := abs_le.mp (Complex.abs_im_le_norm (E.endpoint i - mark D.M j))
  rw [Complex.sub_im] at h
  obtain ⟨lo, hi⟩ := E.hit_margin i
  rcases j with ⟨j, b⟩
  cases b <;> simp only [mark, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    linarith [D.bottom, D.top]

theorem cap_re (i : Fin k) (v : T.V) (hv : v ∈ E.node i) (hh : D.b ≤ (T.pos v).re) :
    ‖T.pos v - E.endpoint i‖ < 2 * rad η D.M (3/4) := by
  rcases E.mem_node.mp hv with h | h
  · exact (hh.not_gt (show v ∈ D.belt from (K.drawing.proper _).inside v h).2.1).elim
  · exact E.radius i v h

theorem cap (i : Fin k) (v : T.V) (hv : v ∈ E.node i) (hh : D.M - 4*T.dMax < box (T.pos v)) :
    ‖T.pos v - E.endpoint i‖ < 2 * rad η D.M (3/4) := by
  rw [box_eq_re (E.domain i v hv).1 (E.wall i v hv)] at hh
  exact E.cap_re i v hv ((sub_le_self _ D.shift.1).trans hh.le)

end GateTrees

/-- A first crossing of the terminal level overshoots by at most one edge. -/
private theorem gate_re_bound {t : Trace T} {C : List T.V}
    (sc : Scales s L η D.M l) (g : Gate t C 0 D.b η D.M ω)
    (v : T.V) (hv : v ∈ g.q.support) : (T.pos v).re ≤ D.M + η*D.M + T.dMax := by
  rw [← normal_zero]
  rcases le_or_gt (normal 0 (T.pos v)) (D.M + η*D.M) with h | h
  · exact h.trans (le_add_of_nonneg_right T.dMax_pos.le)
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
  cases a with
  | zero =>
    have hd : g.q.support[0] = g.d := by simp
    rw [hd] at h
    have hs := g.start
    unfold b outer at hs
    linarith [D.shift.1, T.dMax_pos, mul_pos sc.pos sc.M_pos]
  | succ a =>
    have e := isVertexWalk_of_walk g.q a ha
    have hprev : normal 0 (T.pos g.q.support[a]) ≤ D.M + η*D.M := by
      apply le_of_not_gt
      intro h'
      exact e.ne ((g.first _ (List.getElem_mem _) h').trans (g.first _ (List.getElem_mem _) h).symm)
    exact (normal_edge e.symm 0).trans (add_le_add_left hprev _)

/-- Attach a gate to every selected crossing. The guard hypotheses
concern only the actual prefixes of this run. -/
theorem Catalogue.guarded_trees (K : D.Catalogue) {run : History K.n k}
    (sc : Scales s L η D.M l) (hR : HasUniformEuclideanRSW T p s L profile)
    (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hr : K.family.Run ω run)
    (ht : ∀ i, D.c + rad η D.M (1/8) ≤ (T.pos (K.family.tip (run i).1)).im ∧
      (T.pos (K.family.tip (run i).1)).im ≤ D.d - rad η D.M (1/8))
    (hg : ∀ i, ω ∈ (record T K.family run i).guarded η D.M) :
    Nonempty (GateTrees K ω η run) := by
  have hp i := K.patch sc gap (run i).1 (ht i)
  have H i := K.screen sc hR gap hr i (ht i)
  let g := fun i => Classical.choice (gate_of_guarded sc hR D.shift.2 (H i) (hg i))
  choose endpoint ha using fun i => (g i).actual sc hR D.shift (hp i) (H i)
  have clear i j := K.gate_clear sc gap hr (hg i) (g i) j
  have far (i j : Fin k) (hij : i ≠ j) := K.tip_clearance sc gap hr hg hij
  have r := sc.rad_mono (by norm_num : (1/4 : ℝ) ≤ 3/4)
  have depth (i) (v : T.V) (hv : v ∈ (g i).q.support) :=
    K.neighborhood sc gap (run i).1 (ht i) (z := T.pos v) (by
      have h := ((g i).radius v hv).2
      rw [record_site] at h
      linarith [sc.rad_pos (1/4)])
  have dom (i) (v : T.V) (hv : v ∈ gateNode (g i)) : D.a < (T.pos v).re ∧ D.wall (T.pos v) := by
    rcases hv with h | h
    · have hb : v ∈ D.belt := (K.drawing.proper _).inside v h
      exact ⟨hb.1, hb.2.2⟩
    · obtain ⟨hx, hy, hz⟩ := depth i v h
      exact ⟨by linarith [sc.rad_pos (1/16)], by constructor <;> linarith [sc.rad_pos (1/8)]⟩
  refine ⟨⟨g, endpoint, hp, ha, ?_, ?_, clear, ?_, ?_, ?_, ?_, depth, dom, ?_⟩⟩
  · exact fun i j hij => (ha i).toFaceHit.separated (ha j).toFaceHit sc (far i j hij)
  · intro i
    apply And.right (K.neighborhood sc gap (run i).1 (ht i) (z := endpoint i) ?_)
    have h := (ha i).near
    rw [record_site] at h
    linarith [sc.rad_pos (1/4)]
  · exact fun i => gateNode_connected (g i) (fun a h => ((K.drawing.proper _).walk a h).1)
  · intro i v hv
    rcases hv with h | h
    · exact ((hr i).1.1 v h).trans (hr i).2
    · exact (g i).color v h
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hr.disjoint i j hij v hi hj
    · exact clear j i hj hi
    · exact clear i j hi hj
    · exact (g i).disjoint (g j) sc (far i j hij) hi hj
  · intro i v hv
    have h := norm_sub_le (T.pos v - T.pos (record T K.family run i).site)
      (endpoint i - T.pos (record T K.family run i).site)
    rw [sub_sub_sub_cancel_right] at h
    linarith [((g i).radius v hv).2, (ha i).near, sc.rad_pos (3/4)]
  · intro i v hv
    rw [box_eq_re (dom i v hv).1 (dom i v hv).2]
    rcases hv with h | h
    · have hb := (show v ∈ D.belt from (K.drawing.proper _).inside v h).2.1
      unfold b outer at hb
      linarith [D.shift.1, T.dMax_pos, mul_pos sc.pos sc.M_pos]
    · exact gate_re_bound sc (g i) v h

end PercolationRSW.ArmSweep.Flat.Strip
