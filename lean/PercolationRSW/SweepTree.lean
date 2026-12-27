-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SquareGeometry

@[expose] public section

/-!
# Gate trees in a successful half-square sweep

Each gate is attached to the entire selected crossing. Both directions along
that crossing remain available to a path arriving at an arbitrary vertex.
The trees are vertex sets, with connectivity witnessed by ambient walks.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.ArmSweep.Square

open GuardAnnuli ScreenGates PeriodicTriangulation
open scoped Classical

variable {T : PeriodicTriangulation} {N ε η s L : ℝ} {p : unitInterval} {profile : ℝ → ℝ}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax} {k count l : ℕ}
  {K : Catalogue T hn he} {ω : T.V → Bool} {run : History K.n k}

/-- Keep both the start and the tip even when the contact is strictly between them. -/
def gateNode {t : Trace T} {C : List T.V} {θ R M : ℝ} (g : Gate t C θ R η M ω) : Set T.V :=
  {v | v ∈ C ∨ v ∈ g.q.support}

/-- Simultaneous data for every step in the given run. The endpoint is the
actual face hit of the gate suffix. -/
structure GateTrees (K : Catalogue T hn he) (ω : T.V → Bool) (η : ℝ) (run : History K.n k) where
  angle : Fin k → ℝ
  gate : ∀ i, Gate (record T K.family run i) (K.family.path (run i).1) (angle i)
    (outer T ε (2*N)) η (2*N) ω
  endpoint : Fin k → ℂ
  patch : ∀ i, Patch T (T.pos (K.family.tip (run i).1)) (angle i) ε η (2*N)
  actual : ∀ i, Actual T (angle i) η (2*N) (T.pos (K.family.tip (run i).1))
    (endpoint i) (gate i).q.support
  spaced : ∀ i j, i ≠ j → rad η (2*N) (1/2) < ‖endpoint i - endpoint j‖
  marked : ∀ i j, rad η (2*N) (1/8) < ‖endpoint i - mark (2*N) j‖
  clear : ∀ i j, (gate i).q.support.Disjoint (K.family.path (run j).1)
  connected : ∀ i, ∀ v ∈ gateNode (gate i),
    ∃ w : T.G.Walk v (gate i).y, ∀ u ∈ w.support, u ∈ gateNode (gate i)
  color : ∀ i, ∀ v ∈ gateNode (gate i), ω v = (run i).2
  disjoint : ∀ i j, i ≠ j → Disjoint (gateNode (gate i)) (gateNode (gate j))
  radius : ∀ i, ∀ v ∈ (gate i).q.support, ‖T.pos v - endpoint i‖ < 2*rad η (2*N) (3/4)
  depth : ∀ i, ∀ v ∈ (gate i).q.support,
    rad η (2*N) (1/8) / 2 < (T.pos v).im ∧ N + 4*T.dMax + ε < box (T.pos v)
  bound : ∀ i, ∀ v ∈ gateNode (gate i), box (T.pos v) ≤ 2*N + η*(2*N) + T.dMax

namespace GateTrees

variable (E : GateTrees K ω η run)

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

theorem monochrome (i : Fin k) (v : T.V) (hv : v ∈ E.node i) :
    ω v = ω (E.gate i).y :=
  (E.color i v hv).trans (E.color i _ (E.end_mem i)).symm

theorem end_box (i : Fin k) : 2*N + η*(2*N) < box (T.pos (E.gate i).y) :=
  (E.gate i).finish.trans_le ((E.patch i).frame.le _)

theorem gate_bound (i : Fin k) (v : T.V) (hv : v ∈ (E.gate i).q.support) :
    box (T.pos v) ≤ 2*N + η*(2*N) + T.dMax :=
  E.bound i v (E.gate_mem i hv)

theorem finite (i : Fin k) : (E.node i).Finite := by
  apply (K.family.path (run i).1 ++ (E.gate i).q.support).toFinset.finite_toSet.subset
  intro v hv
  exact List.mem_toFinset.mpr (List.mem_append.mpr (E.mem_node.mp hv))

end GateTrees

/-- The crossing may have to be followed backwards from the arrival vertex. -/
theorem gateNode_connected {t : Trace T} {C : List T.V} {θ R M : ℝ}
    (g : Gate t C θ R η M ω) (hw : IsVertexWalk T.G C) (v : T.V) (hv : v ∈ gateNode g) :
    ∃ w : T.G.Walk v g.y, ∀ u ∈ w.support, u ∈ gateNode g := by
  rcases hv with hv | hv
  · obtain ⟨p, hp⟩ := walk_of_isVertexWalk C (List.ne_nil_of_mem hv) hw
    have hv' : v ∈ p.support := hp.symm ▸ hv
    have hz : g.z ∈ p.support := hp.symm ▸ g.contact
    let a := (p.takeUntil v hv').reverse.append (p.takeUntil g.z hz)
    refine ⟨a.append (.cons g.attach g.q), fun u hu => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu with h | h
    · left
      rw [← hp]
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h with h | h
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
        exact p.support_takeUntil_subset_support hv' h
      · exact p.support_takeUntil_subset_support hz h
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl g.contact
      · exact Or.inr h
  · exact ⟨g.q.dropUntil v hv, fun _ hu => Or.inr (g.q.support_dropUntil_subset_support hv hu)⟩

/-- All chosen crossing vertices satisfy the strict buffered inequalities. -/
theorem Catalogue.crossing_buffered (K : Catalogue T hn he) (a : Fin K.n)
    (v : T.V) (hv : v ∈ K.family.path a) : Buffered T ε (2*N) (T.pos v) :=
  ((K.geometry.belt v).mp ((K.drawing.proper a).inside v hv)).1

namespace GateTrees

variable (E : GateTrees K ω η run)

/-- All points of a tree beyond the buffered square belong to its gate. -/
theorem cap (i : Fin k) (v : T.V) (hv : v ∈ E.node i)
    (hv' : 2*N - 4*T.dMax < box (T.pos v)) :
    ‖T.pos v - E.endpoint i‖ < 2*rad η (2*N) (3/4) := by
  rcases E.mem_node.mp hv with h | h
  · have hb := (K.crossing_buffered _ v h).2.2
    unfold outer at hb
    linarith [he.1]
  · exact E.radius i v h

theorem domain (sc : Scales s L η (2*N) l) (i : Fin k) (v : T.V) (hv : v ∈ E.node i) :
    0 < (T.pos v).im ∧ N + 4*T.dMax + ε < box (T.pos v) := by
  rcases E.mem_node.mp hv with h | h
  · have hb := K.crossing_buffered _ v h
    exact ⟨hb.1, by linarith [hb.2.1]⟩
  · have hd := E.depth i v h
    exact ⟨by linarith [hd.1, sc.rad_pos (1/8)], hd.2⟩

end GateTrees

/-- A gate avoids its own crossing and every earlier crossing by visibility.
For a later crossing, its first vertex has an edge meeting the inner level.
The resulting clearance at exponent 1/16 suffices for the no-return test. -/
theorem Catalogue.gate_clear (K : Catalogue T hn he) {run : History K.n k}
    (sc : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L profile)
    (hr : K.family.Run ω run) {i : Fin k} {θ : ℝ}
    (hg : ω ∈ (record T K.family run i).guarded η (2*N))
    (P : Patch T (T.pos (K.family.tip (run i).1)) θ ε η (2*N))
    (g : Gate (record T K.family run i) (K.family.path (run i).1) θ
      (outer T ε (2*N)) η (2*N) ω) (j : Fin k) :
    g.q.support.Disjoint (K.family.path (run j).1) := by
  rcases le_or_gt j i with hji | hij
  · exact fun v hv hv' => g.unseen v hv
      (mem_seen.mpr ⟨j, hji, K.family.visible _ v hv'⟩)
  have H := (K.geometry.sideOrder hr i sc P).screen P sc hR
  have hj := K.drawing.proper (run j).1
  obtain ⟨v, hv, hstart⟩ := hj.start
  have hi := entry_witness (show v ∈ entry T N ε from hv)
  have hfar := hi.far sc hR he.2 (K.fits.near (run i).1)
  exact g.avoids sc H hg (fun a ha => (hj.walk a ha).1) (hr j).1.1
    (fun u hu => (P.frame.le _).trans (K.crossing_buffered _ u hu).2.2.le)
    (fun _ hu => hr.disjoint j i hij.ne' _ hu) (List.mem_of_mem_head? hstart)
    ((mul_le_mul_of_nonneg_left (sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1/4))
      (by norm_num : (0 : ℝ) ≤ 0.9)).trans hfar)

/-- Even the part of the gate before the landing suffix stays in the
face patch. The last step can overshoot the outer edge by at most one mesh. -/
private theorem gate_box {t : Trace T} {C : List T.V} {θ : ℝ}
    (sc : Scales s L η (2*N) l) (hε : 0 ≤ ε)
    (P : Patch T (T.pos t.site) θ ε η (2*N))
    (g : Gate t C θ (outer T ε (2*N)) η (2*N) ω) (v : T.V) (hv : v ∈ g.q.support) :
    (rad η (2*N) (1/8) / 2 < (T.pos v).im ∧ N + 4*T.dMax + ε < box (T.pos v)) ∧
    box (T.pos v) ≤ 2*N + η*(2*N) + T.dMax := by
  have hr := (g.radius v hv).2
  obtain ⟨hf, hi, hy⟩ := P.face (T.pos v) (by
    linarith [sc.rad_mono (by norm_num : (1/4 : ℝ) ≤ 3/4), sc.rad_pos (1/4)])
  refine ⟨⟨hy, by linarith⟩, ?_⟩
  rw [hf]
  rcases le_or_gt (normal θ (T.pos v)) (2*N + η*(2*N)) with h | h
  · exact h.trans (le_add_of_nonneg_right T.dMax_pos.le)
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
  cases a with
  | zero =>
    have hd : g.q.support[0] = g.d := by simp
    rw [hd] at h
    have hs := g.start
    unfold outer at hs
    linarith [T.dMax_pos, mul_pos sc.pos sc.M_pos]
  | succ a =>
    have e := isVertexWalk_of_walk g.q a ha
    have hprev : normal θ (T.pos g.q.support[a]) ≤ 2*N + η*(2*N) := by
      apply le_of_not_gt
      intro h'
      exact e.ne ((g.first _ (List.getElem_mem _) h').trans (g.first _ (List.getElem_mem _) h).symm)
    exact (normal_edge e.symm θ).trans (add_le_add_left hprev _)

/-- Attach all gates of this run simultaneously. A prefix of a completed
sweep works as well, since neither guarding nor visibility needs its future. -/
theorem Catalogue.trial_trees (K : Catalogue T hn he) {run : History K.n k}
    (sc : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L profile)
    (ho : ω ∈ trial T K.family count N ε η) (hr : K.family.Run ω run) (hk : k ≤ count) :
    Nonempty (GateTrees K ω η run) := by
  have hb (i : Fin k) : box (T.pos (record T K.family run i).site) ≤ outer T ε (2*N) :=
    (K.crossing_buffered _ _ (K.family.onPath (run i).1)).2.2.le
  choose angle hp using fun i => trial_patch K.fits sc hR he ho hr i (hb i)
  have H (i) := (K.geometry.sideOrder hr i sc (hp i)).screen (hp i) sc hR
  let g := fun i => Classical.choice (gate_of_trial (i := i) sc hR he.2 ho hr hk (H i))
  choose endpoint ha using fun i => (g i).actual sc hR he (hp i) (H i)
  have clear (i j) := K.gate_clear sc hR hr (guarded ho hr hk i) (hp i) (g i) j
  have far (i j : Fin k) (hij : i ≠ j) :=
    tip_clearance K.fits sc hR he.2 ho hr hk hij.symm
  refine ⟨⟨angle, g, endpoint, hp, ha, ?_, ?_, clear, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i j hij => (ha i).toFaceHit.separated (ha j).toFaceHit sc (far i j hij)
  · exact fun i j => (ha i).toFaceHit.marked sc hR he j (trial_marks K.fits sc hR he ho hr i j)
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
    have r := (g i).radius v hv
    have b := (ha i).near
    have d := norm_sub_le (T.pos v - T.pos (record T K.family run i).site)
      (endpoint i - T.pos (record T K.family run i).site)
    rw [sub_sub_sub_cancel_right] at d
    linarith [r.2, sc.rad_pos (3/4)]
  · exact fun i v hv => (gate_box sc he.1 (hp i) (g i) v hv).1
  · intro i v hv
    rcases hv with h | h
    · have hloc := (K.fits.location _ v (K.family.visible _ v h)).2
      linarith [mul_pos sc.pos sc.M_pos, T.dMax_pos]
    · exact (gate_box sc he.1 (hp i) (g i) v h).2

end PercolationRSW.ArmSweep.Square
