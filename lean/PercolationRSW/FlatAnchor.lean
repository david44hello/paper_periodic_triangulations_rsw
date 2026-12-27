-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGates
public import PercolationRSW.FlatLeg
public import PercolationRSW.SweepUnion

@[expose] public section

/-!
# Reserving the terminal crossing on a flat strip

Assignment uses the connected target up to and including the first
site of the final crossing. The rest of that crossing is reserved for
extension after assignment. The expanded target includes both pieces.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open GuardAnnuli ScreenGates PeriodicTriangulation

variable {T : PeriodicTriangulation} {D : Strip T} {η H : ℝ} {ω : T.V → Bool}

/-- One stopped sweep, with an actual right-face crossing for each target. -/
structure Launch (D : Strip T) (η H : ℝ) (ω : T.V → Bool) where
  front : Front T.G ω
  domain : front.D = D.domain
  zone : ∀ i, ∀ v ∈ front.tree i, D.zone H v
  reached : ∀ i, D.reached H (front.site i)
  rest : Fin front.k → List T.V
  endpoint : Fin front.k → ℂ
  hit_re : ∀ i, (endpoint i).re = D.M
  spaced : ∀ i j, i ≠ j → rad η D.M (1/2) < ‖endpoint i - endpoint j‖
  hit_margin : ∀ i, D.c + rad η D.M (1/8) / 2 < (endpoint i).im ∧
    (endpoint i).im < D.d - rad η D.M (1/8) / 2
  across : ∀ i, Across T 0 η D.M (endpoint i) (front.site i :: rest i)
  ball : ∀ i, ∀ v ∈ front.site i :: rest i, ‖T.pos v - endpoint i‖ < rad η D.M (3/4)
  edge : ∀ i, ∃ hl : 2 ≤ (front.site i :: rest i).length,
    endpoint i ∈ closedSeg (T.pos (front.site i :: rest i)[0]) (T.pos (front.site i :: rest i)[1])
  rest_reached : ∀ i, ∀ v ∈ rest i, D.reached H v
  rest_color : ∀ i, ∀ v ∈ rest i, ω v = ω (front.site i)
  simple : ∀ i, (front.site i :: rest i).Nodup
  walk : ∀ i, IsVertexWalk T.G (front.site i :: rest i)
  unoccupied : ∀ i, ∀ v ∈ rest i, v ∉ front.tree i
  disjoint : ∀ i j, i ≠ j →
    Disjoint (front.tree i ∪ {v | v ∈ rest i}) (front.tree j ∪ {v | v ∈ rest j})
  cap : ∀ i, ∀ v ∈ front.tree i ∪ {v | v ∈ rest i}, D.b ≤ (T.pos v).re →
    ‖T.pos v - endpoint i‖ < 2 * rad η D.M (3/4)
  bound : ∀ i, ∀ v ∈ front.tree i ∪ {v | v ∈ rest i},
    (T.pos v).re ≤ D.M + η*D.M + T.dMax

namespace Launch

variable (P : Launch D η H ω)

def expanded (i : Fin P.front.k) : Set T.V := P.front.tree i ∪ {v | v ∈ P.rest i}

theorem pairwise : Pairwise fun i j => Disjoint (P.expanded i) (P.expanded j) :=
  fun i j hij => P.disjoint i j hij

theorem rest_zone (i : Fin P.front.k) (v : T.V) (hv : v ∈ P.rest i) : D.zone H v :=
  (P.rest_reached i v hv).zone

theorem rest_high (i : Fin P.front.k) (v : T.V) (hv : v ∈ P.rest i) : D.b < (T.pos v).re :=
  (P.rest_reached i v hv).1

theorem expanded_zone (i : Fin P.front.k) (v : T.V) (hv : v ∈ P.expanded i) : D.zone H v :=
  hv.elim (P.zone i v) (P.rest_zone i v)

theorem color (i : Fin P.front.k) (v : T.V) (hv : v ∈ P.expanded i) : ω v = ω (P.front.site i) :=
  hv.elim (P.front.mono i v) (P.rest_color i v)

theorem rest_clear (i j : Fin P.front.k) (v : T.V) (hv : v ∈ P.rest i) : v ∉ P.front.tree j := by
  by_cases h : i = j
  · subst j
    exact P.unoccupied i v hv
  · exact fun ht => Set.disjoint_left.mp (P.disjoint i j h) (Or.inr hv) (Or.inl ht)

theorem rest_disjoint (i j : Fin P.front.k) (hij : i ≠ j) :
    (P.rest i).Disjoint (P.rest j) :=
  fun _ hi hj => Set.disjoint_left.mp (P.disjoint i j hij) (Or.inr hi) (Or.inr hj)

theorem face (i : Fin P.front.k) : normal 0 (P.endpoint i) = D.M := by
  simp [normal, P.hit_re]

theorem height (i : Fin P.front.k) : rad η D.M (1/8) / 2 < (P.endpoint i).im := by
  linarith [(P.hit_margin i).1, D.bottom, D.pos]

theorem hit_wall (hη : 0 ≤ η) (i : Fin P.front.k) : D.wall (P.endpoint i) := by
  have hr : 0 ≤ rad η D.M (1/8) := mul_nonneg (Real.rpow_nonneg hη _) D.pos.le
  obtain ⟨lo, hi⟩ := P.hit_margin i
  constructor <;> linarith

theorem boundary (hη : 0 ≤ η) (i : Fin P.front.k) : box (P.endpoint i) = D.M := by
  refine (box_eq_re ?_ (P.hit_wall hη i)).trans (P.hit_re i)
  have h := D.deep
  unfold outer at h
  linarith [P.hit_re i, D.shift.1, T.dMax_pos]

theorem spaced_im (i j : Fin P.front.k) (hij : i ≠ j) :
    rad η D.M (1/2) < |(P.endpoint i).im - (P.endpoint j).im| := by
  have h := (P.spaced i j hij).trans_le (Complex.norm_le_abs_re_add_abs_im _)
  simpa only [Complex.sub_re, P.hit_re, sub_self, abs_zero, zero_add, Complex.sub_im] using h

end Launch

private theorem across_tail {x : T.V} {r : List T.V} {z : ℂ}
    (ha : Across T 0 η D.M z (x :: r)) (hgap : 0 ≤ η*D.M)
    {v : T.V} (hv : v ∈ r) : D.M < (T.pos v).re := by
  obtain ⟨hl, _, last, _, middle⟩ := ha
  have above (i : ℕ) (hi : 0 < i) (hi' : i < (x :: r).length) :
      D.M < normal 0 (T.pos (x :: r)[i]) := by
    by_cases h : i + 1 < (x :: r).length
    · exact (middle i hi h).1
    rw [show (x :: r)[i] = (x :: r)[(x :: r).length - 1] by congr 1; omega]
    exact (le_add_of_nonneg_right hgap).trans_lt last
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have h := above (i+1) (by omega) (by simpa using hi)
  change D.M < normal 0 (T.pos r[i]) at h
  simpa [normal] using h

private theorem across_start {x : T.V} {r : List T.V} {z : ℂ}
    (ha : Across T 0 η D.M z (x :: r)) (hw : IsVertexWalk T.G (x :: r))
    (hgap : 0 ≤ η*D.M) : D.M - T.dMax < (T.pos x).re ∧ (T.pos x).re ≤ D.M := by
  cases r with
  | nil => obtain ⟨hl, _⟩ := ha; simp at hl
  | cons y r =>
    have h := across_tail ha hgap (v := y) List.mem_cons_self
    have e : T.G.Adj x y := hw 0 (by simp)
    obtain ⟨_, h₀, _⟩ := ha
    exact ⟨by linarith [step e.symm], by simpa [normal] using h₀⟩

namespace Launch

variable (P : Launch D η H ω)

theorem rest_above (hgap : 0 ≤ η*D.M) (i : Fin P.front.k) (v : T.V) (hv : v ∈ P.rest i) :
    D.M < (T.pos v).re :=
  across_tail (P.across i) hgap hv

theorem site_level (hgap : 0 ≤ η*D.M) (i : Fin P.front.k) :
    D.M - T.dMax < (T.pos (P.front.site i)).re ∧ (T.pos (P.front.site i)).re ≤ D.M :=
  across_start (P.across i) (P.walk i) hgap

end Launch

namespace GateTrees

variable {K : D.Catalogue} {k : ℕ} {run : History K.n k}
  {E : GateTrees K ω η run} {i : Fin k} {v : T.V}

structure Anchor (E : GateTrees K ω η run) (i : Fin k) where
  pre : List T.V
  site : T.V
  rest : List T.V
  split : (E.gate i).q.support = pre ++ site :: rest
  across : Across T 0 η D.M (E.endpoint i) (site :: rest)
  ball : ∀ v ∈ site :: rest, ‖T.pos v - E.endpoint i‖ < rad η D.M (3/4)
  edge : ∃ hl : 2 ≤ (site :: rest).length,
    E.endpoint i ∈ closedSeg (T.pos (site :: rest)[0]) (T.pos (site :: rest)[1])

theorem anchors (E : GateTrees K ω η run) : Nonempty (∀ i, Anchor E i) := by
  classical
  suffices h : ∀ i, Nonempty (Anchor E i) from ⟨fun i => Classical.choice (h i)⟩
  intro i
  obtain ⟨w,⟨p,hp⟩,ha,hb,he⟩ := (E.actual i).suffix
  cases w with
  | nil => obtain ⟨hl,_⟩ := he; simp at hl
  | cons v l => exact ⟨⟨p,v,l,hp.symm,ha,hb,he⟩⟩

private theorem link_on {l : List T.V} (hw : IsVertexWalk T.G l) {u v : T.V}
    (hu : u ∈ l) (hv : v ∈ l) :
    ∃ w : T.G.Walk u v, ∀ z ∈ w.support, z ∈ l := by
  obtain ⟨p,hp⟩ := walk_of_isVertexWalk l (List.ne_nil_of_mem hu) hw
  have hu' : u ∈ p.support := hp.symm ▸ hu
  have hv' : v ∈ p.support := hp.symm ▸ hv
  refine ⟨(p.takeUntil u hu').reverse.append (p.takeUntil v hv'),fun z hz => ?_⟩
  rw [← hp]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h|h
  · rw [SimpleGraph.Walk.support_reverse,List.mem_reverse] at h
    exact p.support_takeUntil_subset_support hu' h
  · exact p.support_takeUntil_subset_support hv' h

namespace Anchor

variable (A : Anchor E i)

def tree : Set T.V := {v | v ∈ K.family.path (run i).1 ∨ v ∈ A.pre ++ [A.site]}

theorem tip : A.site ∈ A.tree := Or.inr List.mem_concat_self

theorem stem : A.pre ++ [A.site] <+: (E.gate i).q.support :=
  ⟨A.rest,by simp [A.split]⟩

theorem suffix : A.site :: A.rest <:+ (E.gate i).q.support := ⟨A.pre,A.split.symm⟩

theorem sub : A.tree ⊆ E.node i :=
  fun _ hv => Or.imp_right (fun h => A.stem.subset h) hv

theorem rest_mem (hv : v ∈ A.rest) : v ∈ E.node i :=
  E.gate_mem i (A.suffix.subset (List.mem_cons_of_mem _ hv))

theorem unoccupied (hv : v ∈ A.rest) : v ∉ A.tree := by
  rintro (h|h)
  · exact E.clear i i (A.suffix.subset (List.mem_cons_of_mem _ hv)) h
  · have hnd := (E.gate i).simple.support_nodup
    rw [A.split, ← List.singleton_append, ← List.append_assoc] at hnd
    exact hnd.disjoint h hv

theorem simple : (A.site :: A.rest).Nodup :=
  (E.gate i).simple.support_nodup.sublist A.suffix.sublist

theorem walk : IsVertexWalk T.G (A.site :: A.rest) := by
  have hw : (E.gate i).q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
  exact fun a ha => (hw.suffix A.suffix).getElem a ha

theorem high (hgap : 0 ≤ η*D.M) (hv : v ∈ A.site :: A.rest) : D.b < (T.pos v).re := by
  unfold b outer
  rcases List.mem_cons.mp hv with rfl | h
  · linarith [(across_start A.across A.walk hgap).1, D.shift.1, T.dMax_pos]
  · linarith [across_tail A.across hgap h, D.shift.1, T.dMax_pos]

/-- Restoring the reserved tail recovers exactly the original gate node. -/
theorem expanded_eq : A.tree ∪ {v | v ∈ A.rest} = E.node i := by
  ext v
  rw [E.mem_node, A.split]
  simp [tree, or_assoc]

theorem link (hv : v ∈ A.tree) :
    ∃ w : T.G.Walk v A.site, ∀ z ∈ w.support, z ∈ A.tree := by
  classical
  have hw : (E.gate i).q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
  have path : IsVertexWalk T.G (A.pre ++ [A.site]) := fun a ha => (hw.prefix A.stem).getElem a ha
  rcases hv with h|h
  · have hc := K.drawing.proper (run i).1
    obtain ⟨p,hp⟩ := link_on (l := K.family.path (run i).1)
      (fun a ha => (hc.walk a ha).1) h (E.gate i).contact
    have hd : (E.gate i).d ∈ A.pre ++ [A.site] := by
      have hs : (E.gate i).q.support.head? = some (E.gate i).d := by
        rw [List.head?_eq_some_head (E.gate i).q.support_ne_nil,(E.gate i).q.head_support]
      rw [A.split] at hs
      apply List.mem_of_mem_head?
      cases e : A.pre <;> rw [e] at hs <;> exact hs
    obtain ⟨q,hq⟩ := link_on path hd List.mem_concat_self
    refine ⟨p.append (.cons (E.gate i).attach q),fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h'|h'
    · exact Or.inl (hp z h')
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at h'
    rcases h' with rfl|h'
    · exact Or.inl (E.gate i).contact
    · exact Or.inr (hq _ h')
  · obtain ⟨q,hq⟩ := link_on path h List.mem_concat_self
    exact ⟨q,fun z hz => Or.inr (hq z hz)⟩

end Anchor

theorem targets (A : ∀ i, E.Anchor i) :
    Assign.Targets T.G (fun i => (A i).tree) (fun i => (A i).site) :=
  ⟨fun {i j} h => (E.disjoint i j h).mono (A i).sub (A j).sub,
    fun i => (A i).tip, fun i _ hv => (A i).link hv⟩

theorem zone (E : GateTrees K ω η run) (hH : D.M + η*D.M + T.dMax ≤ H)
    (i : Fin k) (v : T.V) (hv : v ∈ E.node i) : D.zone H v :=
  ⟨(E.domain i v hv).1, (E.re_bound i v hv).trans hH, E.wall i v hv⟩

theorem Anchor.reached (A : Anchor E i) (hgap : 0 ≤ η*D.M) (hH : D.M + η*D.M + T.dMax ≤ H)
    (hv : v ∈ A.site :: A.rest) : D.reached H v :=
  ⟨A.high hgap hv, (E.zone hH i v (E.gate_mem i (A.suffix.subset hv))).2⟩

variable (A : ∀ i, E.Anchor i) (hr : K.family.Run ω run)
  (stop : ∀ i, K.family.Monochrome ω i → ∃ x ∈ K.family.path i, x ∈ K.family.total run)

/-- Truncate only the gate branches. Each entire selected crossing remains
available for the contact count of the stopped run. -/
def toFront : Front T.G ω where
  D := D.domain
  n := K.n
  F := K.family
  drawing := K.drawing
  shield := K.shield
  k := k
  f := run
  run := hr
  halt := stop
  tree := fun i => (A i).tree
  site := fun i => (A i).site
  contains := fun _ _ h => Or.inl h
  targets := targets A
  mono := fun i v hv => (E.color i v ((A i).sub hv)).trans
    (E.color i _ ((A i).sub (A i).tip)).symm

/-- The two pieces use the same split of each gate support. Thus all
estimates on the full node are retained on the expanded target. -/
def toLaunch (hgap : 0 ≤ η*D.M) (hH : D.M + η*D.M + T.dMax ≤ H) : Launch D η H ω where
  front := toFront A hr stop
  domain := rfl
  zone := fun i v hv => E.zone hH i v ((A i).sub hv)
  reached := fun i => (A i).reached hgap hH List.mem_cons_self
  rest := fun i => (A i).rest
  endpoint := E.endpoint
  hit_re := E.hit_re
  spaced := E.spaced
  hit_margin := E.hit_margin
  across := fun i => (A i).across
  ball := fun i => (A i).ball
  edge := fun i => (A i).edge
  rest_reached := fun i _ hv => (A i).reached hgap hH (List.mem_cons_of_mem _ hv)
  rest_color := fun i v hv => (E.color i v ((A i).rest_mem hv)).trans
    (E.color i _ ((A i).sub (A i).tip)).symm
  simple := fun i => (A i).simple
  walk := fun i => (A i).walk
  unoccupied := fun i _ hv => (A i).unoccupied hv
  disjoint := by
    intro i j hij
    change Disjoint ((A i).tree ∪ {v | v ∈ (A i).rest}) ((A j).tree ∪ {v | v ∈ (A j).rest})
    rw [(A i).expanded_eq, (A j).expanded_eq]
    exact E.disjoint i j hij
  cap := fun i v hv => E.cap_re i v ((A i).expanded_eq ▸ hv)
  bound := fun i v hv => E.re_bound i v ((A i).expanded_eq ▸ hv)

theorem toLaunch_expanded (hgap : 0 ≤ η*D.M) (hH : D.M + η*D.M + T.dMax ≤ H) (i : Fin k) :
    (toLaunch A hr stop hgap hH).expanded i = E.node i :=
  (A i).expanded_eq

variable {s L : ℝ} {l : ℕ}

theorem launch (E : GateTrees K ω η run) (sc : Scales s L η D.M l)
    (hH : D.M + η*D.M + T.dMax ≤ H) (hr : K.family.Run ω run)
    (stop : ∀ i, K.family.Monochrome ω i → ∃ x ∈ K.family.path i, x ∈ K.family.total run) :
    Nonempty (Launch D η H ω) := by
  obtain ⟨A⟩ := E.anchors
  exact ⟨toLaunch A hr stop (mul_pos sc.pos sc.M_pos).le hH⟩

variable {p : unitInterval} {profile : ℝ → ℝ}

/-- If the mesh estimate is available, the separated endpoints occur
in increasing height along the run, with no reindexing. -/
theorem launch_ordered (E : GateTrees K ω η run) (sc : Scales s L η D.M l)
    (hR : HasUniformEuclideanRSW T p s L profile)
    (hH : D.M + η*D.M + T.dMax ≤ H) (hr : K.family.Run ω run)
    (stop : ∀ i, K.family.Monochrome ω i → ∃ x ∈ K.family.path i, x ∈ K.family.total run) :
    ∃ P : Launch D η H ω, P.front.k = k ∧
      ∀ i j, i < j → (P.endpoint i).im + rad η D.M (1/2) < (P.endpoint j).im := by
  obtain ⟨A⟩ := E.anchors
  exact ⟨toLaunch A hr stop (mul_pos sc.pos sc.M_pos).le hH, rfl,
    fun _ _ hij => E.spaced_of_lt sc hR hr hij⟩

end GateTrees

/-- A stopped run with guarded records and the required clearances
supplies the complete launch on this strip. -/
theorem Catalogue.guarded_launch {s L : ℝ} {l k : ℕ} {p : unitInterval} {profile : ℝ → ℝ}
    (K : D.Catalogue) {run : History K.n k}
    (sc : Scales s L η D.M l) (hR : HasUniformEuclideanRSW T p s L profile)
    (gap : 20 * rad η D.M (1/16) ≤ D.b - D.a) (hH : D.M + η*D.M + T.dMax ≤ H)
    (hr : K.family.Run ω run)
    (stop : ∀ i, K.family.Monochrome ω i → ∃ x ∈ K.family.path i, x ∈ K.family.total run)
    (ht : ∀ i, D.c + rad η D.M (1/8) ≤ (T.pos (K.family.tip (run i).1)).im ∧
      (T.pos (K.family.tip (run i).1)).im ≤ D.d - rad η D.M (1/8))
    (hg : ∀ i, ω ∈ (record T K.family run i).guarded η D.M) :
    Nonempty (Launch D η H ω) := by
  obtain ⟨E⟩ := K.guarded_trees sc hR gap hr ht hg
  exact E.launch sc hH hr stop

end PercolationRSW.ArmSweep.Flat.Strip
