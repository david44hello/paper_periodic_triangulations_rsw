-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RayContact

@[expose] public section

/-!
# Arms with guards at their prescribed landings

Retain connected sets of the required colors, including terminal guards.
The free part of an arm may wander inside the annulus. Only the two end
bands are confined to specified disjoint sectors. This information suffices
both for circular separation and for joining two annuli.
-/

namespace PercolationRSW.Annular

open RadialArm PeriodicTriangulation

noncomputable section

variable {T : PeriodicTriangulation} {ω σ : T.V → Bool} {S V : Set T.V}
  {x : ℂ} {r R a b δ : ℝ} {H : Set ℂ} {j : ℕ} {c : Bool}
  {word : Fin j → Bool} {I J : Fin j → AngleArc} {angle : ℂ → ℝ}

def Linked (T : PeriodicTriangulation) (S : Set T.V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ w : T.G.Walk u v, ∀ z ∈ w.support, z ∈ S

theorem Linked.list {l : List T.V} (h : IsVertexWalk T.G l) :
    Linked T {v | v ∈ l} := by
  classical
  intro u hu v hv
  obtain ⟨w, hw⟩ := link_of_list (ω := fun z => decide (z ∈ l)) (c := true)
    h (fun z hz => by simp [hz]) hu hv
  exact ⟨w, fun z hz => of_decide_eq_true (hw z hz)⟩

theorem Linked.union (h : Linked T S) (g : Linked T V) (hsv : ∃ z ∈ S, z ∈ V) :
    Linked T (S ∪ V) := by
  obtain ⟨z, hz, hz'⟩ := hsv
  have fromZ (v) (hv : v ∈ S ∪ V) : ∃ w : T.G.Walk z v, ∀ y ∈ w.support, y ∈ S ∪ V := by
    rcases hv with hv | hv
    · obtain ⟨w, hw⟩ := h z hz v hv
      exact ⟨w, fun y hy => Or.inl (hw y hy)⟩
    · obtain ⟨w, hw⟩ := g z hz' v hv
      exact ⟨w, fun y hy => Or.inr (hw y hy)⟩
  intro u hu v hv
  obtain ⟨p, hp⟩ := fromZ u hu
  obtain ⟨q, hq⟩ := fromZ v hv
  refine ⟨p.reverse.append q, ?_⟩
  intro y hy
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hy with hy | hy
  · exact hp y (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hy)
  · exact hq y hy

/-- Sets of vertices are used here so that splicing never needs a prescribed
choice of a simple path inside a connected set. -/
structure CrossingSet (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ)
    (x : ℂ) (c : Bool) (r R : ℝ) (S : Set T.V) : Prop where
  linked : Linked T S
  color : ∀ v ∈ S, ω v = c
  inside : ∀ v ∈ S, T.pos v ∈ H
  near : ∃ v ∈ S, ‖T.pos v - x‖ < r
  far : ∃ v ∈ S, R ≤ ‖T.pos v - x‖

theorem CrossingSet.path (h : CrossingSet T ω H x c r R S) (hrR : r ≤ R) :
    ∃ l, IsArmIn T H c x r R ω l ∧ (∀ v ∈ l, v ∈ S) ∧
      (∀ v ∈ l.head?, ‖T.pos v - x‖ < r) ∧ (∀ v ∈ l.getLast?, R ≤ ‖T.pos v - x‖) := by
  obtain ⟨u, hu, hu'⟩ := h.near
  obtain ⟨v, hv, hv'⟩ := h.far
  obtain ⟨w, hw⟩ := h.linked u hu v hv
  have hc : ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ T.pos '' S :=
    fun z hz => ⟨h.color z (hw z hz), z, hw z hz, rfl⟩
  obtain ⟨l, ⟨n, hn, hl, hg, hi, hs, he⟩, hf, ht⟩ := RadialArm.of_walk w hrR hc hu' hv'
  have hm : ∀ z ∈ l, z ∈ S := by
    intro z hz
    obtain ⟨y, hy, heq⟩ := (hg z hz).2
    exact T.pos_injective heq ▸ hy
  exact ⟨l, ⟨n, hn, hl, fun z hz => ⟨(hg z hz).1, h.inside z (hm z hz)⟩, hi, hs, he⟩,
    hm, hf, ht⟩

theorem CrossingSet.append (h : CrossingSet T ω H x c r a S)
    (g : CrossingSet T ω H x c b R V) (hsv : ∃ z ∈ S, z ∈ V) :
    CrossingSet T ω H x c r R (S ∪ V) :=
  ⟨h.linked.union g.linked hsv, fun z hz => hz.elim (h.color z) (g.color z),
    fun z hz => hz.elim (h.inside z) (g.inside z),
    h.near.imp (fun _ hv => ⟨Or.inl hv.1, hv.2⟩),
    g.far.imp (fun _ hv => ⟨Or.inr hv.1, hv.2⟩)⟩

/-- A sector and its axis for each arm. -/
structure Ends (j : ℕ) where
  area : Fin j → Set ℂ
  axis : Fin j → ℝ

def Ends.inArcs (U : Ends j) (angle : ℂ → ℝ) (I : Fin j → AngleArc) : Prop :=
  ∀ i z, z ∈ U.area i → (I i).lo ≤ angle z ∧ angle z ≤ (I i).hi

variable {U W : Ends j} {L : Fin j → Set T.V}

def band (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) : Finset T.V :=
  T.annulusVertsFinset x (r/2) (2*R)

theorem mem_band {v : T.V} (hv : v ∈ band T x r R) :
    r/2 ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < 2*R :=
  (Finset.mem_filter.mp hv).2

structure Bundle (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ) (x : ℂ)
    (word : Fin j → Bool) (U W : Ends j) (δ r R : ℝ) (L : Fin j → Set T.V) : Prop where
  cross : ∀ i, CrossingSet T ω H x (word i) r R (L i)
  disjoint : Pairwise fun i k => Disjoint (L i) (L k)
  support : ∀ i v, v ∈ L i → v ∈ band T x r R
  first : ∀ i v, v ∈ L i → ‖T.pos v - x‖ ≤ 3*r/2 → T.pos v ∈ U.area i
  last : ∀ i v, v ∈ L i → 2*R/3 ≤ ‖T.pos v - x‖ → T.pos v ∈ W.area i
  inner : ∀ i, Guard T (L i) (U.axis i) x δ r
  outer : ∀ i, Guard T (L i) (W.axis i) x δ R

def guarded (T : PeriodicTriangulation) (H : Set ℂ) (x : ℂ) (word : Fin j → Bool)
    (U W : Ends j) (δ r R : ℝ) : Event T :=
  {ω | ∃ L, Bundle T ω H x word U W δ r R L}

theorem Bundle.transfer (h : Bundle T ω H x word U W δ r R L)
    (he : ∀ i v, v ∈ L i → σ v = word i) : Bundle T σ H x word U W δ r R L :=
  { h with cross := fun i => { h.cross i with color := he i } }

theorem guarded_dep : DependsOnFinset (guarded T H x word U W δ r R) (band T x r R) := by
  intro ω σ he
  constructor
  · rintro ⟨L, h⟩
    exact ⟨L, h.transfer (fun i v hv => (he _ (h.support i v hv)).symm.trans
      ((h.cross i).color v hv))⟩
  · rintro ⟨L, h⟩
    exact ⟨L, h.transfer (fun i v hv => (he _ (h.support i v hv)).trans
      ((h.cross i).color v hv))⟩

theorem landed_of_sets (hrR : r ≤ R) (h : ∀ i, CrossingSet T ω H x (word i) r R (L i))
    (hd : Pairwise fun i k => Disjoint (L i) (L k))
    (hi : ∀ i v, v ∈ L i → ‖T.pos v - x‖ < r → T.pos v ∈ U.area i)
    (ho : ∀ i v, v ∈ L i → R ≤ ‖T.pos v - x‖ → T.pos v ∈ W.area i)
    (hI : U.inArcs angle I) (hJ : W.inArcs angle J) :
    ω ∈ landed T H angle x r R word I J := by
  choose l hl hm hf ht using fun i => (h i).path hrR
  exact ⟨l, hl, fun i k hik v hv hv' => Set.disjoint_left.mp (hd hik) (hm i v hv) (hm k v hv'),
    fun i v hv => hI i _ (hi i v (hm i _ (List.mem_of_mem_head? hv)) (hf i v hv)),
    fun i v hv => hJ i _ (ho i v (hm i _ (List.mem_of_mem_getLast? hv)) (ht i v hv))⟩

theorem guarded_landed (hr : 0 < r) (hR : r ≤ R) (hI : U.inArcs angle I)
    (hJ : W.inArcs angle J) :
    guarded T H x word U W δ r R ⊆ landed T H angle x r R word I J := by
  rintro ω ⟨L, h⟩
  exact landed_of_sets hR h.cross h.disjoint
    (fun i v hv ht => h.first i v hv (by linarith))
    (fun i v hv ht => h.last i v hv (by linarith)) hI hJ

end

end PercolationRSW.Annular
