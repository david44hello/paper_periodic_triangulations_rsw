-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepTree
public import PercolationRSW.SweepCut

@[expose] public section

/-!
# Reserving the terminal crossing of a gate

Stop a target tree at the first vertex of its actual final box crossing.
This vertex and the entire reserved tail lie beyond the buffered level.
The rest of the tree is still connected and still contains the whole
chosen crossing. Consequently, a route to this vertex can be extended
along the reserved tail without changing its initial segment.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Square.GateTrees

open GuardAnnuli ScreenGates PeriodicTriangulation

variable {T : PeriodicTriangulation} {N ε η : ℝ}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}
  {K : Catalogue T hn he} {k : ℕ} {ω : T.V → Bool} {run : History K.n k}
  {E : GateTrees K ω η run} {i : Fin k} {v : T.V}

structure Anchor (E : GateTrees K ω η run) (i : Fin k) where
  pre : List T.V
  site : T.V
  rest : List T.V
  split : (E.gate i).q.support = pre ++ site :: rest
  across : Across T (E.angle i) η (2*N) (E.endpoint i) (site :: rest)
  ball : ∀ v ∈ site :: rest, ‖T.pos v - E.endpoint i‖ < rad η (2*N) (3/4)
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

theorem high (hgap : 0 ≤ η*(2*N)) (hv : v ∈ A.site :: A.rest) : hi T N ε < box (T.pos v) := by
  obtain ⟨hl,hz⟩ := A.edge
  let w := A.site :: A.rest
  have h₀ : 2*N ≤ box (T.pos w[0]) + T.dMax := by
    have h := box_le (E.endpoint i) (T.pos w[0])
    rw [(E.actual i).boundary] at h
    have hw : (E.gate i).q.support.IsChain T.G.Adj := by
      rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
    have e : T.G.Adj w[0] w[1] := (hw.suffix A.suffix).getElem 0 (by omega)
    have hd := (Annular.edge_near e hz).1
    rw [norm_sub_rev] at hd
    exact h.trans (by dsimp only [w] at *; linarith)
  have bd : 2*N ≤ box (T.pos v) + T.dMax := by
    obtain ⟨a,ha,eq⟩ := List.getElem_of_mem (show v ∈ w from hv)
    rw [← eq]
    by_cases h : a = 0
    · subst a; exact h₀
    have hc : Across T (E.angle i) η (2*N) (E.endpoint i) w := A.across
    obtain ⟨_,_,last,_,middle⟩ := hc
    have hn' : 2*N < normal (E.angle i) (T.pos w[a]) := by
      by_cases h' : a+1 < w.length
      · exact (middle a (by omega) h').1
      have heq : w[a] = w[w.length-1] := by congr 1; omega
      rw [heq]
      linarith
    exact (hn'.le.trans ((E.patch i).frame.le _)).trans (le_add_of_nonneg_right T.dMax_pos.le)
  unfold hi
  linarith [T.dMax_pos,he.1]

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
end PercolationRSW.ArmSweep.Square.GateTrees
