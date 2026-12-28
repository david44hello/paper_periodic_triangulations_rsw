-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CutSwitch
public import PercolationRSW.SwitchProbability

@[expose] public section

/-!
# Recovering the central interval after loop erasure

Keep the order of the three pieces of the horizontal path, even when some
are shortened by loop erasure. The switch must be on the middle piece if
both probes hit away from the two flanks. Every site on that piece has a
route to the southern target by the bottom exploration.
-/

namespace PercolationRSW.FiveQuad.Aim

open SimpleGraph FiveArmSwitch SwitchConstruction SwitchProbability Garban.Grid.QuadDisk
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {R : ℝ} {ω : T.V → Bool} {v w a b : T.V}
  {X : Set ℂ} {H : Line T R ω} {M : Basin T} {i : M.Index}
  {L F B : Set T.V}

local notation "D" => domain T R
local notation "I" => ends T R

private theorem before_prefix {l : List T.V} (hl : l <+: H.path.support)
    (hv : v ∈ H.trace) (h : v ∈ l) : (H.path.takeUntil v hv).support <+: l := by
  have h' := H.path.support_takeUntil_prefix_support hv
  rcases List.prefix_or_prefix_of_prefix h' hl with hs | hs
  · exact hs
  have hle : (H.path.takeUntil v hv).support.length ≤ l.length := by
    have hm : v ∈ H.path.support := hv
    rw [Walk.length_support, Walk.length_takeUntil H.path hm]
    obtain ⟨k,hk⟩ := hl
    rw [← hk, List.idxOf_append_of_mem h]
    exact List.idxOf_lt_length_of_mem h
  exact (hs.eq_of_length_le hle).symm ▸ List.prefix_refl _

structure Joined (M : Basin T) (i : M.Index) (H : Line T R ω) (L F : Set T.V) : Prop where
  pieces : ∃ l k p : List T.V, H.path.support = l ++ k ++ p ∧
    (∀ z ∈ l, z ∈ L) ∧ (∀ z ∈ k, z ∈ (M.path i).support) ∧ (∀ z ∈ p, z ∈ F)

theorem Joined.cover (h : Joined M i H L F) (hv : v ∈ H.trace) :
    v ∈ L ∨ v ∈ (M.path i).support ∨ v ∈ F := by
  obtain ⟨l,k,p,he,hl,hk,hp⟩ := h.pieces
  change v ∈ H.path.support at hv
  rw [he, List.mem_append, List.mem_append] at hv
  exact hv.elim (fun h => h.elim (fun h => Or.inl (hl v h)) (fun h => Or.inr (Or.inl (hk v h))))
    (fun h => Or.inr (Or.inr (hp v h)))

theorem Joined.prefix (h : Joined M i H L F) (ha : a ∈ H.trace) (hf : a ∉ F) :
    ∃ l k : List T.V, l <+: H.path.support ∧ (H.path.takeUntil a ha).support <+: l ++ k ∧
      (∀ z ∈ l, z ∈ L) ∧ (∀ z ∈ k, z ∈ (M.path i).support) := by
  obtain ⟨l,k,p,he,hl,hk,hp⟩ := h.pieces
  have hm : a ∈ H.path.support := ha
  rw [he,List.mem_append] at hm
  have hlk : l ++ k <+: H.path.support := ⟨p,he.symm⟩
  exact ⟨l,k,(List.prefix_append l k).trans hlk,
    before_prefix hlk ha (hm.resolve_right (fun h => hf (hp a h))), hl,hk⟩

theorem Joined.middle (h : Joined M i H L F) (ha : a ∈ H.trace)
    (hf : a ∉ F) (hl : b ∉ L) (hv : v ∈ H.trace)
    (hb : b ∈ before H v hv) (hw : v ∈ before H a ha) :
    v ∈ (M.path i).support := by
  obtain ⟨l,k,hpre,hpre',hx,hy⟩ := h.prefix ha hf
  rcases List.mem_append.mp (hpre'.subset hw) with h | h
  · exact (hl (hx b ((before_prefix hpre hv h).subset hb))).elim
  · exact hy _ h

theorem Joined.clean (h : Joined M i H L F) (ha : a ∈ H.trace) (hf : a ∉ F)
    (hl : Disjoint L (low T R))
    (hm : ∀ z ∈ (M.path i).support, z ∉ low T R) : ∀ z ∈ before H a ha, z ∉ low T R := by
  obtain ⟨l,k,_,hpre,hx,hy⟩ := h.prefix ha hf
  intro z hz
  rcases List.mem_append.mp (hpre.subset hz) with h | h
  · exact Set.disjoint_left.mp hl (hx z h)
  · exact hm _ (hy z h)

theorem join_line (hi : ω ∈ (M.record i).event)
    (hin : ∀ z ∈ M.P.disk.vertices, z ∈ (D).vertices)
    (west : Reaches D ω true L (I 3) (M.P.B M.h))
    (east : Reaches D ω true F (I 0) (M.P.B 0)) :
    ∃ H : Line T R ω, Joined M i H L F := by
  obtain ⟨x,hx,p,hp⟩ := west
  obtain ⟨y,hy,q,hq⟩ := east
  let t := (M.path i).reverse.mapLe (show M.P.disk.graph ≤ (D).graph from M.P.disk.primal)
  let w := (p.reverse.append t).append q
  have span : ∀ z ∈ w.support, z ∈ (D).vertices ∧ ω z = true := by
    intro z hz
    simp only [w,t,Walk.mem_support_append_iff, Walk.support_mapLe_eq_support,
      Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with (hz | hz) | hz
    · exact ⟨(hp _ hz).1, (hp _ hz).2.2⟩
    · obtain ⟨hd,hc,_⟩ := M.path_spec hi _ hz
      exact ⟨hin _ hd, hc⟩
    · exact ⟨(hq _ hz).1, (hq _ hz).2.2⟩
  let H : Line T R ω := ⟨x,y,hx,hy,w.bypass,w.bypass_isPath,
    fun z hz => span z (w.support_bypass_subset_support hz)⟩
  have sub := w.support_bypass_sublist_support
  simp only [w, Walk.support_append] at sub
  obtain ⟨l',r,he,hl',hr⟩ := List.sublist_append_iff.mp sub
  obtain ⟨l,k,hl,hs,hk⟩ := List.sublist_append_iff.mp hl'
  refine ⟨H, ⟨l,k,r,he.trans (by rw [hl]), ?_, ?_, ?_⟩⟩
  · intro z hz
    exact (hp z (by simpa using hs.subset hz)).2.1
  · intro z hz
    have hm := List.mem_of_mem_tail (hk.subset hz)
    simpa only [t,Walk.support_mapLe_eq_support,Walk.support_reverse,List.mem_reverse] using hm
  · exact fun z hz => (hq z (List.mem_of_mem_tail (hr.subset hz))).2.1

/-- The two probes hit the central piece. Their incident vertices need
not be distinct and no order relation between them is assumed. -/
theorem Joined.switch (h : Joined M i H L F)
    (hR : 100*T.dMax ≤ R) (hi : ω ∈ (M.record i).event)
    (white : M.White ω) (hin : ∀ z ∈ M.P.disk.vertices, z ∈ (D).vertices)
    (loc : ∀ z ∈ M.P.disk.vertices, T.pos z ∈ X ∧ ‖T.pos z‖ ≤ R)
    (south : ∃ z ∈ M.bottom, Reaches D ω false Set.univ (I 4) z)
    (clean : Disjoint L (low T R))
    (ha : a ∈ H.trace) (hb : b ∈ H.trace)
    (hf : a ∉ F) (hl : b ∉ L) (hb' : b ∉ F)
    (east : Contact D ω true (H.trace ∪ low T R)ᶜ (target T R 1) a)
    (north : Contact D ω false Set.univ (I 2) b) :
    ω ∈ switchIn D I true X := by
  have out := (M.middle white).outlet («D» := domain T R) M.P.disk.primal
    (fun z hz _ => ⟨hin z hz, trivial⟩) south
  have mid (z) (hz : z ∈ (M.path i).support) :
      T.pos z ∈ X ∧ ‖T.pos z‖ ≤ R ∧ Contact D ω false Set.univ (I 4) z := by
    obtain ⟨hd,_,hc⟩ := M.path_spec hi z hz
    exact ⟨(loc z hd).1,(loc z hd).2,out.join hc⟩
  have free (z) (hz : z ∈ (M.path i).support) : z ∉ low T R := by
    intro he
    obtain ⟨_,u,hu,e⟩ := Finset.mem_filter.mp he.1
    have hw : 2*R < (T.pos u).re := hu
    linarith [(Complex.re_le_norm _).trans (mid z hz).2.1, (edge_x (Or.inr e)).1,T.dMax_pos]
  have south' : Contact D ω false Set.univ (I 4) b := by
    rcases h.cover hb with h' | h' | h'
    · exact (hl h').elim
    · exact (mid b h').2.2
    · exact (hb' h').elim
  have t := tests_of_contacts ha hb (h.clean ha hf clean free) east north south'
  exact t.switch hR (fun v hv hp hq => mid v (h.middle ha hf hl hv hp hq))

end

end PercolationRSW.FiveQuad.Aim
