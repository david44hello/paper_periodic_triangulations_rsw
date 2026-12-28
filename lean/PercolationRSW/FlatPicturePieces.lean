-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatPictureStubs

@[expose] public section

/-!
# Drawing the subdivision inside a flat rectangle
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Reroute PeriodicTriangulation
open Square (Split blend)
open Envelope.Subdivision (Site expand vertex_mem)
open Envelope (Candidate)
open scoped Classical

variable {T : PeriodicTriangulation} {D : Strip T} {z : ℂ}

/-- Restrict the graph to the finite support before subdivision. -/
abbrev board (D : Strip T) :=
  Envelope.Subdivision.board (Envelope.Belt.restrict (Envelope.Belt.rect D.domain) D.live)

private lemma midpoint_edge {V : Type} {G : SimpleGraph V} {l : List V} {e : Sym2 V}
    (hc : l.IsChain G.Adj) (hm : Sum.inr e ∈ expand l) :
    ∃ a ∈ l, ∃ b ∈ l, G.Adj a b ∧ e = s(a,b) := by
  induction l using expand.induct with
  | case1 => contradiction
  | case2 => simp [expand] at hm
  | case3 a b l ih =>
    simp only [expand,List.mem_cons,Sum.inr_ne_inl,Sum.inr.injEq,false_or] at hm
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp hc
    rcases hm with h | h
    · exact ⟨a,by simp,b,by simp,ha,h⟩
    obtain ⟨u,hu,v,hv,hadj,he⟩ := ih hc h
    exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,hadj,he⟩


private lemma open_image (x y : ℂ) :
    openSeg x y = blend x y '' Set.Ioo (0 : ℝ) 1 := by
  ext z
  exact ⟨fun ⟨t,a,b,e⟩ => ⟨t,⟨a,b⟩,e.symm⟩,fun ⟨t,⟨a,b⟩,e⟩ => ⟨t,a,b,e.symm⟩⟩

private lemma open_conn (x y : ℂ) : IsPreconnected (openSeg x y) := by
  rw [open_image]
  exact isPreconnected_Ioo.image _ (by unfold blend; fun_prop)

private lemma open_union (x y p : ℂ) :
    IsPreconnected (closedSeg x p ∪ openSeg x y) := by
  have h : x ∈ closure (openSeg x y) := by
    rw [open_image]
    have hc : Continuous (blend x y) := by unfold blend; fun_prop
    have h₀ : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; simp
    apply mem_closure_iff.mpr
    intro U hu hx
    obtain ⟨t,ht,ht'⟩ := mem_closure_iff.mp h₀ _ (hu.preimage hc)
      (by simpa [blend] using hx)
    exact ⟨_,ht,t,ht',rfl⟩
  have hu := (open_conn x y).subset_closure (Set.subset_insert x _) (Set.insert_subset h subset_closure)
  have hv := (seg_connected x p).union x (first_mem _ _) (Set.mem_insert _ _) hu
  rwa [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left _ (first_mem _ _))] at hv

namespace Attachments

variable (P : Attachments D)
local notation "K" => D.live

def piece : Site K → Set ℂ
  | .inl u => closedSeg (T.pos u.val) (P.point u)
  | .inr e => {z | ∃ a b : K, e = s(a,b) ∧ D.graph.Adj a.val b.val ∧
      z ∈ openSeg (T.pos a.val) (T.pos b.val)}

theorem edge_eq {a b : K} (h : D.graph.Adj a.val b.val) :
    P.piece (.inr s(a,b)) = openSeg (T.pos a.val) (T.pos b.val) := by
  ext z
  constructor
  · rintro ⟨u,v,he,_,hz⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · rwa [open_rev]
  · exact fun hz => ⟨a,b,rfl,h,hz⟩

theorem inside (w : Site K) : P.piece w ⊆ D.area := by
  cases w with
  | inl v => exact fun _ hz => (P.stub v).stays hz
  | inr e =>
    rintro z ⟨a,b,_,ha,hz⟩
    obtain ⟨⟨c,d⟩,x,y⟩ := edge_inside ha (open_closed hz)
    exact ⟨x.le,y.le,c.le,d.le⟩

theorem disjoint {i j : Site K} (hi : z ∈ P.piece i)
    (hj : z ∈ P.piece j) : i = j := by
  cases i with
  | inl u =>
    have hu := u.property.2
    cases j with
    | inl v =>
      exact congrArg _ (Subtype.ext (Stub.unique (P.stub u) (P.stub v)
        hu v.property.2 hi hj))
    | inr e =>
      obtain ⟨a,b,_,ha,hz⟩ := hj
      exact ((P.stub u).avoids hu ha hi hz).elim
  | inr e =>
    obtain ⟨a,b,rfl,ha,hz⟩ := hi
    cases j with
    | inl u =>
      exact ((P.stub u).avoids u.property.2 ha hj hz).elim
    | inr d =>
      obtain ⟨c,f,rfl,hb,hw⟩ := hj
      have eq : s(a.val,b.val) = s(c.val,f.val) := by
        by_contra h
        exact Set.disjoint_left.mp (T.edges_planar ha.1 hb.1 h) hz hw
      apply congrArg Sum.inr
      rw [Sym2.eq_iff]
      exact (Sym2.eq_iff.mp eq).imp (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
        (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)

theorem connected (w : Site K) : IsPreconnected (P.piece w) := by
  cases w with
  | inl v => exact seg_connected _ _
  | inr e =>
    by_cases h : (P.piece (.inr e)).Nonempty
    · obtain ⟨z,a,b,rfl,ha,_⟩ := h
      rw [P.edge_eq ha]; exact open_conn _ _
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

private lemma adjacent {u : K} {e : Sym2 K} (hu : u ∈ e)
    (he' : e ∈ (D.graph.induce K).edgeSet) :
    (P.piece (.inl u)).Nonempty ∧ (P.piece (.inr e)).Nonempty ∧
    IsPreconnected (P.piece (.inl u) ∪ P.piece (.inr e)) := by
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hu
  have ha : D.graph.Adj u.val v.val := he'
  rw [P.edge_eq ha]
  exact ⟨⟨_,first_mem _ _⟩,⟨_,1/2,by norm_num,by norm_num,rfl⟩,open_union _ _ _⟩

theorem incident {i j : Site K} (h : D.board.graph.Adj i j) :
    (P.piece i).Nonempty ∧ (P.piece j).Nonempty ∧ IsPreconnected (P.piece i ∪ P.piece j) := by
  cases i <;> cases j
  · contradiction
  · exact P.adjacent h.1 h.2
  · obtain ⟨h₁,h₂,h₃⟩ := P.adjacent h.1 h.2
    exact ⟨h₂,h₁,Set.union_comm _ _ ▸ h₃⟩
  · contradiction

lemma active (i : Candidate D.board) (w : Site K) (hw : w ∈ i.val) :
    (P.piece w).Nonempty := by
  cases w with
  | inl u => exact ⟨_,first_mem _ _⟩
  | inr e =>
    rw [← Envelope.Subdivision.expand_erase i.property] at hw
    obtain ⟨u,_,v,_,ha,rfl⟩ := midpoint_edge
      (Envelope.Subdivision.proper_erase i.property).chain hw
    exact ⟨_,u,v,rfl,ha,1/2,by norm_num,by norm_num,rfl⟩

def picture : Square.Profiles.Picture D.board where
  area := D.area
  bank := D.bank
  bank_inside := ⟨D.ab.le,le_rfl,le_rfl,D.cd.le⟩
  piece := P.piece
  inside := P.inside
  disjoint := P.disjoint
  connected := P.connected
  incident := P.incident
  active := P.active

/-- The polygonal trace includes the full stubs of its vertices. -/
def stroke (a : List K) : Set ℂ := {z | ∃ i ∈ expand a, z ∈ P.piece i}

def PolygonCuts : Prop :=
  ∀ a : List K, Crossing D.domain (a.map Subtype.val) →
    ∃ U, Split D.area (P.stroke a) D.bank U

/-- This applies to *any* stub at a vertex off the crossing, including a
different exit witness from the one chosen in the picture. -/
theorem clear {u : T.V} {p : ℂ} {l : List K} (h : Stub D u p)
    (hu : ∃ v, T.G.Adj u v) (hoff : u ∉ l.map Subtype.val)
    (hz : z ∈ closedSeg (T.pos u) p) : z ∉ P.stroke l := by
  rintro ⟨i,hi,hz'⟩
  cases i with
  | inl v =>
    have he := h.unique (P.stub v) hu v.property.2 hz hz'
    exact hoff (he.symm ▸ List.mem_map_of_mem (vertex_mem.mp hi))
  | inr e =>
    obtain ⟨a,b,_,he,hp⟩ := hz'
    exact h.avoids hu he hz hp

end Attachments

end PercolationRSW.ArmSweep.Flat.Strip
