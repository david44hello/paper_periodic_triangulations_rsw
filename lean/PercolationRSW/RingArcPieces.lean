-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RingArcStubs

@[expose] public section

/-!
# Cells of the annulus subdivision

An interior vertex owns its whole closed stub. A surviving edge owns
only its open segment. All other subdivision sites have empty cells.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring.Rims.Attachments

open ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open ArmSweep.Flat.Strip (first_mem last_mem open_closed open_rev seg_connected)
open ArmSweep.Square (blend)
open scoped Classical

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

variable {T : PeriodicTriangulation} {x z : ℂ} {r R : ℝ} {D : Rims T x r R}
  (P : D.Attachments)
local notation "K" => Sites T x r R
local notation "G" => annulus T x r R
variable {u v : Sites T x r R}

def piece : Site K → Set ℂ
  | .inl u => {z | T.pos u.val ∈ openBand x (low T r) (high T R) ∧
      z ∈ closedSeg (T.pos u.val) (P.point u)}
  | .inr e => {z | ∃ a b : K, e = s(a,b) ∧ (G).graph.Adj a b ∧ z ∈ openSeg (T.pos a.val) (T.pos b.val)}

theorem vertex_eq (hu : T.pos u.val ∈ openBand x (low T r) (high T R)) :
    P.piece (.inl u) = closedSeg (T.pos u.val) (P.point u) := by
  ext; simp [piece,hu]

theorem vertex_empty (hu : T.pos u.val ∉ openBand x (low T r) (high T R)) :
    P.piece (.inl u) = ∅ := by
  ext; simp [piece,hu]

theorem edge_eq (h : (G).graph.Adj u v) :
    P.piece (.inr s(u,v)) = openSeg (T.pos u.val) (T.pos v.val) := by
  ext z
  constructor
  · rintro ⟨a,b,he,_,hz⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · rwa [open_rev]
  · exact fun hz => ⟨u,v,rfl,h,hz⟩

theorem edge_empty {e} (he : e ∉ (G).graph.edgeSet) : P.piece (.inr e) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨u,v,rfl,h,_⟩
  exact he h

theorem inside (i : Site K) :
    P.piece i ⊆ ArmSweep.Square.BulkSplit.annulus (fun z => ‖z‖) x D.a D.b := by
  cases i with
  | inl u =>
    rintro z ⟨hu,hz⟩
    exact (P.stub hu).stays hz
  | inr e =>
    rintro z ⟨u,v,_,h,hz⟩
    obtain ⟨a,b⟩ := D.edge h (open_closed hz)
    exact ⟨a.le,b.le⟩

theorem disjoint {i j : Site K} (hi : z ∈ P.piece i) (hj : z ∈ P.piece j) : i = j := by
  cases i with
  | inl u =>
    obtain ⟨hu,hp⟩ := hi
    cases j with
    | inl v =>
      obtain ⟨hv,hq⟩ := hj
      exact congrArg _ ((P.stub hu).unique (P.stub hv) hp hq)
    | inr e =>
      obtain ⟨a,b,_,ha,hz⟩ := hj
      exact ((P.stub hu).avoids ha hp hz).elim
  | inr e =>
    obtain ⟨a,b,rfl,ha,hz⟩ := hi
    cases j with
    | inl u =>
      obtain ⟨hu,hp⟩ := hj
      exact ((P.stub hu).avoids ha hp hz).elim
    | inr d =>
      obtain ⟨c,f,rfl,hb,hw⟩ := hj
      have eq : s(a.val,b.val) = s(c.val,f.val) := by
        by_contra h
        exact Set.disjoint_left.mp (T.edges_planar ha.1 hb.1 h) hz hw
      apply congrArg Sum.inr
      rw [Sym2.eq_iff]
      exact (Sym2.eq_iff.mp eq).imp (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
        (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)

theorem connected (i : Site K) : IsPreconnected (P.piece i) := by
  by_cases h : (P.piece i).Nonempty
  · cases i with
    | inl u =>
      obtain ⟨_,hu,_⟩ := h
      rw [P.vertex_eq hu]; exact seg_connected _ _
    | inr e =>
      obtain ⟨_,a,b,rfl,ha,_⟩ := h
      rw [P.edge_eq ha]; exact open_conn _ _
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact isPreconnected_empty

private lemma adjacent {e : Sym2 K} (hu : u ∈ e) (he : e ∈ (G).graph.edgeSet) :
    (P.piece (.inl u)).Nonempty ∧ (P.piece (.inr e)).Nonempty ∧
    IsPreconnected (P.piece (.inl u) ∪ P.piece (.inr e)) := by
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hu
  have ha : (G).graph.Adj u v := he
  rw [P.edge_eq ha,P.vertex_eq (u := u) (ha.2 (first_mem _ _))]
  exact ⟨⟨_,first_mem _ _⟩,⟨_,1/2,by norm_num,by norm_num,rfl⟩,open_union _ _ _⟩

theorem incident {i j : Site K} (h : (board G).graph.Adj i j) :
    (P.piece i).Nonempty ∧ (P.piece j).Nonempty ∧ IsPreconnected (P.piece i ∪ P.piece j) := by
  cases i <;> cases j
  · contradiction
  · exact P.adjacent h.1 h.2
  · obtain ⟨h₁,h₂,h₃⟩ := P.adjacent h.1 h.2
    exact ⟨h₂,h₁,Set.union_comm _ _ ▸ h₃⟩
  · contradiction

theorem active (i : Candidate (board G)) (w : Site K) (hw : w ∈ i.val) :
    (P.piece w).Nonempty := by
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hw
  cases k with
  | succ k => exact (P.incident (i.property.walk k hk)).2.1
  | zero =>
    have hn : 1 < i.val.length := by
      obtain ⟨p,hp⟩ := i
      obtain ⟨_,_,⟨a,⟨u,hi,rfl⟩,he⟩,⟨b,⟨v,ho,rfl⟩,hf⟩,_⟩ := proper_iff.mp hp
      change 1 < p.length
      cases p with
      | nil => contradiction
      | cons c l =>
        cases l with
        | nil =>
          have eq : u = v := Sum.inl.inj (Option.some.inj (he.symm.trans hf))
          exact (D.separate hi (eq.symm ▸ ho)).elim
        | cons => simp
    exact (P.incident (i.property.walk 0 hn)).1

theorem entry (hu : T.pos u.val ∈ openBand x (low T r) (high T R)) (hi : u ∈ (G).inner) :
    P.point u ∈ P.piece (.inl u) ∧ ‖P.point u - x‖ = D.a ∧ ‖T.pos u.val - P.point u‖ ≤ T.dMax :=
  ⟨⟨hu,last_mem _ _⟩,(P.stub hu).enters hi,(P.stub hu).near⟩

theorem exit (hu : T.pos u.val ∈ openBand x (low T r) (high T R)) (ho : u ∈ (G).outer) :
    P.point u ∈ P.piece (.inl u) ∧ ‖P.point u - x‖ = D.b ∧ ‖T.pos u.val - P.point u‖ ≤ T.dMax :=
  ⟨⟨hu,last_mem _ _⟩,(P.stub hu).exits ho,(P.stub hu).near⟩

def stroke (l : List K) : Set ℂ := {z | ∃ i ∈ expand l, z ∈ P.piece i}

end PercolationRSW.PairColor.Ring.Rims.Attachments
