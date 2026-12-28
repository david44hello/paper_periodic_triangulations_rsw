-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatPictureOrder

@[expose] public section

/-!
# A sweep catalogue for every flat strip

The finite subdivision uses just the incident vertices in the belt.
Every proper crossing of the original domain lies in this support, so
the drawing retains completeness even in the presence of isolated sites.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Reroute
open Square (Split)
open Envelope.Subdivision (Site erase expand)
open Envelope (Candidate)
open scoped Classical

variable {T : PeriodicTriangulation} {D : Strip T}

private def liveDrawing [Fintype D.live] (B : Envelope.Banks D.board) (H : B.Cuts) :
    Drawing D.domain (Envelope.Belt.family B H) where
  right := Envelope.Belt.right B H
  proper i := Envelope.Belt.crossing_iff.mpr ⟨Envelope.Belt.proper B H i,
    fun v hv => (Envelope.Belt.inside B H i v hv).1⟩
  tip := Envelope.Belt.tip B H
  complete _ h := Envelope.Belt.complete B H (Envelope.Belt.crossing_iff.mp h).1
    (D.crossing_live h)
  buffered i := fun _ h => (Envelope.Belt.buffered B H i h).1
  off := Envelope.Belt.off B H
  barrier := Envelope.Belt.barrier B H (fun {_ v} h _ => ⟨h.2.1,v,h.1⟩)
  priority := Envelope.Belt.priority B H
  chord := Envelope.Belt.chord B H
  shortcut := Envelope.Belt.shortcut B H

namespace Attachments

variable (P : Attachments D) {n : ℕ} {F : Family T.V n}
local notation "K" => D.live

/-- The strict right side and the shortcut predicate read geometrically
at any incident vertex and any open edge, respectively. -/
def Represents (A : Drawing D.domain F) : Prop :=
  ∀ i, ∃ (a : List K) (U : Bool → Set ℂ),
    F.path i = a.map Subtype.val ∧ Split D.area (P.stroke a) D.bank U ∧
    (∀ v : K, v.val ∈ A.right i ↔ T.pos v.val ∈ U true) ∧
    ∀ x y : K, D.graph.Adj x.val y.val →
      ∀ z ∈ openSeg (T.pos x.val) (T.pos y.val), A.chord i x.val y.val ↔ z ∈ U true

private lemma erase_crossing (i : Candidate D.board) :
    Crossing D.domain ((erase i.val).map Subtype.val) := by
  refine Envelope.Belt.crossing_iff.mpr ⟨Envelope.Belt.proper_map.mpr
    (Envelope.Subdivision.proper_erase i.property),?_⟩
  intro v hv
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  exact w.property.1

theorem divides :
    ∃ V, P.picture.Divides V := by
  choose V hV using fun i : Candidate D.board => P.polygonCuts _ (erase_crossing i)
  refine ⟨V,fun i => ?_⟩
  have h : P.stroke (erase i.val) = P.picture.trace i.val := by
    unfold stroke
    rw [Envelope.Subdivision.expand_erase i.property]
    rfl
  have h' := hV i
  rw [h] at h'
  exact h'

private lemma interpretation [Fintype K]
    {V : Candidate D.board → Bool → Set ℂ} (h : P.picture.Divides V) :
    P.Represents (liveDrawing (Square.Profiles.Picture.system h).banks
      (Square.Profiles.Picture.system h).cuts) := by
  let B := Square.Profiles.Picture.system h
  let G := Envelope.Subdivision.family B.banks B.cuts
  intro i
  let j : Candidate D.board := ⟨expand (G.path i), Envelope.Subdivision.proper_expand.mpr
    (Envelope.Subdivision.proper_path B.banks B.cuts i)⟩
  have bridge {w : Site K} {z : ℂ} (hz : z ∈ P.piece w) :
      B.banks.OpenSide true {x | x ∈ expand (G.path i)} w ↔ z ∈ V j true := by
    have hm : P.picture.mark w ∈ P.picture.piece w :=
      P.picture.mem ⟨z,hz⟩
    refine (B.side_iff j).trans ?_
    exact ⟨Square.Profiles.Picture.same h hm hz j true,Square.Profiles.Picture.same h hz hm j true⟩
  refine ⟨G.path i,V j,rfl,h j,?_,?_⟩
  · intro v
    exact (Envelope.Belt.right_iff B.banks B.cuts).trans (bridge (first_mem _ _))
  · intro x y e z hz
    exact (Envelope.Belt.chord_iff B.banks B.cuts).trans
      (bridge (show z ∈ P.piece (.inr s(x,y)) by rwa [P.edge_eq e]))

/-- Retain the geometric interpretation of both vertices and chords. -/
theorem catalogue :
    ∃ C : Catalogue D, P.Represents C.drawing ∧ Function.Injective C.family.path := by
  let _ := D.live_finite.fintype
  obtain ⟨V,h⟩ := P.divides
  let B := Square.Profiles.Picture.system h
  let A := liveDrawing B.banks B.cuts
  let F := Envelope.Belt.family B.banks B.cuts
  have hrep : P.Represents A := P.interpretation h
  have hs : ∀ i v, v ∈ F.seen i ↔ v ∈ A.right i ∨ v ∈ F.path i :=
    fun _ _ => (Envelope.Belt.seen_iff B.banks B.cuts).trans or_comm
  have hnested : ∀ i j, i < j → (F.path i).Disjoint (F.path j) → F.seen i ⊆ F.seen j :=
    fun _ _ hij hd => (Envelope.Belt.seen_ssubset B.banks B.cuts hij hd).1
  refine ⟨⟨_,F,A,Envelope.Belt.shield B.banks B.cuts,hs,hnested,?_⟩,hrep,
    Envelope.Belt.path_injective B.banks B.cuts⟩
  intro i u hu v e hv hb
  obtain ⟨l,U,hl,cut,side,_⟩ := hrep i
  have hc : Crossing D.domain (F.path i) := A.proper i
  have ht : (F.path i).getLast? = some (F.tip i) := A.tip i
  have seen := hs i u
  rw [hl] at hc ht seen
  obtain ⟨w,hw,he⟩ := hc.finish
  have ho : F.tip i ∈ D.exitSites := (Option.some.inj (he.symm.trans ht)) ▸ hw
  let t : K := ⟨F.tip i,D.exit_live ho⟩
  exact P.exit_order (w := t) hc ht cut hu e hv hb
    (seen.trans (or_congr_left (side ⟨u,D.exit_live hu⟩)))

end Attachments

/-- Every flat strip admits a shielded catalogue with the required
two-edge bound for every witness of every exit site. -/
theorem catalogue (D : Strip T) : Nonempty (Catalogue D) := by
  obtain ⟨P⟩ := D.attachments
  obtain ⟨C,_⟩ := P.catalogue
  exact ⟨C⟩

end PercolationRSW.ArmSweep.Flat.Strip
