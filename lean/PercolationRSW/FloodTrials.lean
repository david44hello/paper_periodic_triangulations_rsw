-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodRecord
public import PercolationRSW.FloodSideContact
public import PercolationRSW.FloodUpperContact

@[expose] public section

/-!
# Paying for all four probes

Combine the three black probes into one monochrome trial on the union of
their fresh sites. Its support is disjoint from that of the sole white
probe. Each trial only has to preserve exterior arms of its own color.
-/

namespace PercolationRSW.FiveQuad.Pool

open MeasureTheory SimpleGraph PeriodicTriangulation SwitchProbability
open SwitchConstruction SwitchArrival FiveArmSwitch Aim FloodWall
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {u v w z : T.V} {K : Finset T.V} {c : Bool}

def upperSites (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) (c : Bool) :=
  (T.ballVertsFinset o (6*r)).filter fun z => band T o r c z ∧ z ∉ seen T o r K

def sideSites (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) (c : Bool) :=
  (T.ballVertsFinset o (6*r)).filter fun z => FloodSide.Side T o r c z ∧ z ∉ seen T o r K

def blackSites (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) :=
  upperSites T o r K true ∪ (sideSites T o r K false ∪ sideSites T o r K true)

def tests (o : ℂ) (r : ℝ) :=
  SwitchArrival.boxes o r true ++ (FloodSide.boxes o r false ++ FloodSide.boxes o r true)

def dark (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) (hp : 0 < r) :
    Trial T budget r where
  fresh := blackSites T o r K
  boxes := tests o r
  count := by simp [tests,SwitchArrival.boxes,budget]
  fit := by
    intro B hB
    rcases List.mem_append.mp hB with hh | hh
    · exact SwitchArrival.boxes_fit (by norm_num [budget]) (by norm_num [budget]) hp.le _ hh
    rcases List.mem_append.mp hh with hh | hh <;>
      exact FloodSide.boxes_fit (by norm_num [budget]) (by norm_num [budget]) hp.le _ hh

def light (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) (hp : 0 < r) :
    Trial T budget r where
  fresh := upperSites T o r K false
  boxes := SwitchArrival.boxes o r false
  count := by simp [SwitchArrival.boxes,budget]
  fit := SwitchArrival.boxes_fit (by norm_num [budget]) (by norm_num [budget]) hp.le

theorem upper_compatible (hr : 100*T.dMax ≤ r) :
    (ext T o r R).Compatible c (upperSites T o r K c) := by
  intro j v hv hm
  have hb := (Finset.mem_filter.mp hv).2.1
  rw [lane_unique (j := j) hr hm hb, slot_color]

theorem side_compatible (hr : 100*T.dMax ≤ r) :
    (ext T o r R).Compatible true (sideSites T o r K c) := by
  intro j v hv hm
  rw [((Finset.mem_filter.mp hv).2.1).lane_unique hr hm]
  cases c <;> rfl

theorem dark_compatible (hr : 100*T.dMax ≤ r) :
    (ext T o r R).Compatible true (blackSites T o r K) := by
  intro j v hv hm
  rcases Finset.mem_union.mp hv with h | h
  · exact upper_compatible hr _ _ h hm
  · exact (Finset.mem_union.mp h).elim
      (fun hh => side_compatible hr _ _ hh hm) (fun hh => side_compatible hr _ _ hh hm)

theorem upper_fresh (hp : 0 < r) :
    Disjoint (record T o r K).seen (upperSites T o r K c) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨_,hb,hn⟩ := Finset.mem_filter.mp hw
  rcases Finset.mem_union.mp hv with h | h
  · exact hn h
  · have hs : v ∈ lowerSites T o r := h
    linarith [(Finset.mem_filter.mp hs).2.2.2,hb.2.1]

theorem side_fresh (hp : 0 < r) :
    Disjoint (record T o r K).seen (sideSites T o r K c) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨_,hb,hn⟩ := Finset.mem_filter.mp hw
  rcases Finset.mem_union.mp hv with h | h
  · exact hn h
  · have hs : v ∈ lowerSites T o r := h
    linarith [(Finset.mem_filter.mp hs).2.2.2,(hb.bounds hp.le).2.2.1]

theorem dark_fresh (hp : 0 < r) :
    Disjoint (record T o r K).seen (blackSites T o r K) := by
  rw [blackSites,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨upper_fresh hp,side_fresh hp,side_fresh hp⟩

theorem probes_apart (hp : 0 < r) :
    Disjoint (blackSites T o r K) (upperSites T o r K false) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have h := (Finset.mem_filter.mp hw).2.1
  rcases Finset.mem_union.mp hv with hu | hs
  · exact band_apart hp (Finset.mem_filter.mp hu).2.1 h
  rcases Finset.mem_union.mp hs with hh | hh <;>
    exact ((Finset.mem_filter.mp hh).2.1.not_band hp false) h

theorem dark_upper (hp : 0 < r) (hx : ω ∈ (dark T o r K hp).success true) :
    ω ∈ project (upperSites T o r K true) (rectangles T true (SwitchArrival.boxes o r true)) := by
  obtain ⟨ξ,hξ,he⟩ := hx
  exact ⟨ξ,fun B hb => hξ _ (List.mem_append.mpr (Or.inl hb)),
    fun z hz => he _ (Finset.mem_union_left _ hz)⟩

theorem dark_side (hp : 0 < r) (hx : ω ∈ (dark T o r K hp).success true) (c : Bool) :
    ω ∈ project (sideSites T o r K c) (rectangles T true (FloodSide.boxes o r c)) := by
  obtain ⟨ξ,hξ,he⟩ := hx
  refine ⟨ξ,fun B hb => hξ _ (List.mem_append.mpr (Or.inr (List.mem_append.mpr ?_))),
    fun z hz => he _ (Finset.mem_union_right _ (Finset.mem_union.mpr ?_))⟩
  · cases c
    · exact Or.inl hb
    · exact Or.inr hb
  · cases c
    · exact Or.inl hz
    · exact Or.inr hz

theorem routes {ω : T.V → Bool} (he : ω ∈ (ext T o r R).event) :
    ∃ k : Fin 5 → List T.V, (∀ j, Aim.Route T ω (18*r/5) R o (inner (j-1)) j (k j)) ∧
      ∀ i j, i ≠ j → ∀ v ∈ k i, v ∉ k j := by
  obtain ⟨k,hg,hk,hd⟩ := he
  refine ⟨k,fun j => ?_,hd⟩
  obtain ⟨hl,hs,hr,ht,ha⟩ := hg j
  obtain ⟨_,_,_,hw,hc⟩ := hk j
  exact ⟨hl,hw,hs,ht,hr,hc,ha⟩

end

end PercolationRSW.FiveQuad.Pool
