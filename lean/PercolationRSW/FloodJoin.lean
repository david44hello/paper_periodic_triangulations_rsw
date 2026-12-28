-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FloodTrials
public import PercolationRSW.FloodSouth
public import PercolationRSW.SwitchTree

@[expose] public section

/-!
# Joining the four incoming probes to the explored boundary

The two side probes and the upper black probe meet no exterior arm
except their assigned arm. Their supports are disjoint off the boundary.
The northern white probe is allowed to attach anywhere. No order of
first hits needs to be extracted from the exploration.
-/

namespace PercolationRSW.FiveQuad.Pool

open MeasureTheory SimpleGraph PeriodicTriangulation SwitchProbability
open SwitchConstruction SwitchArrival FiveArmSwitch Aim FloodWall
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {u v w z : T.V} {K : Finset T.V} {c : Bool}

def leg (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V)
    (U : T.V → Prop) (k : List T.V) : Set T.V :=
  {z | U z ∧ z ∉ seen T o r K ∨ z ∈ k}

variable {k : Fin 5 → List T.V} {U V : T.V → Prop} {i j : Fin 5}

def routesAt (T : PeriodicTriangulation) (ω : T.V → Bool) (o : ℂ) (r R : ℝ)
    (k : Fin 5 → List T.V) :=
  ∀ j, Aim.Route T ω (18*r/5) R o (inner (j-1)) j (k j)

private theorem legs_disjoint (g : routesAt T ω o r R k)
    (hd : ∀ i j, i ≠ j → ∀ v ∈ k i, v ∉ k j) (hne : i ≠ j)
    (disj : ∀ z, U z → V z → False)
    (left : ∀ z, U z → z ∈ lane T (18*r/5) o (inner (j-1)) → j = i)
    (right : ∀ z, V z → z ∈ lane T (18*r/5) o (inner (i-1)) → i = j) :
    Disjoint (leg T o r K U (k i)) (leg T o r K V (k j)) := by
  apply Set.disjoint_left.mpr
  rintro z (h | h) (hh | hh)
  · exact disj z h.1 hh.1
  · exact hne (left z h.1 ((g j).inside z hh).2.1).symm
  · exact hne (right z hh.1 ((g i).inside z h).2.1)
  · exact hd _ _ hne z h hh

variable (h : Wall T o r ↑K)

private theorem leg_dry (hr : 100*T.dMax ≤ r) (g : routesAt T ω o r R k) (j : Fin 5) :
    Disjoint (leg T o r K U (k j)) {z | z ∈ h.walk.support} := by
  apply Set.disjoint_left.mpr
  rintro z (hz | hz) hm
  · exact hz.2 (Flood.rim_seen (B := seeds T o r) (rim h hr hm))
  · linarith [((g j).inside z hz).2.1.1, (on_wall h hr hm).2,T.dMax_pos]

private theorem leg_high (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (g : routesAt T ω o r R k) (hi : i = 1 ∨ i = 3)
    (hu : ∀ z, U z → ‖T.pos z-o‖ ≤ 6*r) :
    Disjoint (leg T o r K U (k i)) (low T R) := by
  apply Set.disjoint_left.mpr
  rintro z (hz | hz) he
  · obtain ⟨_,w,_,e⟩ := Finset.mem_filter.mp he.1
    exact (near hr hR ho ⟨w,e⟩ (hu z hz.1)).2.2 he
  · exact (g i).safe hi z hz he

include h in
theorem joined (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (hp : 0 < r) (hω : wet T o r ω = K)
    (hh : ∀ v ∈ K, Y T o v ≤ -(16*r/100))
    (g : routesAt T ω o r R k) (hd : ∀ i j, i ≠ j → ∀ v ∈ k i, v ∉ k j)
    (hb : ω ∈ (baseTrace T o r).event)
    (black : ω ∈ (dark T o r K hp).success true)
    (white : ω ∈ (light T o r K hp).success false) :
    ω ∈ switchIn (domain T R) (ends T R) true (openDisk o (2*r)) := by
  let M := {z | z ∈ h.walk.support}
  let L := leg T o r K (FloodSide.Side T o r false) (k 3)
  let F := leg T o r K (FloodSide.Side T o r true) (k 0)
  let E := leg T o r K (band T o r true) (k 1)
  have central' (z) (hz : z ∈ M) := near hr hR ho
    (edge_of_region (on_wall h hr hz).1) (by linarith [(on_wall h hr hz).2] : ‖T.pos z-o‖ ≤ 6*r)
  have hL : Disjoint L M := leg_dry h hr g 3
  have hF : Disjoint F M := leg_dry h hr g 0
  have hFL : Disjoint F L := by
    apply legs_disjoint (i := 0) (j := 3) g hd (by decide)
    · intro z hv hw
      have h₁ := (hv.bounds hp.le).1
      have h₂ := (hw.bounds hp.le).1
      simp [FloodSide.sx] at h₁ h₂
      linarith
    · exact fun _ h hz => h.lane_unique hr hz
    · exact fun _ h hz => h.lane_unique hr hz
  have hFE : Disjoint F E := by
    apply legs_disjoint (i := 0) (j := 1) g hd (by decide)
    · exact fun _ h => h.not_band hp true
    · exact fun _ h hz => h.lane_unique hr hz
    · exact fun _ h hz => lane_unique hr hz h
  have hLL : Disjoint L (low T R) := leg_high hr hR ho g (Or.inr rfl) fun z hz => by
    linarith [hz.near hp.le]
  have hEL : Disjoint E (low T R) := leg_high hr hR ho g (Or.inl rfl) fun z hz => by
    linarith [band_near hz hp.le]
  have hML : Disjoint M (low T R) := Set.disjoint_left.mpr fun z hz => (central' z hz).2.2
  refine tree_switch (M := M) (L := L) (F := F) (E := E) (by linarith)
    (Annular.Linked.list (isVertexWalk_of_walk h.walk))
    (fun z hz => ⟨(central' z hz).1,ink h hr hω hz⟩)
    (fun z hz => ⟨(on_wall h hr hz).2,(central' z hz).2.1⟩)
    (south_contact h hr hR ho hω (g 4) hb)
    ?_ ?_ ?_ ?_ hL (Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hF,hFL⟩,hFE⟩)
    (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hML,hLL⟩,hEL⟩)
  · obtain ⟨a,ha,hc⟩ := side_contact h hr hR ho hω hh false (g 3) (dark_side hp black false)
    exact ⟨a,ha,hc.mono (fun _ h => h.1)⟩
  · obtain ⟨a,ha,hc⟩ := side_contact h hr hR ho hω hh true (g 0) (dark_side hp black true)
    exact ⟨a,ha,hc.mono (fun _ h => h.1)⟩
  · exact upper_contact h hr hR ho hω true (g 1) (dark_upper hp black)
  · obtain ⟨a,ha,hc⟩ := upper_contact h hr hR ho hω false (g 2) white
    exact ⟨a,ha,hc.enlarge le_rfl (fun _ hz _ _ => ⟨hz,trivial⟩) (fun _ h => h.1)⟩

end

end PercolationRSW.FiveQuad.Pool
