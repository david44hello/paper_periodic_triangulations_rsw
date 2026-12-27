-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepTrial

@[expose] public section

/-!
# The actual graph in the buffered upper half-square

A cut edge at a reflex corner can have both endpoints in the belt.
We test the whole segment, including its endpoints, against the inner
square. Thus an omitted edge leading back into the belt necessarily
certifies a possible entry site.
-/

namespace PercolationRSW.ArmSweep.Square

open GuardAnnuli (box innerSite nearOuter box_le)
open Annular (edge_near)
open ReimerArms (bufferedCrossing)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {ε N : ℝ} {u v : T.V}

def lo (T : PeriodicTriangulation) (N ε : ℝ) := N + 4*T.dMax + ε

def hi (T : PeriodicTriangulation) (N ε : ℝ) := 2*N - 4*T.dMax - ε

def region (T : PeriodicTriangulation) (N ε : ℝ) : Set T.V :=
  {v | 0 < (T.pos v).im ∧ box (T.pos v) < hi T N ε}

def belt (T : PeriodicTriangulation) (N ε : ℝ) : Set T.V :=
  {v | v ∈ region T N ε ∧ lo T N ε < box (T.pos v)}

def entry (T : PeriodicTriangulation) (N ε : ℝ) : Set T.V :=
  {v | v ∈ belt T N ε ∧ ∃ u, T.G.Adj v u ∧ 0 < (T.pos u).im ∧
     ∃ z ∈ closedSeg (T.pos v) (T.pos u), box z = lo T N ε}

def exitSites (T : PeriodicTriangulation) (N ε : ℝ) : Set T.V :=
  {v | v ∈ belt T N ε ∧ ∃ u, T.G.Adj v u ∧ 0 < (T.pos u).im ∧
      hi T N ε ≤ box (T.pos u)}

theorem flip_segment {x y z : ℂ} (hz : z ∈ closedSeg x y) : z ∈ closedSeg y x := by
  obtain ⟨t, h₀, h₁, he⟩ := hz
  refine ⟨1-t, by linarith, by linarith, ?_⟩
  rw [he]
  push_cast
  ring

def graph (T : PeriodicTriangulation) (N ε : ℝ) : SimpleGraph T.V where
  Adj v w := T.G.Adj v w ∧ v ∈ belt T N ε ∧ w ∈ belt T N ε ∧
    ∀ z ∈ closedSeg (T.pos v) (T.pos w), lo T N ε < box z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun _ hz => h.2.2.2 _ (flip_segment hz)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem graph_le : graph T N ε ≤ T.G := fun _ _ h => h.1

private theorem meet_level {x y z : ℂ} {t : ℝ} (hx : t < box x)
    (hz : z ∈ closedSeg x y) (ht : box z ≤ t) :
    ∃ q ∈ closedSeg x y, box q = t := by
  obtain ⟨b, hb, h₁, he⟩ := hz
  let f (a : ℝ) := ((1-a : ℝ) : ℂ) * x + (a : ℂ) * y
  have h₀ : f 0 = x := by simp [f]
  have h₂ : f b = z := he.symm
  have hc : Continuous (fun a => box (f a)) := by unfold box f; fun_prop
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc' hb hc.continuousOn
    (show t ∈ Set.Icc (box (f b)) (box (f 0)) by rw [h₂, h₀]; exact ⟨ht, hx.le⟩)
  exact ⟨f a, ⟨a, ha.1, ha.2.trans h₁, rfl⟩, heq⟩

theorem back (hu : u ∈ region T N ε) (hadj : T.G.Adj u v)
    (hv : v ∈ belt T N ε) (h : v ∉ entry T N ε) :
    (graph T N ε).Adj u v ∧ u ∈ belt T N ε := by
  have hs : ∀ z ∈ closedSeg (T.pos u) (T.pos v), lo T N ε < box z := by
    intro z hz
    by_contra! he
    exact h ⟨hv, u, hadj.symm, hu.1, meet_level hv.2 (flip_segment hz) he⟩
  have hu' : u ∈ belt T N ε := ⟨hu, hs _ ⟨0, le_rfl, zero_le_one, by simp⟩⟩
  exact ⟨⟨hadj, hu', hv, hs⟩, hu'⟩

theorem entry_witness (h : u ∈ entry T N ε) : innerSite T ε (2*N) u := by
  obtain ⟨_, v, hv, _, z, hz, he⟩ := h
  exact ⟨v, hv, z, hz, by rw [he, lo]; ring⟩

theorem location (he : 0 ≤ ε) (h : u ∈ belt T N ε) :
    GuardAnnuli.inside T (2*N) u ∧ box (T.pos u) ≤ 2*N := by
  obtain ⟨⟨_, h₁⟩, h₂⟩ := h
  unfold hi at h₁
  unfold lo at h₂
  unfold GuardAnnuli.inside
  exact ⟨⟨by linarith [T.dMax_pos], by linarith [T.dMax_pos]⟩, by linarith [T.dMax_pos]⟩

theorem exit_witness (he : 0 ≤ ε) (h : u ∈ exitSites T N ε) :
    nearOuter T ε (2*N) (T.pos u) := by
  obtain ⟨hu, v, hv, _, hh⟩ := h
  exact GuardAnnuli.nearOuter_of_adj (location he hu).2 hh hv

theorem separate (hn : 20 * T.dMax ≤ N) (he : ε ≤ T.dMax) :
    Disjoint (entry T N ε) (exitSites T N ε) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨_, u, hu, _, z, hz, hl⟩ ⟨_, w, hw, _, hr⟩
  have h₁ := box_le (T.pos v) z
  have h₂ := box_le (T.pos w) (T.pos v)
  unfold hi at hr
  unfold lo at hl
  linarith [T.dMax_pos, (edge_near hu hz).1, T.edge_dist_le_dMax hw.symm]

/-- A finite support for all nonisolated vertices in the belt. -/
def sites (T : PeriodicTriangulation) (N ε : ℝ) :=
  (T.ballVertsFinset 0 (4*N)).filter (· ∈ belt T N ε)

theorem mem_sites (he : 0 ≤ ε) (h : u ∈ belt T N ε) (hadj : T.G.Adj u v) :
    u ∈ sites T N ε := by
  have hb := (location he h).2
  unfold box at hb
  have ht := Complex.norm_le_abs_re_add_abs_im (T.pos u)
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ hadj ?_, h⟩
  rw [sub_zero]
  linarith [(max_le_iff.mp hb).1, (max_le_iff.mp hb).2]

/-- This uses the exact incident-edge conditions of the crossing-count
estimate, with no appeal to a bound on the number of vertices in a shell. -/
theorem buffered {l : List T.V} {c : Bool} {ω : T.V → Bool}
    (he : 0 ≤ ε) (h : IsVertexWalk (graph T N ε) l)
    (hin : ∀ z ∈ l, z ∈ belt T N ε)
    (hstart : ∃ z ∈ entry T N ε, l.head? = some z)
    (hstop : ∃ z ∈ exitSites T N ε, l.getLast? = some z)
    (hc : ∀ z ∈ l, ω z = c) : bufferedCrossing T N ε c ω l := by
  obtain ⟨u, hu, heq⟩ := hstart
  obtain ⟨v, hv, heq'⟩ := hstop
  have hn := List.ne_nil_of_mem (List.mem_of_mem_head? heq)
  have hl := List.length_pos_of_ne_nil hn
  have h₀ : l[0] = u := by simpa [List.head?_eq_some_head hn, List.head_eq_getElem] using heq
  have h₁ : l[l.length-1] = v := by
    simpa [List.getLast?_eq_some_getLast hn, List.getLast_eq_getElem] using heq'
  refine ⟨hl, fun i hi => (h i hi).1, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h := hin z hz
    exact ⟨hc z hz, h.1.1.le, (le_abs_self _).trans ((le_max_right _ _).trans (location he h).2)⟩
  · exact fun z hz => (le_max_left _ _).trans (location he (hin z hz)).2
  · rw [h₀]
    obtain ⟨_, w, hw, _, z, hz, hh⟩ := hu
    refine ⟨w, hw, z, hz, ?_, ?_⟩
    · exact (le_max_left _ _).trans_eq hh
    · exact (le_abs_self _).trans ((le_max_right _ _).trans_eq hh)
  · rw [h₁]
    obtain ⟨_, w, hw, hp, hh⟩ := hv
    exact ⟨w, hw, by simpa [box, abs_of_pos hp, le_max_iff, hi] using hh⟩

/-- Candidate geometry used by the probability estimate. Simplicity and
absence of intermediate boundary contacts are needed for rerouting only. -/
structure BeltFamily (T : PeriodicTriangulation) (N ε : ℝ) {n : ℕ}
    (F : Family T.V n) : Prop where
  sites : ∀ i z, z ∈ F.seen i → z ∈ belt T N ε
  walk : ∀ i, IsVertexWalk (graph T N ε) (F.path i)
  start : ∀ i, ∃ z ∈ entry T N ε, (F.path i).head? = some z
  stop : ∀ i, F.tip i ∈ exitSites T N ε ∧ (F.path i).getLast? = some (F.tip i)

theorem BeltFamily.fits {n : ℕ} {F : Family T.V n}
    (h : BeltFamily T N ε F) (he : 0 ≤ ε) : Fits T N ε F where
  location i z hz := location he (h.sites i z hz)
  near i := exit_witness he (h.stop i).1
  base i := by
    obtain ⟨z, hz, hh⟩ := h.start i
    exact ⟨z, List.mem_of_mem_head? hh, entry_witness hz⟩
  crossing i _ hc := buffered he (h.walk i) (fun z hz => h.sites i z (F.visible i z hz))
    (h.start i) ⟨_, h.stop i⟩ hc

end
end PercolationRSW.ArmSweep.Square
