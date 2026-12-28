-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ExteriorOrder
public import PercolationRSW.ArmBlockOrder
public import PercolationRSW.RadialArm
public import PercolationRSW.OneArmJoin

@[expose] public section

/-!
# Ordered continuation of four pivotal arms

The angular order at a smaller circle need not be the order of the
boundary arcs of the quadrilateral. Instead, retain the spins in a
buffered annulus, outside the pivotal box. Continue the four disjoint
connections outside the quad in four disjoint outlets. Only sites far
outside the retained annulus are recolored. The resulting paths end
in four narrow, cyclically ordered strips.
-/

namespace PercolationRSW.Garban.Grid.QuadDisk

open SimpleGraph PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {v u : T.V} {r R δ : ℝ} {ω : T.V → Bool}
  {i k : Fin 4} {j : Fin (size r R)} {Q : Quad T R}

def reach (Q : Quad T R) (r δ : ℝ) (j : Fin (size r R)) (ω : T.V → Bool)
    (i : Fin 4) (v : T.V) : Prop :=
  Cluster.Connected T.G (Q.disk \ Q.square r δ j) (Q.arc i)
    (view (T := T) (word4Alt i) ω) v

theorem reach_site (h : reach Q r δ j ω i v) : v ∈ Q.disk ∧ ω v = word4Alt i := by
  obtain ⟨u, _, w, hw⟩ := h
  obtain ⟨hd, hc⟩ := hw _ w.start_mem_support
  refine ⟨(Finset.mem_sdiff.mp hd).1, ?_⟩
  cases h : word4Alt i <;> simp [view, h, flipConfig] at hc <;> assumption

theorem reach_disjoint (hh : Q.Complete) (hf : ω ∈ Q.F r δ j) (hne : i ≠ k)
    (h : reach Q r δ j ω i v) (g : reach Q r δ j ω k v) : False := by
  have he := (reach_site h).2.symm.trans (reach_site g).2
  have hfw := hh.white_pivotal hf
  fin_cases i <;> fin_cases k <;> first
    | exact hne rfl
    | exact (by decide : word4Alt 0 ≠ word4Alt 1) he
    | exact (by decide : word4Alt 1 ≠ word4Alt 0) he
    | exact no_common_site hf h g
    | exact no_common_site hf g h
    | exact no_common_site hfw h g
    | exact no_common_site hfw g h

def continuationLane (Q : Quad T R) (r δ : ℝ) (j : Fin (size r R)) (ω : T.V → Bool)
    (i : Fin 4) (v : T.V) : Prop :=
  reach Q r δ j ω i v ∨ outlet T (R/2) i v

theorem lane_disjoint {hR : 2 * T.dMax ≤ R} (hf : ω ∈ (quad T hR).F r δ j) (hne : i ≠ k)
    (h : continuationLane (quad T hR) r δ j ω i v) (g : continuationLane (quad T hR) r δ j ω k v) : False := by
  rcases h with h | h <;> rcases g with g | g
  · exact reach_disjoint (quad_complete hR) hf hne h g
  · exact outlet_not_mem (by linarith) g (reach_site h).1
  · exact outlet_not_mem (by linarith) h (reach_site g).1
  · exact outlet_disjoint (by linarith [T.dMax_pos]) hne h g

theorem lane_walk {hR : 2 * T.dMax ≤ R} (h : reach (quad T hR) r δ j ω i v) :
    ∃ z, 18*R ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z,
      ∀ u ∈ w.support, continuationLane (quad T hR) r δ j ω i u := by
  obtain ⟨a, ha, p, hp⟩ := h
  obtain ⟨z, hz, q, hq⟩ := outlet_walk hR ha (18*R)
  have reachP (u : T.V) (hu : u ∈ p.support) : reach (quad T hR) r δ j ω i u :=
    ⟨a, ha, p.dropUntil u hu, fun b hb => hp b (p.support_dropUntil_subset_support hu hb)⟩
  refine ⟨z, hz, p.append q, fun u hu => ?_⟩
  rcases (Walk.mem_support_append_iff p q).mp hu with hu | hu
  · exact Or.inl (reachP u hu)
  · rcases hq u hu with rfl | he
    · exact Or.inl (reachP _ p.end_mem_support)
    · exact Or.inr he

def recolor (T : PeriodicTriangulation) (R : ℝ) (ω : T.V → Bool) (v : T.V) : Bool :=
  if h : ∃ i, outlet T (R/2) i v then word4Alt (Classical.choose h) else ω v

theorem lane_color {hR : 2 * T.dMax ≤ R} (h : continuationLane (quad T hR) r δ j ω i v) :
    recolor T R ω v = word4Alt i := by
  unfold recolor
  split
  next h₀ =>
    have h₁ := Classical.choose_spec h₀
    rcases h with h | h
    · exact (outlet_not_mem (by linarith) h₁ (reach_site h).1).elim
    · exact congrArg word4Alt (Classical.byContradiction fun ne =>
        outlet_disjoint (by linarith [T.dMax_pos]) ne h₁ h)
  next h₀ =>
    exact h.elim (fun he => (reach_site he).2) (fun he => (h₀ ⟨_, he⟩).elim)

theorem local_color {x : ℂ} (hR : 20 * T.dMax ≤ R)
    (hx : |x.re| ≤ R/6) (hy : |x.im| ≤ R/6)
    (hv : ‖T.pos v - x‖ < R / 4 + T.dMax) : ω v = recolor T R ω v := by
  unfold recolor
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    have h₁ := (Complex.abs_re_le_norm _).trans hv.le
    have h₂ := (Complex.abs_im_le_norm _).trans hv.le
    rw [Complex.sub_re, abs_le] at h₁
    rw [Complex.sub_im, abs_le] at h₂
    rw [abs_le] at hx hy
    rcases outlet_far hi with he | he <;> rw [lt_abs] at he <;>
      rcases he with he | he <;> linarith [T.dMax_pos]
  next => rfl

theorem lane_arm {hR : 2 * T.dMax ≤ R} (hr : 0 < r) (hscale : 100 * r ≤ R)
    (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    (hf : ω ∈ (quad T hR).F r δ j) (i : Fin 4) :
    ∃ l, IsArmIn T Set.univ (word4Alt i) (center r R j) (3*r) (16*R) (recolor T R ω) l ∧
      (∀ z ∈ l, continuationLane (quad T hR) r δ j ω i z) ∧
      ∀ z ∈ l.getLast?, 16*R ≤ ‖T.pos z - center r R j‖ := by
  obtain ⟨a, ha, _, hc⟩ := (quad_complete hR).exterior hr hscale hδ hm hf
  obtain ⟨n, _, _, _, _, ⟨u, hu, hu'⟩, _⟩ := ha i
  obtain ⟨z, hz, p, hp⟩ := lane_walk (hc i (a i)[0] (List.getElem_mem _))
  let H := {y | ∃ v, continuationLane (quad T hR) r δ j ω i v ∧ T.pos v = y}
  have hcol : ∀ v ∈ p.support, recolor T R ω v = word4Alt i ∧ T.pos v ∈ H :=
    fun v hv => ⟨lane_color (hp v hv), v, hp v hv, rfl⟩
  have h₀ : ‖T.pos (a i)[0] - center r R j‖ < 3*r := by
    linarith [(Annular.near_bound hu (center r R j)).2]
  obtain ⟨hx, hy⟩ := center_small hr (by linarith : 0 ≤ R) j
  have h₁ : 16*R ≤ ‖T.pos z - center r R j‖ := by
    have h := norm_add_le (T.pos z - center r R j) (center r R j)
    rw [sub_add_cancel] at h
    linarith [Complex.norm_le_abs_re_add_abs_im (center r R j)]
  obtain ⟨l, ⟨hl, hn, hw, hv, hint, hs, he⟩, _, ho⟩ :=
    RadialArm.of_walk p (by linarith : 3*r ≤ 16*R) hcol h₀ h₁
  refine ⟨l, ⟨hl, hn, hw, fun y hy => ⟨(hv y hy).1, trivial⟩, hint, hs, he⟩, ?_, ho⟩
  intro v hv'
  obtain ⟨y, hy, he⟩ := (hv v hv').2
  exact (T.pos_injective he) ▸ hy

/-- Pivotality determines a restriction with a possible ordered continuation,
without making an assertion about the angular order of the cut sites. -/
theorem pivotal_subset_block {hR : 2*T.dMax ≤ R}
    (hr : 0 < r) (hscale : 100*r ≤ R) (hδ : 0 < δ) (hm : 20*T.dMax ≤ r) (j : Fin (size r R)) :
    (quad T hR).F r δ j ⊆ Annular.block (center r R j)
      (armEvent T word4Alt (center r R j)) (3*r) (R/4) := by
  intro ω hf _
  obtain ⟨hx, hy⟩ := center_small hr (by linarith : 0 ≤ R) j
  refine ⟨3*r, 16*R, le_rfl, by linarith, recolor T R ω, ?_, ?_⟩
  · choose l ha hm' he using lane_arm hr hscale hδ hm hf
    have hn (i) : l i ≠ [] := List.ne_nil_of_length_pos (by have := (ha i).choose; omega)
    let v (i) := (l i).getLast (hn i)
    have hv (i) : v i ∈ (l i).getLast? := List.getLast?_eq_some_getLast (hn i)
    have hv' (i) : v i ∈ l i := List.mem_of_mem_getLast? (hv i)
    have ho (i) : outlet T (R/2) i (v i) := by
      rcases hm' i _ (hv' i) with h | h
      · obtain ⟨hu₁, hu₂⟩ := quad_bounds hR (reach_site h).1
        have ht := Complex.norm_le_abs_re_add_abs_im (T.pos (v i) - center r R j)
        rw [Complex.sub_re, Complex.sub_im] at ht
        exfalso
        linarith [he _ _ (hv i), abs_sub (T.pos (v i)).re (center r R j).re,
          abs_sub (T.pos (v i)).im (center r R j).im]
      · exact h
    obtain ⟨k, hk⟩ := outlet_order (by linarith : 20*T.dMax ≤ R) hx hy ho (fun i => he i _ (hv i))
    refine ⟨fun i => l (i+k), k, fun i => ha (i+k), ?_, ?_⟩
    · exact fun i b hib z hi hb => lane_disjoint hf (fun e => hib (add_right_cancel e))
        (hm' _ _ hi) (hm' _ _ hb)
    · intro i b hib u hu w hw
      rw [show u = v (i+k) from Option.mem_unique hu (hv _),
          show w = v (b+k) from Option.mem_unique hw (hv _)]
      exact hk (show i < b from hib)
  · exact fun _ hv => local_color (by linarith) hx hy (Annular.mem_collar hv).2

/-- The event used in the grid estimate keeps a collar wide enough to
be independent of every local obstruction test. -/
theorem pivotal_outer {hR : 2*T.dMax ≤ R}
    (hr : 0 < r) (hscale : 100*r ≤ R) (hδ : 0 < δ) (hm : 20*T.dMax ≤ r) (j : Fin (size r R)) :
    (quad T hR).F r δ j ⊆ outer T (center r R j) r R := by
  rw [outer, max_eq_right (by linarith : 2*r + 2*T.dMax ≤ 3*r)]
  exact pivotal_subset_block hr hscale hδ hm j

end
end PercolationRSW.Garban.Grid.QuadDisk
