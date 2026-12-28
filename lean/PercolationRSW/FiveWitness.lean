-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveOutlets
public import PercolationRSW.FiveOrder
public import PercolationRSW.RadialArm
public import PercolationRSW.AnnularBlocks

@[expose] public section

/-!
# From a switching site to a buffered five-arm event

Continue each arm into its own exterior zone. The new colors agree with
the original configuration throughout the observed collar. After trimming
at radius `32 * R` about the covering center, the actual last vertices
still lie in their respective zones, where their angles are ordered.
-/

namespace PercolationRSW.FiveQuad

open SimpleGraph FiveArmSwitch Garban.Grid.QuadDisk
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {ω : T.V → Bool} {v : T.V} {y : ℂ}

/-- Assign the designated color to each exterior zone. -/
def recolor (T : PeriodicTriangulation) (R : ℝ) (ω : T.V → Bool) (u : T.V) : Bool :=
  if h : ∃ i, zone T R i u then word5Poly (Classical.choose h) else ω u

/-- The observed collar falls strictly short of every recolored site. -/
theorem recolor_collar (hR : 100*T.dMax ≤ R) (hy : ‖y‖ ≤ R/4)
    (hv : v ∈ Annular.collar T y r R) : ω v = recolor T R ω v := by
  unfold recolor
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    have ht := norm_add_le (T.pos v - y) y
    rw [sub_add_cancel] at ht
    linarith [zone_far hR hi, (Annular.mem_collar hv).2, T.dMax_pos]
  next => rfl

/-- Extend from the neighbor of the switching site, omitting the site
itself. The cut preserves membership in the original arm or its own zone. -/
theorem extend_arm (hR : 100*T.dMax ≤ R) (hr : 4*T.dMax ≤ r) (hrR : r ≤ 32*R)
    (hy : ‖y‖ ≤ R/4) (hv : ‖T.pos v - y‖ < r/2) {i : Fin 5} {L : List T.V}
    (ha : Arm (domain T R) ω v (word5Poly i) (ends T R i) L) :
    ∃ l, IsArmIn T Set.univ (word5Poly i) y r (32*R) (recolor T R ω) l ∧
      (∀ u ∈ l, u ∈ L ∨ zone T R i u) ∧
      (∀ u ∈ l.head?, ‖T.pos u - y‖ < r) ∧
      ∀ u ∈ l.getLast?, zone T R i u ∧ 32*R ≤ ‖T.pos u - y‖ := by
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk L ha.ne ha.primal
  obtain ⟨z, hz, q, hq⟩ := out_path hR ha.last
  let S : Set T.V := {u | u ∈ L ∨ zone T R i u}
  have hs (u : T.V) (hu : u ∈ (p.append q).support) : u ∈ S := by
    rcases (Walk.mem_support_append_iff p q).mp hu with h | h
    · exact Or.inl (hp ▸ h)
    · rcases hq u h with rfl | hu'
      · exact Or.inl (List.getLast_mem ha.ne)
      · exact Or.inr hu'
  have hcol (u : T.V) (hu : u ∈ (p.append q).support) :
      recolor T R ω u = word5Poly i ∧ T.pos u ∈ T.pos '' S := by
    refine ⟨?_, Set.mem_image_of_mem _ (hs u hu)⟩
    unfold recolor
    split
    next h =>
      have he := Classical.choose_spec h
      rcases hs u hu with hl | hi
      · exact (zone_out hR he (ha.inside u hl)).elim
      · exact congrArg word5Poly (unique_zone hR he hi)
    next h =>
      exact (hs u hu).elim (ha.color u) (fun hi => (h ⟨i, hi⟩).elim)
  have h₀ : ‖T.pos (L.head ha.ne) - y‖ < r := by
    have ht := norm_add_le (T.pos (L.head ha.ne) - T.pos v) (T.pos v - y)
    rw [sub_add_sub_cancel] at ht
    linarith [T.edge_dist_le_dMax ha.adj.symm, T.dMax_pos]
  have h₁ : 32*R ≤ ‖T.pos z - y‖ := by
    have ht := norm_add_le (T.pos z - y) y
    rw [sub_add_cancel] at ht
    linarith [T.dMax_pos]
  obtain ⟨l, ⟨hn, hd, hw, hc, hint, hfirst, hlast⟩, hinner, houter⟩ :=
    RadialArm.of_walk (p.append q) hrR hcol h₀ h₁
  have hsub (u : T.V) (hu : u ∈ l) : u ∈ S := by
    obtain ⟨b, hb, he⟩ := (hc u hu).2
    exact T.pos_injective he ▸ hb
  refine ⟨l, ⟨hn, hd, hw, fun u hu => ⟨(hc u hu).1, trivial⟩, hint, hfirst, hlast⟩,
    hsub, hinner, fun u hu => ⟨?_, houter u hu⟩⟩
  rcases hsub u (List.mem_of_mem_getLast? hu) with hl | he
  · obtain ⟨hx, hy'⟩ := disk_bounds (a := 2*R) (by linarith [T.dMax_pos]) (ha.inside u hl)
    exfalso
    linarith [Complex.norm_le_abs_re_add_abs_im (T.pos u), norm_sub_le (T.pos u) y,
      houter u hu, T.dMax_pos]
  · exact he

/-- The same recoloring works for any admissible covering center. Start
the cyclic enumeration with the upper of the two eastern arms. -/
theorem switch_arms (hR : 100*T.dMax ≤ R) (hr : 4*T.dMax ≤ r) (hrR : r ≤ 32*R)
    (hw : ω ∈ switchEvent (domain T R) (ends T R) true v)
    (hy : ‖y‖ ≤ R/4) (hv : ‖T.pos v - y‖ < r/2) :
    recolor T R ω ∈ armEvent T word5Poly y r (32*R) := by
  obtain ⟨a, ha⟩ := hw
  choose l hl hs _ he using fun i => extend_arm hR hr hrR hy hv (ha.arm i)
  have hn (i) : l i ≠ [] := List.ne_nil_of_length_pos (by have := (hl i).choose; omega)
  let z (i) := (l i).getLast (hn i)
  have hz (i) : z i ∈ (l i).getLast? := List.getLast?_eq_some_getLast (hn i)
  have ho := ordered hR hy (v := z) (fun i => (he i _ (hz i)).1)
    (fun i => (he i _ (hz i)).2)
  have disj (i j : Fin 5) (hij : i ≠ j) (u : T.V) (hi : u ∈ l i) (hj : u ∈ l j) : False := by
    rcases hs i u hi with hi | hi <;> rcases hs j u hj with hj | hj
    · exact ha.disj i j hij u hi hj
    · exact zone_out hR hj ((ha.arm i).inside u hi)
    · exact zone_out hR hi ((ha.arm j).inside u hj)
    · exact hij (unique_zone hR hi hj)
  refine ⟨fun i => l (i+1), 1, fun i => hl (i+1), ?_, ?_⟩
  · exact fun i j hij => disj _ _ (fun e => hij (add_right_cancel e))
  · intro i j hij u hu w hw
    rw [show u = z (i+1) from Option.mem_unique hu (hz _),
        show w = z (j+1) from Option.mem_unique hw (hz _)]
    exact ho (show i < j from hij)

/-- A nearby switching site certifies the five-arm block on the observed
annulus, with the ordered continuation witnessed at radius `32 * R`. -/
theorem switch_block {T : PeriodicTriangulation} {r R : ℝ}
    (hR : 100*T.dMax ≤ R) (hr : 4*T.dMax ≤ r) (h : 40*r ≤ R)
    {ω : T.V → Bool} {v : T.V}
    (hw : ω ∈ FiveArmSwitch.switchEvent (domain T R) (ends T R) true v)
    (hv : ‖T.pos v‖ < R/10) {y : ℂ} (hy : ‖T.pos v - y‖ < r/2) :
    ω ∈ Annular.block y (armEvent T word5Poly y) r R := by
  have hy' : ‖y‖ ≤ R/4 := by
    have ht := norm_sub_le (T.pos v) (T.pos v - y)
    rw [sub_sub_cancel] at ht
    linarith [T.dMax_pos]
  intro _
  refine ⟨r, 32*R, le_rfl, by linarith [T.dMax_pos], recolor T R ω, ?_, ?_⟩
  · exact switch_arms hR hr (by linarith [T.dMax_pos]) hw hy' hy
  · exact fun _ hu => recolor_collar hR hy' hu

end
end PercolationRSW.FiveQuad
