-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Transverse

@[expose] public section

/-!
# Gluing a single arm into two arbitrary landing windows

Two transverse paths, one at each end, connect a middle arm to two radial
crossings. We discard every site inside the inner disk outside the first
window and every site beyond the outer circle outside the last window.
The contacts still connect after discarding those sites. Thus trimming
cannot lose the landing conditions, even for R = 2r.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation
open RadialArm (event)

variable {T : PeriodicTriangulation} {x : ℂ} {r R : ℝ} {H U V : Set ℂ}
  {ω : T.V → Bool} {word : Fin 1 → Bool} {I J : Fin 1 → AngleArc}

theorem one_domain :
    ω ∈ unorderedArmEvent T H word x r R ↔ ∃ l, IsArmIn T H (word 0) x r R ω l := by
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨_, ha 0⟩
  · rintro ⟨l, h⟩
    exact ⟨fun _ => l, fun i => by rwa [Subsingleton.elim i 0],
      fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

/-- Restrict all sites outside the annulus to the prescribed windows. -/
def windows (x : ℂ) (r R : ℝ) (H U V : Set ℂ) :=
  {z | z ∈ H ∧ (‖z - x‖ < r → z ∈ U) ∧ (R ≤ ‖z - x‖ → z ∈ V)}

/-- Truncate the middle arm to end on actual sites across the two circles. -/
theorem middle_real_endpoints (hr : 4 * T.dMax ≤ r) (hR : 2 * r ≤ R) :
    unorderedArmEvent T H word x (r / 2) (2 * R) ⊆ event T H (word 0) x r R := by
  intro ω h
  have hd := T.dMax_pos
  obtain ⟨l, hl, _, hw, hc, _, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := one_domain.mp h
  have hn : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, he⟩ := walk_of_isVertexWalk l hn hw
  apply RadialArm.of_walk w (by linarith)
  · rwa [he]
  · rw [List.head_eq_getElem]
    linarith [(near_bound hu x).2]
  · rw [List.getLast_eq_getElem]
    linarith [(near_bound hv x).1]

/-- A path between allowed sites can be trimmed while keeping both
landing arcs, if all its sites outside the annulus respect those arcs. -/
theorem splice_windows (hr : 0 < r) (hR : 2 * r ≤ R)
    (hU : U ⊆ H) (hV : V ⊆ H)
    (hm : ω ∈ event T H (word 0) x r R)
    (hi : ω ∈ event T U (word 0) x r (2 * r))
    (ho : ω ∈ event T V (word 0) x (R / 2) R)
    (hc : ω ∈ transverse T H (word 0) x r)
    (hd : ω ∈ transverse T H (word 0) x (R / 2)) :
    ω ∈ event T (windows x r R H U V) (word 0) x r R := by
  classical
  obtain ⟨l, hl, ⟨_, _, wl, cl, intl, _⟩, hl₀, hl₁⟩ := RadialArm.witness hi
  obtain ⟨k, hk, ⟨_, _, wk, ck, intk, _⟩, hk₀, hk₁⟩ := RadialArm.witness ho
  obtain ⟨m, hm, ⟨_, _, wm, cm, intm, _⟩, hm₀, hm₁⟩ := RadialArm.witness hm
  obtain ⟨C, _, wC, cC, iC, hitC⟩ := hc
  obtain ⟨D, _, wD, cD, iD, hitD⟩ := hd
  obtain ⟨a, hal, haC⟩ := hitC l hl wl (fun z hz => hU (cl z hz).2) hl₀ hl₁
  obtain ⟨b, hbm, hbC⟩ := hitC m hm wm (fun z hz => (cm z hz).2) hm₀ (hR.trans hm₁)
  obtain ⟨u, hum, huD⟩ := hitD m hm wm (fun z hz => (cm z hz).2)
    (hm₀.trans_le (by linarith)) (by linarith)
  obtain ⟨v, hvk, hvD⟩ := hitD k hk wk (fun z hz => hV (ck z hz).2) hk₀ (by linarith)
  let W := windows x r R H U V
  let τ := fun y => if T.pos y ∈ W then ω y else !(word 0)
  have inside {y : T.V} (hh : T.pos y ∈ H) (hy : ω y = word 0) (hy₁ : r ≤ ‖T.pos y - x‖)
      (hy₂ : ‖T.pos y - x‖ < R) : τ y = word 0 :=
    (ite_eq_left (show T.pos y ∈ W from
      ⟨hh, fun h => (hy₁.not_gt h).elim, fun h => (hy₂.not_ge h).elim⟩)).trans hy
  have onC : ∀ z ∈ C, T.pos z ∈ H → τ z = word 0 := by
    intro z hz hh
    obtain ⟨h, h₁, h₂⟩ := cC z hz
    exact inside hh h h₁ (h₂.trans_le hR)
  have onD : ∀ z ∈ D, T.pos z ∈ H → τ z = word 0 := by
    intro z hz hh
    obtain ⟨h, h₁, h₂⟩ := cD z hz
    exact inside hh h (by linarith) (by linarith)
  have left : Link T τ (word 0) l[0] a := by
    refine link_of_middle wl ?_ (List.getElem_mem _) hal ?_ (onC _ haC (hU (cl a hal).2))
    · intro i hi hj
      have h := intl i hi hj
      exact inside (hU (cl _ (List.getElem_mem _)).2) (cl _ (List.getElem_mem _)).1 h.1 (h.2.trans_le hR)
    · have h := cl l[0] (List.getElem_mem _)
      have hW : T.pos l[0] ∈ W := ⟨hU h.2, fun _ => h.2, fun he => by exfalso; linarith⟩
      exact (ite_eq_left hW).trans h.1
  have mid : Link T τ (word 0) b u := by
    refine link_of_middle wm ?_ hbm hum (onC _ hbC (cm b hbm).2) (onD _ huD (cm u hum).2)
    intro i hi hj
    exact inside (cm _ (List.getElem_mem _)).2 (cm _ (List.getElem_mem _)).1 (intm i hi hj).1 (intm i hi hj).2
  have right : Link T τ (word 0) v k[k.length - 1] := by
    refine link_of_middle wk ?_ hvk (List.getElem_mem _) (onD _ hvD (hV (ck v hvk).2)) ?_
    · intro i hi hj
      have h := intk i hi hj
      exact inside (hV (ck _ (List.getElem_mem _)).2) (ck _ (List.getElem_mem _)).1 (by linarith [h.1]) h.2
    · have h := ck k[k.length - 1] (List.getElem_mem _)
      have hW : T.pos k[k.length - 1] ∈ W :=
        ⟨hV h.2, fun he => by exfalso; linarith, fun _ => h.2⟩
      exact (ite_eq_left hW).trans h.1
  have lC := link_of_middle wC (fun i hi hj => onC _ (List.getElem_mem _) (iC i hi hj))
    haC hbC (onC _ haC (hU (cl a hal).2)) (onC _ hbC (cm b hbm).2)
  have lD := link_of_middle wD (fun i hi hj => onD _ (List.getElem_mem _) (iD i hi hj))
    huD hvD (onD _ huD (cm u hum).2) (onD _ hvD (hV (ck v hvk).2))
  have hfull := (((left.trans lC).trans mid).trans lD).trans right
  obtain ⟨path, hp⟩ := hfull
  have hgood : ∀ z ∈ path.support, ω z = word 0 ∧ T.pos z ∈ W := by
    intro z hz
    have he := hp z hz
    dsimp [τ] at he
    split at he
    · exact ⟨he, by assumption⟩
    · cases h : word 0 <;> simp [h] at he
  exact RadialArm.of_walk path (by linarith) hgood hl₀ hk₁

/-- Extract an arm with constrained head and last sites. -/
theorem window_endpoints (h : ω ∈ event T (windows x r R H U V) (word 0) x r R) :
    ∃ a : Fin 1 → List T.V, (∀ i, IsArmIn T H (word i) x r R ω (a i)) ∧
      (∀ i k, i ≠ k → ∀ z ∈ a i, z ∉ a k) ∧
      (∀ i, ∀ z ∈ (a i).head?, T.pos z ∈ U) ∧
      (∀ i, ∀ z ∈ (a i).getLast?, T.pos z ∈ V) := by
  obtain ⟨l, ⟨hl, hn, hw, hc, hint, hs, he⟩, hi, ho⟩ := h
  refine ⟨fun _ => l, ?_, fun i j h => (h (Subsingleton.elim _ _)).elim,
    fun _ z hz => (hc z (List.mem_of_mem_head? hz)).2.2.1 (hi z hz),
    fun _ z hz => (hc z (List.mem_of_mem_getLast? hz)).2.2.2 (ho z hz)⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact ⟨hl, hn, hw, fun z hz => ⟨(hc z hz).1, (hc z hz).2.1⟩, hint, hs, he⟩

end PercolationRSW.Annular
