-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.OneArmJoin

@[expose] public section

/-!
# Contact with an annular circuit without boundary clearance

An arm whose actual first and last sites cross the two radii meets a circuit
even when the radii agree exactly. We also allow the two endpoints of a walk
to be unavailable, provided we connect two available sites of that walk.
-/

namespace PercolationRSW.Annular

variable {T : PeriodicTriangulation} {x : ℂ} {r R : ℝ} {c : Bool} {ω : T.V → Bool}
  {l : List T.V} {u v : T.V}

theorem link_of_middle (hw : IsVertexWalk T.G l)
    (hc : ∀ i : ℕ, 0 < i → ∀ hi : i + 1 < l.length, ω l[i] = c)
    (hu : u ∈ l) (hv : v ∈ l) (hcu : ω u = c) (hcv : ω v = c) : Link T ω c u v := by
  have ordered (a b : ℕ) (ha : a < l.length) (hb : b < l.length) (hab : a ≤ b)
      (hca : ω l[a] = c) (hcb : ω l[b] = c) : Link T ω c l[a] l[b] := by
    induction b, hab using Nat.le_induction with
    | base => exact ⟨.nil, by simpa using hca⟩
    | succ b hab ih =>
      have hb' : b < l.length := by omega
      have he : ω l[b] = c := by
        by_cases he : a = b
        · subst b; exact hca
        exact hc b (by omega) hb
      refine (ih hb' he).trans ?_
      exact ⟨.cons (hw b hb) .nil, by simp [he, hcb]⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rcases le_total i j with h | h
  · exact ordered i j hi hj h hcu hcv
  · exact (ordered j i hj hi h hcv hcu).symm

/-- The sites of a circuit form a connected set. Any primal walk from inside
to outside has a site in this set. No strict gap between the radii is needed. -/
theorem circuit_contacts (h : ω ∈ AnnulusCircuitEvent T c x r R) :
    ∃ cyc : List T.V, 2 ≤ cyc.length ∧ IsVertexWalk T.G cyc ∧
      (∀ v ∈ cyc, ω v = c ∧ r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R) ∧
      ∀ (l : List T.V) (hl : 2 ≤ l.length), IsVertexWalk T.G l →
        ‖T.pos l[0] - x‖ < r → R ≤ ‖T.pos l[l.length - 1] - x‖ →
        ∃ z ∈ l, z ∈ cyc := by
  obtain ⟨cyc, hclen, _, hcadj, hccol, hsep⟩ := h
  refine ⟨cyc, by omega, ?_, hccol, ?_⟩
  · intro i hi
    simpa only [Nat.mod_eq_of_lt hi] using hcadj ⟨i, by omega⟩
  intro l hlen hwalk hstart hend
  let pts := l.map T.pos
  have hpts : 2 ≤ pts.length := by simpa [pts] using hlen
  let γ := plCurve pts
  have h₀ : γ 0 ∈ openDisk x r := by
    change ‖plCurve pts 0 - x‖ < r
    rw [plCurve_zero pts hpts]
    simpa [pts] using hstart
  have h₁ : γ 1 ∉ openDisk x R := by
    change ¬ ‖plCurve pts 1 - x‖ < R
    rw [not_lt, plCurve_one pts hpts]
    simpa [pts] using hend
  obtain ⟨t, ht, i, hcy⟩ := hsep γ (plCurve_continuousOn pts hpts) h₀ h₁
  obtain ⟨k, hk, hl⟩ := plCurve_mem_seg pts hpts ht
  have hk' : k + 1 < l.length := by simpa [pts] using hk
  have hl' : γ t ∈ closedSeg (T.pos l[k]) (T.pos l[k+1]) := by
    simpa [γ, pts] using hl
  by_contra! hd
  have ne (a b : T.V) (ha : a ∈ l) (hb : b ∈ cyc) : a ≠ b := by
    rintro rfl
    exact hd a ha hb
  have hn := fun {b} => ne l[k] b (List.getElem_mem _)
  have hm := fun {b} => ne l[k+1] b (List.getElem_mem hk')
  have hi : cyc[i.val] ∈ cyc := List.getElem_mem _
  have hj := List.getElem_mem (l := cyc) (Nat.mod_lt (i.val + 1) (by omega))
  exact Set.disjoint_left.mp
    (T.disjoint_closedSeg_of_disjoint_endpoints (hwalk k hk') (hcadj i)
      (hn hi) (hn hj) (hm hi) (hm hj)) hl' hcy

end PercolationRSW.Annular
