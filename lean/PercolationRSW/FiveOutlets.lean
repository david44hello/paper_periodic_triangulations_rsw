-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveQuad

@[expose] public section

/-! # Exterior continuations for the five-arm quadrilateral

The two east exits use separate horizontal strips. The other three exits
retain the full continuations of the quadrilateral.
-/

namespace PercolationRSW.FiveQuad

open Garban.Grid Garban.Grid.QuadDisk PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {R : ℝ}

/-- Forget the subdivision of the east side, using the order of `Quad.arc`. -/
private def sideIndex : Fin 5 → Fin 4 := ![2, 2, 3, 0, 1]

private lemma zone_outlet {i : Fin 5} {v : T.V} (hi : zone T R i v) :
    outlet T (2*R) (sideIndex i) v := by
  fin_cases i
  · exact hi.1
  · exact hi.1
  · exact hi
  · exact hi
  · exact hi

/-- The two east strips are disjoint even though they use the same outlet. -/
theorem unique_zone (hR : 100*T.dMax ≤ R) {i j : Fin 5} {v : T.V}
    (hi : zone T R i v) (hj : zone T R j v) : i = j := by
  have eq : sideIndex i = sideIndex j := by
    by_contra ne
    exact outlet_disjoint (by linarith [T.dMax_pos]) ne (zone_outlet hi) (zone_outlet hj)
  have apart (h₀ : zone T R 0 v) (h₁ : zone T R 1 v) : False := by
    have lo : |(T.pos v).im + R| ≤ R/4 := h₀.2
    have hi' : R/4 ≤ (T.pos v).im := h₁.2
    linarith [(abs_le.mp lo).2, T.dMax_pos]
  have cases' : ∀ a b : Fin 5, sideIndex a = sideIndex b →
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases cases' i j eq with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact (apart hi hj).elim
  · exact (apart hj hi).elim

private lemma zone_bounds (hR : 100*T.dMax ≤ R) {i : Fin 5} {v : T.V} (hi : zone T R i v) :
    v ∉ (domain T R).vertices ∧ 2*R < ‖T.pos v‖ := by
  have ho := zone_outlet hi
  refine ⟨outlet_not_mem (by linarith [T.dMax_pos]) ho, ?_⟩
  rcases outlet_far ho with hx | hy
  · exact hx.trans_le (Complex.abs_re_le_norm _)
  · exact hy.trans_le (Complex.abs_im_le_norm _)

theorem zone_out (hR : 100*T.dMax ≤ R) {i : Fin 5} {v : T.V} (hi : zone T R i v) :
    v ∉ (domain T R).vertices := (zone_bounds hR hi).1

theorem zone_far (hR : 100*T.dMax ≤ R) {i : Fin 5} {v : T.V} (hi : zone T R i v) :
    2*R < ‖T.pos v‖ := (zone_bounds hR hi).2

/-- The first edge changes the height by at most one mesh width, and
following the horizontal segment costs at most one more, independent of
the length of the walk. -/
private theorem east_path (hR : 100*T.dMax ≤ R) {v : T.V}
    (hv : v ∈ side T (2*R) (east T (2*R)))
    (c : ℝ) (hy : |(T.pos v).im - c| ≤ R/8) :
    ∃ z, 40*R ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z,
      ∀ y ∈ w.support, y = v ∨ (lateral T (2*R) 1 y ∧ |(T.pos y).im - c| ≤ R/4) := by
  obtain ⟨hd, u, hu, e⟩ := Finset.mem_filter.mp hv
  unfold east at hu
  let P (y : T.V) := lateral T (2*R) 1 y ∧ |(T.pos y).im - c| ≤ R/4
  have strip (y : T.V) (hx : 2*R < (T.pos y).re)
      (h : |(T.pos y).im - (T.pos u).im| ≤ T.dMax) : P y := by
    have hd' := (disk_bounds (by linarith [T.dMax_pos]) hd).2
    have he := edge_y (Or.inr e)
    rw [abs_le] at hd' hy h
    refine ⟨⟨by simpa using hx, abs_le.mpr ?_⟩, abs_le.mpr ?_⟩ <;>
      constructor <;> linarith
  let f (t : ℝ) : ℂ := T.pos u + ((t * (40*R) : ℝ) : ℂ)
  have hc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ y, Common T (f t) y ∧ P y := by
    obtain ⟨y, hy', hx⟩ := common_extreme T (f t) (-1)
    refine ⟨y, hy', strip y ?_ ?_⟩
    · simp only [f, Complex.add_re, Complex.ofReal_re] at hx
      linarith [mul_nonneg ht.1 (show 0 ≤ 40*R by linarith [T.dMax_pos])]
    · simpa [f] using (Complex.abs_im_le_norm _).trans hy'.near
  obtain ⟨z, hz, p, hp⟩ := follow (f := f) (by unfold f; fun_prop) (by simp [f]) ⟨_, e.symm⟩
    P (strip u hu (by simpa using T.dMax_nonneg)) hc
  refine ⟨z, ?_, .cons e p, fun y h => (List.mem_cons.mp h).imp_right (hp _)⟩
  have hx := (Complex.abs_re_le_norm _).trans hz.near
  simp only [Complex.sub_re, f, Complex.add_re, Complex.ofReal_re, abs_le] at hx
  exact le_trans (by linarith [T.dMax_pos]) ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Continue any prescribed exit to radius at least `40*R`. Only the
initial site may lie outside the assigned exterior zone. -/
theorem out_path (hR : 100*T.dMax ≤ R) {i : Fin 5} {v : T.V} (hv : v ∈ ends T R i) :
    ∃ z, 40*R ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z, ∀ u ∈ w.support, u = v ∨ zone T R i u := by
  have hq : 2*T.dMax ≤ 4*R := by linarith [T.dMax_pos]
  have scale : 4*R/2 = 2*R := by ring
  have full (k : Fin 4) (hk : v ∈ (quad T hq).arc k) :
      ∃ z, 40*R ≤ ‖T.pos z‖ ∧ ∃ w : T.G.Walk v z,
        ∀ u ∈ w.support, u = v ∨ outlet T (2*R) k u := by
    have h := outlet_walk hq hk (40*R)
    rw [scale] at h
    exact h
  fin_cases i
  · change v ∈ side T (2*R) (east T (2*R)) ∧ |(T.pos v).im + R| ≤ R/8 at hv
    have h := east_path hR hv.1 (-R) (by simpa using hv.2)
    simp only [sub_neg_eq_add] at h
    exact h
  · change v ∈ side T (2*R) (east T (2*R)) ∧ R/2 ≤ (T.pos v).im at hv
    obtain ⟨z, hz, w, hw⟩ := east_path hR hv.1 (T.pos v).im (by
      rw [sub_self, abs_zero]; linarith [T.dMax_pos])
    refine ⟨z, hz, w, fun u hu => (hw u hu).imp_right ?_⟩
    exact fun h => ⟨h.1, show R/4 ≤ (T.pos u).im by linarith [(abs_le.mp h.2).1, hv.2]⟩
  · refine full 3 ?_
    change v ∈ side T (4*R/2) (Escape T (4*R/2) 1)
    rw [scale]
    exact hv
  · refine full 0 ?_
    change v ∈ side T (4*R/2) (west T (4*R/2))
    rw [scale]
    exact hv
  · refine full 1 ?_
    change v ∈ side T (4*R/2) (Escape T (4*R/2) (-1))
    rw [scale]
    exact hv

end
end PercolationRSW.FiveQuad
