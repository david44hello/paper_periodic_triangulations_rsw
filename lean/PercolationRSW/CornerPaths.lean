-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveHeadings

@[expose] public section

/-!
# Separation at the split eastern boundary

A west-to-upper-east path blocks access to the lower eastern boundary from
the north. Continue one path horizontally at the marked height and the other
downward just outside the eastern wall. The two continuations cannot meet.
No regularity of the discrete boundary is needed.
-/

namespace PercolationRSW.FiveQuad.Aim

open Garban.Grid.QuadDisk SimpleGraph
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {R : ℝ} {v w x y z : T.V}

def low (T : PeriodicTriangulation) (R : ℝ) : Set T.V :=
  {v | v ∈ side T (2*R) (east T (2*R)) ∧ (T.pos v).im < R/2}

private theorem high_ray (hR : 100*T.dMax ≤ R) (hv : v ∈ target T R 1) :
    ∃ z, 4*R ≤ (T.pos z).re ∧ ∃ p : T.G.Walk v z,
      ∀ w ∈ p.support, w = v ∨ lateral T (2*R) 1 w ∧ 3*R/4 ≤ (T.pos w).im := by
  have h₁ := hv.2 rfl
  have he : v ∈ side T (2*R) (east T (2*R)) := hv.1.1
  obtain ⟨hd, u, hu, e⟩ := Finset.mem_filter.mp he
  have ht := T.dMax_pos
  have hy := abs_le.mp (disk_bounds (by linarith) hd).2
  have hm := edge_y (Or.inr e)
  unfold east at hu
  let P (w : T.V) := lateral T (2*R) 1 w ∧ 3*R/4 ≤ (T.pos w).im
  have inside (w : T.V) (hx : 2*R < (T.pos w).re)
      (hw : |(T.pos w).im - (T.pos u).im| ≤ T.dMax) : P w := by
    rw [abs_le] at hw
    exact ⟨⟨by simpa using hx, abs_le.mpr ⟨by linarith, by linarith⟩⟩, by linarith⟩
  let f (t : ℝ) := T.pos u + ((t*(4*R) : ℝ) : ℂ)
  have hc (t) (h : t ∈ Set.Icc (0:ℝ) 1) : ∃ w, Common T (f t) w ∧ P w := by
    obtain ⟨w, hw, hx⟩ := common_extreme T (f t) (-1)
    refine ⟨w, hw, inside w ?_ ?_⟩
    · simp only [f, Complex.add_re, Complex.ofReal_re] at hx
      linarith [mul_nonneg h.1 (show 0 ≤ 4*R by linarith)]
    · simpa [f] using (Complex.abs_im_le_norm _).trans hw.near
  obtain ⟨z, hz, p, hp⟩ := follow (f := f) (by unfold f; fun_prop) (by simp [f])
    ⟨_, e.symm⟩ P (inside u hu (by simpa using ht.le)) hc
  have hx := (Complex.abs_re_le_norm _).trans hz.near
  simp only [Complex.sub_re, f, Complex.add_re, Complex.ofReal_re, abs_le] at hx
  exact ⟨z, by linarith, .cons e p, fun w hw => (List.mem_cons.mp hw).imp_right (hp _)⟩

private def lower (T : PeriodicTriangulation) (R : ℝ) (v : T.V) :=
  2*R < (T.pos v).re ∧ (T.pos v).re ≤ 2*R + 2*T.dMax ∧ (T.pos v).im ≤ R/2 + 2*T.dMax

private theorem low_ray (hR : 100*T.dMax ≤ R) (hv : v ∈ low T R) :
    ∃ z, (T.pos z).im ≤ -(4*R) ∧ ∃ p : T.G.Walk v z,
      ∀ w ∈ p.support, w = v ∨ lower T R w := by
  obtain ⟨he, h₁⟩ := hv
  obtain ⟨hd, u, hu, e⟩ := Finset.mem_filter.mp he
  have ht := T.dMax_pos
  have hx := (abs_le.mp (disk_bounds (by linarith) hd).1).2
  have hn := edge_x (Or.inr e)
  have hm := edge_y (Or.inr e)
  unfold east at hu
  let f (t : ℝ) := T.pos u - ((t*(6*R) : ℝ) : ℂ)*Complex.I
  have hc (t) (h : t ∈ Set.Icc (0:ℝ) 1) : ∃ w, Common T (f t) w ∧ lower T R w := by
    obtain ⟨w, hw, hx'⟩ := common_extreme T (f t) (-1)
    have hre := (Complex.abs_re_le_norm _).trans hw.near
    have him := (Complex.abs_im_le_norm _).trans hw.near
    simp only [f, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, abs_le] at hx' hre him
    refine ⟨w, hw, by linarith, by linarith, ?_⟩
    linarith [mul_nonneg h.1 (show 0 ≤ 6*R by linarith)]
  obtain ⟨z, hz, p, hp⟩ := follow (f := f) (by unfold f; fun_prop) (by simp [f])
    ⟨_, e.symm⟩ (lower T R) ⟨hu, by linarith, by linarith⟩ hc
  have hy := (Complex.abs_im_le_norm _).trans hz.near
  simp only [Complex.sub_im, f, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, abs_le] at hy
  exact ⟨z, by linarith, .cons e p, fun w hw => (List.mem_cons.mp hw).imp_right (hp _)⟩

theorem corner_meet (hR : 100*T.dMax ≤ R)
    (hx : x ∈ ends T R 3) (hy : y ∈ target T R 1) (hz : z ∈ low T R)
    (hw : w ∈ ends T R 2)
    (p : T.G.Walk x y) (q : T.G.Walk z w)
    (hp : ∀ v ∈ p.support, v ∈ disk T (2*R)) (hq : ∀ v ∈ q.support, v ∈ disk T (2*R)) :
    ∃ v ∈ p.support, v ∈ q.support := by
  have ht := T.dMax_pos
  have ha : T.dMax ≤ 2*R := by linarith
  change x ∈ side T (2*R) (west T (2*R)) at hx
  change w ∈ side T (2*R) (Escape T (2*R) 1) at hw
  obtain ⟨hd,u,hu,e⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,v,hv,ev⟩ := Finset.mem_filter.mp hw
  have he := edge_y (Or.inr e)
  have huv := abs_le.mp (disk_bounds ha hd).2
  obtain ⟨a, ha', pa, hpa⟩ := horizontal_ray (Or.inl rfl)
    (show 2*R < -1 * (T.pos u).re by unfold west at hu; linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩) ⟨_,e.symm⟩ (4*R)
  obtain ⟨b, hb, pb, hpb⟩ := high_ray hR hy
  obtain ⟨c, hc, qc, hqc⟩ := low_ray hR hz
  obtain ⟨d, hd', qd, hqd⟩ := vertical_ray (Or.inr rfl) hv ⟨_,ev.symm⟩ (4*R)
  let P := ((Walk.cons e pa).reverse.append p).append pb
  let Q := (qc.reverse.append q).append (Walk.cons ev qd)
  have wp (k : T.V) (hk : k ∈ P.support) :
      k ∈ p.support ∨ lateral T (2*R) (-1) k ∨
        lateral T (2*R) 1 k ∧ 3*R/4 ≤ (T.pos k).im := by
    simp only [P, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.support_cons, List.mem_cons] at hk
    rcases hk with ((rfl|hk)|hk)|hk
    · exact Or.inl p.start_mem_support
    · exact Or.inr (Or.inl (hpa k hk))
    · exact Or.inl hk
    · exact (hpb k hk).elim (fun e => Or.inl (e.symm ▸ p.end_mem_support)) (Or.inr ∘ Or.inr)
  have wq (k : T.V) (hk : k ∈ Q.support) :
      k ∈ q.support ∨ lower T R k ∨ axial T (2*R) 1 k := by
    simp only [Q, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.support_cons, List.mem_cons] at hk
    rcases hk with (hk|hk)|rfl|hk
    · exact (hqc k hk).elim (fun e => Or.inl (e.symm ▸ q.start_mem_support)) (Or.inr ∘ Or.inl)
    · exact Or.inl hk
    · exact Or.inl q.end_mem_support
    · exact Or.inr (Or.inr (hqd _ hk))
  have ph (k : T.V) (hk : k ∈ P.support) : |(T.pos k).im| ≤ 4*R := by
    rcases wp k hk with h | h | h
    · linarith [(disk_bounds ha (hp _ h)).2]
    · linarith [h.2]
    · linarith [h.1.2]
  have qh (k : T.V) (hk : k ∈ Q.support) : |(T.pos k).re| ≤ 4*R := by
    rcases wq k hk with h | h | h
    · linarith [(disk_bounds ha (hq _ h)).1]
    · rw [abs_le]; constructor <;> linarith [h.1,h.2.1]
    · linarith [(axial_far h).2]
  obtain ⟨k, hkp, hkq⟩ := strip_walks_meet (by linarith : 0 < 4*R) (by linarith : 0 < 4*R)
    P Q (by linarith) hb hc (by linarith) ph qh
  rcases wp k hkp with h | h | h <;> rcases wq k hkq with g | g | g
  · exact ⟨k,h,g⟩
  · linarith [(abs_le.mp (disk_bounds ha (hp _ h)).1).2,g.1]
  · exact (outlet_not_mem (i := 3) ha g (hp _ h)).elim
  · linarith [(abs_le.mp (disk_bounds ha (hq _ g)).1).1,h.1]
  · linarith [g.1,h.1]
  · exact (lateral_axial (Or.inl rfl) (Or.inr rfl) h g).elim
  · linarith [(abs_le.mp (disk_bounds ha (hq _ g)).1).2,h.1.1]
  · linarith [h.2,g.2.2]
  · exact (lateral_axial (Or.inr rfl) (Or.inr rfl) h.1 g).elim

end

end PercolationRSW.FiveQuad.Aim
