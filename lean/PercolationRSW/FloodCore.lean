-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.JoinedSwitch
public import PercolationRSW.SwitchArrival
public import PercolationRSW.LocalSwitch

@[expose] public section

/-!
# A single exploration from below

Use the white cluster in a square with a narrow downward extension.
A black horizontal test bounds the height of the entire cluster. For
every crossing of the rim, all sites on the way down from above it
are fresh until the first contact.
-/

namespace PercolationRSW.FiveQuad.Pool

open MeasureTheory SimpleGraph PeriodicTriangulation SwitchProbability
open SwitchConstruction SwitchArrival FiveArmSwitch Aim
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {r R : ℝ} {o : ℂ} {ω ξ : T.V → Bool}
  {u v w z : T.V} {K : Finset T.V}

def budget : Budget := ⟨256,1/4096,16,by norm_num,by norm_num⟩

def cell (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (z : T.V) :=
  (|X T o z| ≤ 11*r/10 ∧ |Y T o z| ≤ 12*r/10) ∨
  (|X T o z| ≤ r/4 ∧ -(44*r/10) ≤ Y T o z ∧ Y T o z ≤ 0)

def region (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) :=
  induced T ((T.ballVertsFinset o (6*r)).filter (cell T o r))

def seeds (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) : Set T.V :=
  {z | Y T o z ≤ -(425*r/100)}

def wet (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (ω : T.V → Bool) :=
  Flood.cluster (region T o r) (seeds T o r) false ω

def seen (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (K : Finset T.V) :=
  Flood.seen (region T o r) (seeds T o r) K

theorem norm_le (T : PeriodicTriangulation) (o : ℂ) (z : T.V) :
    ‖T.pos z - o‖ ≤ |X T o z| + |Y T o z| := Complex.norm_le_abs_re_add_abs_im _

theorem cell_bounds (h : cell T o r z) (hr : 0 < r) :
    |X T o z| ≤ 11*r/10 ∧ ‖T.pos z-o‖ ≤ 6*r := by
  rcases h with ⟨hx,hy⟩ | ⟨hx, hy, hh⟩
  · exact ⟨hx, by linarith [norm_le T o z]⟩
  · have ht := norm_le T o z
    rw [abs_of_nonpos hh] at ht
    constructor <;> linarith

theorem in_region (hr : 0 < r) (hn : ∃ w, T.G.Adj z w) (h : cell T o r z) :
    z ∈ (region T o r).vertices := by
  obtain ⟨w, hw⟩ := hn
  exact Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ hw (cell_bounds h hr).2,h⟩

theorem at_site (h : z ∈ (region T o r).vertices) : cell T o r z :=
  (Finset.mem_filter.mp h).2

theorem ball_has_edge {a : ℝ} (h : z ∈ T.ballVertsFinset o a) : ∃ w, T.G.Adj z w := by
  unfold ballVertsFinset at h
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at h
  obtain ⟨⟨d, _, f, _, j, _, hj⟩, _⟩ := h
  rw [← hj, ← T.shiftF_verts]
  exact ⟨_, T.tri_adj (T.shiftF d f) j (j+1) (by fin_cases j <;> decide)⟩

theorem edge_of_region (h : z ∈ (region T o r).vertices) : ∃ w, T.G.Adj z w :=
  ball_has_edge (Finset.mem_filter.mp h).1

theorem near (hr : 100*T.dMax ≤ r) (hR : 2560*r ≤ R) (ho : ‖o‖ ≤ R/100)
    (hn : ∃ w, T.G.Adj z w) (h : ‖T.pos z-o‖ ≤ 6*r) :
    z ∈ (domain T R).vertices ∧ ‖T.pos z‖ ≤ R ∧ z ∉ low T R := by
  have hd := T.dMax_pos
  have ht := norm_add_le (T.pos z-o) o
  rw [sub_add_cancel] at ht
  have hz : ‖T.pos z‖ ≤ R := by linarith
  have hx := (Complex.abs_re_le_norm _).trans hz
  refine ⟨Garban.Grid.QuadDisk.square_subset (by linarith) hn (by linarith)
    ((Complex.abs_im_le_norm _).trans (by linarith)), hz, ?_⟩
  intro h
  obtain ⟨_, v, hv, e⟩ := Finset.mem_filter.mp h.1
  change 2*R < (T.pos v).re at hv
  linarith [(Garban.Grid.QuadDisk.edge_x (Or.inr e)).1, (abs_le.mp hx).2]

theorem stepY (e : T.G.Adj z v) (o : ℂ) : Y T o z ≤ Y T o v + T.dMax := by
  unfold Y
  rw [Complex.sub_im, Complex.sub_im]
  linarith [Garban.Grid.QuadDisk.edge_y (Or.inr e)]

/-- The first black rectangle is below the horizontal access from both
sides. Its cost is used only to estimate the law of the white cluster. -/
def lid (o : ℂ) (r : ℝ) := horizontal o (-(14*r/10)) (14*r/10) (-(28*r/100)) (-(18*r/100))

def capSites (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) :=
  (T.ballVertsFinset o (6*r)).filter fun z =>
    |X T o z| ≤ 15*r/10 ∧ -(3*r/10) ≤ Y T o z ∧ Y T o z ≤ -(16*r/100)

def cap (T : PeriodicTriangulation) (o : ℂ) (r : ℝ) (hr : 0 < r) : Trial T budget r where
  fresh := capSites T o r
  boxes := [lid o r]
  count := by simp [budget]
  fit := by
    intro B h
    obtain rfl := List.mem_singleton.mp h
    norm_num [Fits, budget, lid, horizontal]
    constructor <;> linarith

theorem cap_height (hr : 100*T.dMax ≤ r) (hp : 0 < r)
    (hs : ω ∈ (cap T o r hp).success true) (hz : z ∈ wet T o r ω) :
    Y T o z ≤ -(16*r/100) := by
  obtain ⟨ξ,hξ,agree⟩ := hs
  obtain ⟨a,b,p,ha,hb,hp'⟩ := horizontal_walk (T := T) (o := o)
    (l := -(14*r/10)) (h := 14*r/10) (b := -(28*r/100)) (t := -(18*r/100))
    (by linarith) (by linarith) (c := true) (ξ := ξ) (hξ _ (List.mem_singleton.mpr rfl))
  have hne : a ≠ b := by rintro rfl; linarith [T.dMax_pos]
  have hh (v) (hv : v ∈ p.support) : -(3*r/10) ≤ Y T o v ∧ Y T o v ≤ -(16*r/100) := by
    obtain ⟨_,_,h₁,h₂⟩ := (hp' v hv).1
    constructor <;> linarith
  have black (v) (hv : v ∈ p.support) : ω v = true := by
    obtain ⟨h₁,h₂,_⟩ := (hp' v hv).1
    have hx : |X T o v| ≤ 15*r/10 := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨u,e⟩ := neighbor p hne hv
    have ht := norm_le T o v
    rw [abs_of_nonpos (by linarith [(hh v hv).2] : Y T o v ≤ 0)] at ht
    have hm := T.mem_ballVertsFinset_of_adj o (6*r) e (by linarith [(hh v hv).1])
    exact (agree v (Finset.mem_filter.mpr ⟨hm,hx,hh v hv⟩)).symm.trans (hp' v hv).2
  by_contra! hn
  obtain ⟨u,hu,q,hq⟩ := Flood.mem_cluster.mp hz
  change Y T o u ≤ -(425*r/100) at hu
  change T.G.Walk z u at q
  obtain ⟨v,hv,hv'⟩ := meet p q.reverse (l := -(11*r/10)) (h := 11*r/10) (o := o)
    (b := -(3*r/10)) (t := -(16*r/100)) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hn.le hh (by
      rw [Walk.support_reverse]
      intro v hv
      simpa using abs_le.mp (cell_bounds (at_site (hq v (List.mem_reverse.mp hv)).1) hp).1)
  rw [Walk.support_reverse, List.mem_reverse] at hv'
  exact (by decide : true ≠ false) ((black v hv).symm.trans (hq v hv').2.2)

end

end PercolationRSW.FiveQuad.Pool
