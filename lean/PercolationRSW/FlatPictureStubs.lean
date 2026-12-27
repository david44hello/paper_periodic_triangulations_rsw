-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatBelt

@[expose] public section

/-!
# The finite part of a flat strip and its boundary contacts
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Reroute PeriodicTriangulation
open Square (blend flip_segment)
open scoped Classical

variable {T : PeriodicTriangulation} (D : Strip T) {u v w : T.V} {x y z p : ℂ}

/-- Isolated vertices need not belong to any triangle. Only incident
vertices can occur on a crossing, and these have finite support. -/
def live : Set T.V := {v | v ∈ D.belt ∧ ∃ w, T.G.Adj v w}

theorem live_finite : D.live.Finite := by
  apply (T.ballVertsFinset 0 (2*D.M)).finite_toSet.subset
  rintro u ⟨⟨ha,hb,hc,hd⟩,v,e⟩
  refine T.mem_ballVertsFinset_of_adj _ _ e ?_
  rw [sub_zero]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_pos (show 0 < (T.pos u).re by linarith [D.left,D.pos]),
    abs_of_pos (show 0 < (T.pos u).im by linarith [D.bottom,D.pos])]
  unfold b GuardAnnuli.outer at hb
  linarith [D.top,D.pos,D.shift.1,T.dMax_pos]

theorem entry_live : D.entry ⊆ D.live := by
  rintro v ⟨h,u,e,_⟩
  exact ⟨h,u,e⟩

theorem exit_live : D.exitSites ⊆ D.live := by
  rintro v ⟨h,u,e,_⟩
  exact ⟨h,u,e⟩

theorem crossing_live {l : List T.V} (h : Crossing D.domain l) :
    ∀ v ∈ l, v ∈ D.live := by
  intro v hv
  have hmem := h.inside _ hv
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
  cases i with
  | zero =>
    obtain ⟨u,hu,he⟩ := h.start
    have eq : l[0] = u := by
      cases l with
      | nil => contradiction
      | cons a l => exact Option.some.inj he
    exact eq.symm ▸ D.entry_live hu
  | succ i => exact ⟨hmem,_,(h.walk i hi).1.symm⟩

/-- The closed rectangle, including both free edges. -/
def area : Set ℂ := {z | D.a ≤ z.re ∧ z.re ≤ D.b ∧ D.c ≤ z.im ∧ z.im ≤ D.d}

def bank (side : Bool) : ℂ := ⟨D.b, if side then D.c else D.d⟩

theorem ab : D.a < D.b := by
  have h : D.a + 20*T.dMax ≤ D.b := D.deep
  linarith [T.dMax_pos]

theorem cd : D.c < D.d := by linarith [D.wide,T.dMax_pos]

variable {D}

lemma first_mem (x y : ℂ) : x ∈ closedSeg x y :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

lemma last_mem (x y : ℂ) : y ∈ closedSeg x y := flip_segment (first_mem y x)

lemma seg_cases (hz : z ∈ closedSeg x y) :
    z = x ∨ z = y ∨ z ∈ openSeg x y := by
  obtain ⟨t, ht, ht', e⟩ := hz
  rcases ht.eq_or_lt with e₀ | h₀
  · left
    simpa [← e₀] using e
  rcases ht'.eq_or_lt with e₁ | h₁
  · right; left
    simpa [e₁] using e
  exact Or.inr (Or.inr ⟨_, h₀, h₁, e⟩)

lemma open_closed (hz : z ∈ openSeg x y) : z ∈ closedSeg x y := by
  obtain ⟨t, ht, ht', e⟩ := hz
  exact ⟨t, ht.le, ht'.le, e⟩

lemma collapsed (hz : z ∈ closedSeg x x) : z = x := by
  obtain ⟨t, _, _, rfl⟩ := hz
  push_cast
  ring

lemma seg_connected (x y : ℂ) : IsPreconnected (closedSeg x y) := by
  let f (t : ℝ) := ((1-t : ℝ) : ℂ)*x + (t : ℂ)*y
  have h : closedSeg x y = f '' Set.Icc (0 : ℝ) 1 := by
    ext z
    exact ⟨fun ⟨t,a,b,e⟩ => ⟨t,⟨a,b⟩,e.symm⟩,fun ⟨t,⟨a,b⟩,e⟩ => ⟨t,a,b,e.symm⟩⟩
  rw [h]
  exact isPreconnected_Icc.image f (by unfold f; fun_prop)

lemma open_rev (x y : ℂ) : openSeg x y = openSeg y x := by
  have aux (x y : ℂ) : openSeg x y ⊆ openSeg y x := by
    rintro _ ⟨t,ht,ht',rfl⟩
    refine ⟨1-t,by linarith,by linarith,?_⟩
    push_cast; ring
  exact Set.Subset.antisymm (aux _ _) (aux _ _)

private lemma strict_mix {r a b t : ℝ} (ha : r < a) (hb : r ≤ b)
    (ht : 0 ≤ t) (ht' : t < 1) : r < (1-t)*a + t*b := by
  linarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr ht'), mul_le_mul_of_nonneg_left hb ht]

lemma wall_seg (hx : D.wall x) (hy : D.wall y) (hz : z ∈ closedSeg x y) : D.wall z := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  rcases ht'.eq_or_lt with e|h
  · simpa [e] using hy
  unfold wall
  simp only [Complex.add_im, Complex.im_ofReal_mul]
  exact ⟨strict_mix hx.1 hy.1.le ht h, by
    linarith [strict_mix (neg_lt_neg hx.2) (neg_le_neg hy.2.le) ht h]⟩

lemma between_seg (hx : D.a < x.re ∧ x.re < D.b) (hy : D.a ≤ y.re ∧ y.re ≤ D.b)
    (hz : z ∈ closedSeg x y) (hne : z ≠ y) : D.a < z.re ∧ z.re < D.b := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  have h : t < 1 := lt_of_le_of_ne ht' (by rintro rfl; simp at hne)
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  exact ⟨strict_mix hx.1 hy.1 ht h, by
    linarith [strict_mix (neg_lt_neg hx.2) (neg_le_neg hy.2) ht h]⟩

lemma edge_inside (ha : D.graph.Adj u v) (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    D.wall z ∧ D.a < z.re ∧ z.re < D.b := by
  obtain ⟨_,⟨a,b,h⟩,c,d,k⟩ := ha
  refine ⟨wall_seg h k hz,?_⟩
  by_cases e : z = T.pos v
  · exact e.symm ▸ And.intro c d
  exact between_seg ⟨a,b⟩ ⟨c.le,d.le⟩ hz e

private lemma contact {r : ℝ} (hx : x.re < r) (hy : r < y.re) :
    ∃ p ∈ openSeg x y, p.re = r := by
  have hd := sub_pos.mpr (hx.trans hy)
  let t := (r-x.re)/(y.re-x.re)
  refine ⟨blend x y t, ⟨t,div_pos (sub_pos.mpr hx) hd,
    (div_lt_one hd).mpr (sub_lt_sub_right hy _),rfl⟩,?_⟩
  simp only [blend,Complex.add_re,Complex.re_ofReal_mul]
  have he : t*(y.re-x.re) = r-x.re := div_mul_cancel₀ _ hd.ne'
  linarith

/-- A vertex carries a constant stub unless it is an entry or exit.
A nonconstant stub stops on an omitted edge with its far endpoint
strictly outside the rectangle. -/
structure Stub (D : Strip T) (u : T.V) (p : ℂ) : Prop where
  base : u ∈ D.belt
  edge : p = T.pos u ∨ ∃ v, T.G.Adj u v ∧ v ∉ D.belt ∧ p ∈ openSeg (T.pos u) (T.pos v)
  wall : D.wall p
  enters : u ∈ D.entry → p.re = D.a
  exits : u ∈ D.exitSites → p.re = D.b
  plain : u ∉ D.entry → u ∉ D.exitSites → p = T.pos u

/-- The intersection for a specified witness, even when another
witness is used to draw the stub at this exit. -/
theorem exit_contact (hu : u ∈ D.exitSites) (e : T.G.Adj u v)
    (hw : D.wall (T.pos v)) (hb : D.b < (T.pos v).re) :
    ∃ p, Stub D u p ∧ ‖T.pos v - p‖ ≤ T.dMax := by
  obtain ⟨p,hp,he⟩ := contact hu.1.2.1 hb
  refine ⟨p,⟨hu.1,Or.inr ⟨v,e,fun h => hb.not_ge h.2.1.le,hp⟩,
    wall_seg hu.1.2.2 hw (open_closed hp),?_,fun _ => he,fun _ h => (h hu).elim⟩,
    (Annular.edge_near e (open_closed hp)).2⟩
  exact fun h => (Set.disjoint_left.mp D.domain.separate h hu).elim

theorem exists_stub (hu : u ∈ D.belt) : ∃ p, Stub D u p := by
  by_cases h : u ∈ D.entry
  · obtain ⟨v,e,hw,ha⟩ := h.2
    obtain ⟨p,hp,he⟩ := contact ha hu.1
    refine ⟨p,hu,Or.inr ⟨v,e,fun h => ha.not_ge h.1.le,by rwa [open_rev]⟩,
      wall_seg hw hu.2.2 (open_closed hp),fun _ => he,?_,fun hn => (hn h).elim⟩
    exact fun ho => (Set.disjoint_left.mp D.domain.separate h ho).elim
  by_cases k : u ∈ D.exitSites
  · obtain ⟨v,e,hw,hb⟩ := k.2
    obtain ⟨p,hp,_⟩ := exit_contact k e hw hb
    exact ⟨p,hp⟩
  exact ⟨T.pos u,hu,Or.inl rfl,hu.2.2,fun a => (h a).elim,fun a => (k a).elim,fun _ _ => rfl⟩

namespace Stub

theorem near (s : Stub D u p) : ‖T.pos u - p‖ ≤ T.dMax := by
  rcases s.edge with rfl | ⟨v,e,_,hp⟩
  · simpa using T.dMax_pos.le
  exact (Annular.edge_near e (open_closed hp)).1

theorem bounds (s : Stub D u p) : D.a ≤ p.re ∧ p.re ≤ D.b := by
  by_cases h : u ∈ D.entry
  · rw [s.enters h]; exact ⟨le_rfl,D.ab.le⟩
  by_cases k : u ∈ D.exitSites
  · rw [s.exits k]; exact ⟨D.ab.le,le_rfl⟩
  rw [s.plain h k]
  exact ⟨s.base.1.le,s.base.2.1.le⟩

theorem between (s : Stub D u p) (hz : z ∈ closedSeg (T.pos u) p) (hne : z ≠ p) :
    D.a < z.re ∧ z.re < D.b :=
  between_seg ⟨s.base.1,s.base.2.1⟩ s.bounds hz hne

theorem stays (s : Stub D u p) (hz : z ∈ closedSeg (T.pos u) p) : z ∈ D.area := by
  have h := wall_seg s.base.2.2 s.wall hz
  refine ⟨?_,?_,h.1.le,h.2.le⟩
  · by_cases he : z = p
    · exact he.symm ▸ s.bounds.1
    exact (s.between hz he).1.le
  · by_cases he : z = p
    · exact he.symm ▸ s.bounds.2
    exact (s.between hz he).2.le

private lemma blend_comp (x y : ℂ) (t r : ℝ) :
    blend x (blend x y t) r = blend x y (r*t) := by
  unfold blend; push_cast; ring

theorem supported (s : Stub D u p) (hz : z ∈ closedSeg (T.pos u) p) :
    z = T.pos u ∨ ∃ v, T.G.Adj u v ∧ v ∉ D.belt ∧
      z ∈ openSeg (T.pos u) (T.pos v) := by
  obtain ⟨a,ha,ha',he⟩ := hz
  change z = blend (T.pos u) p a at he
  rcases s.edge with h|⟨v,hv,hn,b,hb,hb',h⟩
  · left; rw [he,h,blend]; push_cast; ring
  rcases eq_or_lt_of_le ha with h₀|h₀
  · left; simp [he,← h₀,blend]
  change p = blend (T.pos u) (T.pos v) b at h
  rw [h,blend_comp] at he
  exact Or.inr ⟨_,hv,hn,a*b,mul_pos h₀ hb,by nlinarith,he⟩

lemma no_vertex (s : Stub D u p) (hv : ∃ w, T.G.Adj v w)
    (hz : T.pos v ∈ closedSeg (T.pos u) p) : v = u := by
  rcases s.supported hz with h|⟨w,ha,_,h⟩
  · exact T.pos_injective h
  obtain ⟨_,he⟩ := hv
  obtain ⟨_,_,ht⟩ := T.mem_triVerts_of_adj he
  exact (T.vertex_not_mem_openSeg ht ha h).elim

theorem unique {q : ℂ} (s : Stub D u p) (t : Stub D v q)
    (hu : ∃ w, T.G.Adj u w) (hv : ∃ w, T.G.Adj v w)
    (hz : z ∈ closedSeg (T.pos u) p) (hz' : z ∈ closedSeg (T.pos v) q) : u = v := by
  rcases s.supported hz with rfl|⟨w,ha,hn,hw⟩
  · exact t.no_vertex hu hz'
  rcases t.supported hz' with rfl|⟨a,hb,_,ha'⟩
  · exact (s.no_vertex hv hz).symm
  have eq : s(u,w) = s(v,a) := by
    by_contra h
    exact Set.disjoint_left.mp (T.edges_planar ha hb h) hw ha'
  rcases Sym2.eq_iff.mp eq with ⟨he,_⟩|⟨_,h⟩
  · exact he
  exact (hn (h.symm ▸ t.base)).elim

lemma avoids {a b : T.V} (s : Stub D u p) (hu : ∃ w, T.G.Adj u w)
    (e : D.graph.Adj a b) (hz : z ∈ closedSeg (T.pos u) p) :
    z ∉ openSeg (T.pos a) (T.pos b) := by
  rcases s.supported hz with rfl|⟨w,ha,hn,hw⟩
  · obtain ⟨_,he⟩ := hu
    obtain ⟨_,_,ht⟩ := T.mem_triVerts_of_adj he
    exact T.vertex_not_mem_openSeg ht e.1
  have hne : s(u,w) ≠ s(a,b) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hn e.2.2
    · exact hn e.2.1
  exact Set.disjoint_left.mp (T.edges_planar ha e.1 hne) hw

end Stub

structure Attachments (D : Strip T) where
  point : D.live → ℂ
  stub : ∀ v, Stub D v.val (point v)

theorem attachments (D : Strip T) : Nonempty (Attachments D) := by
  choose f hf using fun v : D.live => exists_stub v.property.1
  exact ⟨⟨f,hf⟩⟩

end PercolationRSW.ArmSweep.Flat.Strip
