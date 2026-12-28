-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RingArcBand

@[expose] public section

/-!
# Boundary contacts for the original annulus graph

An omitted edge can witness both of its endpoints, even if it only
touches the old rim tangentially. The initial segments up to first
contact with the new rims lie strictly in the old band. If two such
segments from opposite ends met, they would cover the omitted edge.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring.Rims

open ArmSweep.Square (blend flip_segment incident_of_ball)
open ArmSweep.Flat.Strip (first_mem last_mem collapsed open_closed)
open Annular (edge_near)
open scoped Classical

private lemma blend_comp (x y : ℂ) (t r : ℝ) :
    blend x (blend x y t) r = blend x y (r*t) := by
  unfold blend; push_cast; ring

private lemma seg_trans {x y z p : ℂ} (hy : y ∈ closedSeg x p) (hz : z ∈ closedSeg x y) :
    z ∈ closedSeg x p := by
  obtain ⟨t,ht,ht',rfl⟩ := hy
  obtain ⟨s,hs,hs',rfl⟩ := hz
  exact ⟨s*t,mul_nonneg hs ht,by nlinarith,blend_comp _ _ _ _⟩

private lemma seg_split {x y z : ℂ} (hz : z ∈ openSeg x y) :
    closedSeg x y ⊆ closedSeg x z ∪ closedSeg y z := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  rintro _ ⟨s,hs,hs',rfl⟩
  change blend x y s ∈ closedSeg x (blend x y t) ∪ closedSeg y (blend x y t)
  rcases le_total s t with h|h
  · refine Or.inl ⟨s/t,div_nonneg hs ht.le,(div_le_one ht).mpr h,?_⟩
    exact (show blend x (blend x y t) (s/t) = blend x y s by
      rw [blend_comp, div_mul_cancel₀ _ ht.ne']).symm
  · have h₁ := sub_pos.mpr ht'
    have rev (s : ℝ) : blend x y s = blend y x (1-s) := by unfold blend; push_cast; ring
    right
    rw [rev s,rev t]
    refine ⟨(1-s)/(1-t),div_nonneg (sub_nonneg.mpr hs') h₁.le,
      (div_le_one h₁).mpr (by linarith),?_⟩
    exact (show blend y (blend y x (1-t)) ((1-s)/(1-t)) = blend y x (1-s) by
      rw [blend_comp, div_mul_cancel₀ _ h₁.ne']).symm

/-- The strict witness can be in the middle of the edge. -/
private theorem contact {y w z : ℂ} {a : ℝ} (f : ℂ → ℝ) (hc : Continuous f)
    (hy : a < f y) (hz : z ∈ closedSeg y w) (hout : f z < a) :
    ∃ p ∈ openSeg y w, f p = a ∧ ∀ q ∈ closedSeg y p, q ≠ p → a < f q := by
  let g := fun t => f (blend y w t)
  have cg : Continuous g := hc.comp (by unfold blend; fun_prop)
  let E := Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' Set.Iic a
  have cp : IsCompact E := isCompact_Icc.inter_right (isClosed_Iic.preimage cg)
  obtain ⟨u,hu,hu',rfl⟩ := hz
  have huE : u ∈ E := ⟨⟨hu,hu'⟩,hout.le⟩
  obtain ⟨t,ht,hmin⟩ := cp.exists_isLeast ⟨u,huE⟩
  have h₀ : a < g 0 := by simpa [g,blend] using hy
  have heq : g t = a := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1.1 cg.continuousOn
      (show a ∈ Set.Icc (g t) (g 0) from ⟨ht.2,h₀.le⟩)
    have hts : t ≤ s := hmin ⟨⟨hs.1,hs.2.trans ht.1.2⟩,he.le⟩
    rwa [le_antisymm hts hs.2]
  have hp : 0 < t := lt_of_le_of_ne ht.1.1 (by rintro rfl; exact h₀.ne heq.symm)
  have hp' : t < u := lt_of_le_of_ne (hmin huE) (by rintro rfl; exact hout.ne heq)
  refine ⟨blend y w t,⟨t,hp,hp'.trans_le hu',rfl⟩,heq,?_⟩
  rintro q ⟨s,hs,hs',eq⟩ hn
  have hlt : s < 1 := lt_of_le_of_ne hs' (by rintro rfl; exact hn (by simpa using eq))
  change q = blend y (blend y w t) s at eq
  rw [blend_comp] at eq
  rw [eq]
  by_contra! hbad
  have hst := mul_lt_of_lt_one_left hp hlt
  exact hst.not_ge (hmin ⟨⟨mul_nonneg hs hp.le,hst.le.trans ht.1.2⟩,hbad⟩)

variable {T : PeriodicTriangulation} {x : ℂ} {r R : ℝ} (D : Rims T x r R)
  {u v : Sites T x r R} {p q z : ℂ}

structure Stub (D : Rims T x r R) (u : Sites T x r R) (p : ℂ) : Prop where
  base : T.pos u.val ∈ openBand x D.a D.b
  edge : p = T.pos u.val ∨ ∃ v, T.G.Adj u.val v ∧
    ¬ (graph T x (low T r) (high T R)).Adj u.val v ∧ p ∈ openSeg (T.pos u.val) (T.pos v)
  enters : u ∈ (annulus T x r R).inner → ‖p - x‖ = D.a
  exits : u ∈ (annulus T x r R).outer → ‖p - x‖ = D.b
  plain : u ∉ (annulus T x r R).inner → u ∉ (annulus T x r R).outer → p = T.pos u.val
  between : ∀ z ∈ closedSeg (T.pos u.val) p, z ≠ p → z ∈ openBand x D.a D.b

theorem exists_stub (hu : T.pos u.val ∈ openBand x (low T r) (high T R)) :
    ∃ p, D.Stub u p := by
  have hb := D.vertex hu
  by_cases hi : u ∈ (annulus T x r R).inner
  · have hle := inner_bound (T := T) (x := x) (t := low T r) (u := high T R) (v := u.val) hi
    have hno := D.separate hi
    rcases hi with h|⟨w,e,z,hz,h⟩
    · exact (hu.1.not_ge h).elim
    have ho : ‖z-x‖ ≤ low T r := h
    obtain ⟨p,hp,ha,hfirst⟩ := contact (fun y => ‖y-x‖) (by fun_prop) hb.1 hz
      (ho.trans_lt D.a_mem.1)
    refine ⟨p,hb,.inr ⟨w,e,fun he => ho.not_gt (he.2 hz).1,hp⟩,fun _ => ha,
      fun he => (hno he).elim,fun hn => (hn (.inr ⟨w,e,z,hz,h⟩)).elim,?_⟩
    intro y hy ne
    have near := (edge_near e (seg_trans (open_closed hp) hy)).1
    refine ⟨hfirst _ hy ne,?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub y (T.pos u.val) x,
      norm_sub_rev y (T.pos u.val),D.gap,D.b_mem.1]
  by_cases ho : u ∈ (annulus T x r R).outer
  · have hle := outer_bound (T := T) (x := x) (t := low T r) (u := high T R) (v := u.val) ho
    rcases ho with h|⟨w,e,z,hz,h⟩
    · exact (hu.2.not_ge h).elim
    have hout : high T R ≤ ‖z-x‖ := h
    obtain ⟨p,hp,ha,hfirst⟩ := contact (fun y => -‖y-x‖) (by fun_prop) (neg_lt_neg hb.2) hz
      (neg_lt_neg (D.b_mem.2.trans_le hout))
    refine ⟨p,hb,.inr ⟨w,e,fun he => hout.not_gt (he.2 hz).2,hp⟩,fun he => (hi he).elim,
      fun _ => neg_injective ha,fun _ hn => (hn (.inr ⟨w,e,z,hz,h⟩)).elim,?_⟩
    intro y hy ne
    have near := (edge_near e (seg_trans (open_closed hp) hy)).1
    exact ⟨by linarith [norm_sub_le_norm_sub_add_norm_sub (T.pos u.val) y x,D.gap,D.a_mem.2],
      neg_lt_neg_iff.mp (hfirst _ hy ne)⟩
  exact ⟨_,hb,.inl rfl,fun h => (hi h).elim,fun h => (ho h).elim,fun _ _ => rfl,
    fun _ hz hn => (hn (collapsed hz)).elim⟩

namespace Stub

variable {D} (s : D.Stub u p)
include s

theorem near : ‖T.pos u.val - p‖ ≤ T.dMax := by
  rcases s.edge with rfl|⟨_,e,_,h⟩
  · simpa using T.dMax_nonneg
  exact (edge_near e (open_closed h)).1

theorem stays (hz : z ∈ closedSeg (T.pos u.val) p) :
    D.a ≤ ‖z-x‖ ∧ ‖z-x‖ ≤ D.b := by
  by_cases he : z = p
  · subst z
    by_cases hi : u ∈ (annulus T x r R).inner
    · rw [s.enters hi]; exact ⟨le_rfl,D.ab.le⟩
    by_cases ho : u ∈ (annulus T x r R).outer
    · rw [s.exits ho]; exact ⟨D.ab.le,le_rfl⟩
    rw [s.plain hi ho]
    exact ⟨s.base.1.le,s.base.2.le⟩
  exact ⟨(s.between _ hz he).1.le,(s.between _ hz he).2.le⟩

theorem original (hz : z ∈ closedSeg (T.pos u.val) p) :
    z ∈ openBand x (low T r) (high T R) :=
  ⟨D.a_mem.1.trans_le (s.stays hz).1,(s.stays hz).2.trans_lt D.b_mem.2⟩

theorem supported (hz : z ∈ closedSeg (T.pos u.val) p) :
    z = T.pos u.val ∨ ∃ w, T.G.Adj u.val w ∧
      ¬ (graph T x (low T r) (high T R)).Adj u.val w ∧ z ∈ openSeg (T.pos u.val) (T.pos w) := by
  obtain ⟨a,ha,ha',he⟩ := hz
  change z = blend (T.pos u.val) p a at he
  rcases s.edge with h|⟨v,hv,hn,b,hb,hb',h⟩
  · left; rw [he,h,blend]; push_cast; ring
  rcases eq_or_lt_of_le ha with h₀|h₀
  · left; simp [he,← h₀,blend]
  change p = blend (T.pos u.val) (T.pos v) b at h
  rw [h,blend_comp] at he
  exact Or.inr ⟨_,hv,hn,a*b,mul_pos h₀ hb,by nlinarith,he⟩

omit s in
private lemma live (v : Sites T x r R) : ∃ w, T.G.Adj v.val w :=
  incident_of_ball (T := T) (x := x) (r := 2*R) (Finset.mem_filter.mp v.property).1

lemma no_vertex (hz : T.pos v.val ∈ closedSeg (T.pos u.val) p) : v = u := by
  rcases s.supported hz with h|⟨w,ha,_,h⟩
  · exact Subtype.ext (T.pos_injective h)
  obtain ⟨_,he⟩ := live v
  obtain ⟨_,_,ht⟩ := T.mem_triVerts_of_adj he
  exact (T.vertex_not_mem_openSeg ht ha h).elim

theorem unique (t : D.Stub v q)
    (hz : z ∈ closedSeg (T.pos u.val) p) (hz' : z ∈ closedSeg (T.pos v.val) q) : u = v := by
  rcases s.supported hz with rfl|⟨w,ha,hn,hw⟩
  · exact t.no_vertex hz'
  rcases t.supported hz' with rfl|⟨a,hb,_,ha'⟩
  · exact (s.no_vertex hz).symm
  have eq : s(u.val,w) = s(v.val,a) := by
    by_contra h
    exact Set.disjoint_left.mp (T.edges_planar ha hb h) hw ha'
  rcases Sym2.eq_iff.mp eq with ⟨he,_⟩|⟨_,rfl⟩
  · exact Subtype.ext he
  exfalso
  refine hn ⟨ha,fun y hy => ?_⟩
  rcases seg_split hw hy with h|h
  · exact s.original (seg_trans hz h)
  · exact t.original (seg_trans hz' h)

theorem avoids {a b : Sites T x r R} (e : (annulus T x r R).graph.Adj a b)
    (hz : z ∈ closedSeg (T.pos u.val) p) : z ∉ openSeg (T.pos a.val) (T.pos b.val) := by
  rcases s.supported hz with rfl|⟨w,ha,hn,hw⟩
  · obtain ⟨_,he⟩ := live u
    obtain ⟨_,_,ht⟩ := T.mem_triVerts_of_adj he
    exact T.vertex_not_mem_openSeg ht e.1
  have hne : s(u.val,w) ≠ s(a.val,b.val) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨he,rfl⟩|⟨he,rfl⟩
    · rw [he] at hn; exact hn e
    · rw [he] at hn; exact hn e.symm
  exact Set.disjoint_left.mp (T.edges_planar ha e.1 hne) hw

end Stub

structure Attachments (D : Rims T x r R) where
  point : Sites T x r R → ℂ
  stub : ∀ {u : Sites T x r R}, T.pos u.val ∈ openBand x (low T r) (high T R) → D.Stub u (point u)

theorem attachments : Nonempty D.Attachments := by
  have h (u : Sites T x r R) : ∃ p, T.pos u.val ∈ openBand x (low T r) (high T R) → D.Stub u p := by
    by_cases hu : T.pos u.val ∈ openBand x (low T r) (high T R)
    · obtain ⟨p,hp⟩ := D.exists_stub hu
      exact ⟨p,fun _ => hp⟩
    exact ⟨T.pos u.val,fun h => (hu h).elim⟩
  choose point stub using h
  exact ⟨point,fun {_} => stub _⟩

end PercolationRSW.PairColor.Ring.Rims
