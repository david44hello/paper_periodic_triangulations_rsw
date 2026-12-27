-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SquareSweep
public import PercolationRSW.SweepCapacity

@[expose] public section

/-!
# Geometry of the buffered square sweep

Only nonisolated vertices participate. Choose both boundary levels by
avoiding finitely many values, including edge minima at the reflex corners.
The ordered sweep below uses the same subdivision and priority as
`Square.from_crosscuts`, retaining the full visibility information.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.ArmSweep.Square

open Reroute GuardAnnuli ScreenGates PeriodicTriangulation
open Envelope (Cells)
open Envelope.Belt (refined)
open Envelope.Subdivision (expand)
open scoped Classical

variable {T : PeriodicTriangulation} {N ε : ℝ} {u v w : T.V}
  {x y z : ℂ} {n : ℕ} {F : Family T.V n}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}

theorem incident_of_ball {r : ℝ} (h : u ∈ T.ballVertsFinset x r) : ∃ v, T.G.Adj u v := by
  unfold ballVertsFinset at h
  obtain ⟨a,_,h⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  obtain ⟨t,_,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨_, (T.shiftV_adj a _ _).mpr (T.tri_adj t i (i+1) (by fin_cases i <;> decide))⟩

theorem buffered_iff :
    Buffered T ε (2*N) (T.pos u) ↔ u ∈ belt T N ε := by
  unfold Buffered belt region lo hi GuardAnnuli.outer
  simp only [Set.mem_ofPred_eq, show 2*N/2 = N by ring]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem domain_belt :
    u ∈ (domain T hn he).belt ↔ Buffered T ε (2*N) (T.pos u) ∧ ∃ v, T.G.Adj u v := by
  constructor
  · intro h
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp (show u ∈ sites T N ε from h)
    exact ⟨buffered_iff.mpr hb,incident_of_ball hv⟩
  · rintro ⟨hb,v,huv⟩
    exact mem_sites he.1 (buffered_iff.mp hb) huv

theorem domain_interior (ha : T.G.Adj u v)
    (hi : ∀ p ∈ closedSeg (T.pos u) (T.pos v), Buffered T ε (2*N) p) :
    (domain T hn he).H.Adj u v := by
  refine ⟨ha, buffered_iff.mp (hi _ ⟨0, le_rfl, zero_le_one, by simp⟩),
    buffered_iff.mp (hi _ ⟨1, zero_le_one, le_rfl, by simp⟩), ?_⟩
  intro p hp
  simpa only [lo, show 2*N/2 = N by ring] using (hi p hp).2.1

/-! ### Finite choice of a generic displacement -/

/-- The zero functional tests the entire edge. The other three test
the two diagonals and the base, on which moving corners may fall. -/
def testLine (i : Fin 4) (q : ℂ) : ℝ := ![0,q.re-q.im,q.re+q.im,q.im] i

def lowLevel (T : PeriodicTriangulation) (e : T.V × T.V) (i : Fin 4) : ℝ :=
  sInf (box '' {q | q ∈ closedSeg (T.pos e.1) (T.pos e.2) ∧ testLine i q = 0})

def badLevels (T : PeriodicTriangulation) (N : ℝ) : Finset ℝ :=
  let S := T.ballVertsFinset 0 (4*N + T.dMax)
  S.image (fun v => box (T.pos v)) ∪
    ((S ×ˢ S) ×ˢ (Finset.univ : Finset (Fin 4))).image (fun a => lowLevel T a.1 a.2)

/-- At a regular level no nonisolated vertex lies on the boundary.
Every edge contact has a point strictly inside the square. A corner
contact along a diagonal is allowed only on a collinear edge. -/
structure Regular (T : PeriodicTriangulation) (h : ℝ) : Prop where
  vertex : ∀ v : T.V, (∃ w, T.G.Adj v w) → box (T.pos v) ≠ h
  lower : ∀ {u v}, T.G.Adj u v → ∀ z ∈ closedSeg (T.pos u) (T.pos v), box z = h →
    ∀ i : Fin 4, testLine i z = 0 →
      ∃ y ∈ closedSeg (T.pos u) (T.pos v), testLine i y = 0 ∧ box y < h

structure Generic (T : PeriodicTriangulation) (N ε : ℝ) : Prop where
  small : ε ∈ Set.Ioo 0 (T.dMax/1000000)
  inner : Regular T (lo T N ε)
  outer : Regular T (hi T N ε)

theorem Generic.range (h : Generic T N ε) : ε ∈ Set.Icc 0 T.dMax :=
  ⟨h.small.1.le, by linarith [h.small.2,T.dMax_pos]⟩

private lemma norm_box (z : ℂ) : ‖z‖ ≤ 2 * box z := by
  unfold box
  linarith [Complex.norm_le_abs_re_add_abs_im z, le_max_left |z.re| |z.im|,
    le_max_right |z.re| |z.im|]

theorem regular_of_not_mem {h : ℝ} (hh : h ≤ 2*N) (hx : h ∉ badLevels T N) :
    Regular T h := by
  have hd := T.dMax_pos
  constructor
  · rintro v ⟨w, ha⟩ he
    have hv : v ∈ T.ballVertsFinset 0 (4*N + T.dMax) :=
      T.mem_ballVertsFinset_of_adj _ _ ha (by rw [sub_zero]; linarith [norm_box (T.pos v)])
    exact hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,he⟩))
  · intro u v ha z hz he i hi
    obtain ⟨hu,hv⟩ := Annular.edge_near ha hz
    have small {x : ℂ} (h : ‖x-z‖ ≤ T.dMax) : ‖x-0‖ ≤ 4*N + T.dMax := by
      have hl := norm_add_le (x-z) z
      rw [sub_add_cancel] at hl
      rw [sub_zero]
      linarith [norm_box z]
    have hmem : lowLevel T (u,v) i ∈ badLevels T N := by
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((u,v),i),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,Finset.mem_univ _⟩, rfl⟩)
      · exact T.mem_ballVertsFinset_of_adj _ _ ha (small hu)
      · exact T.mem_ballVertsFinset_of_adj _ _ ha.symm (small hv)
    by_contra! hbad
    have hleast : IsLeast (box '' {q | q ∈ closedSeg (T.pos u) (T.pos v) ∧ testLine i q = 0}) h := by
      refine ⟨⟨z,⟨hz,hi⟩,he⟩, ?_⟩
      rintro _ ⟨a,⟨ha,ha'⟩,rfl⟩
      exact hbad a ha ha'
    have heq : lowLevel T (u,v) i = h := hleast.csInf_eq
    exact hx (heq ▸ hmem)

theorem exists_generic (hn : 20*T.dMax ≤ N) : ∃ ε, Generic T N ε := by
  let S := badLevels T N
  let B := S.image (fun t => t - (N+4*T.dMax)) ∪ S.image (fun t => 2*N-4*T.dMax-t)
  have hd := T.dMax_pos
  obtain ⟨ε,he,hε⟩ := (Set.Ioo_infinite (by positivity : 0 < T.dMax/1000000)).exists_notMem_finset B
  refine ⟨ε,he,regular_of_not_mem (N := N) (by unfold lo; linarith [he.2]) ?_,
    regular_of_not_mem (N := N) (by unfold hi; linarith [he.1]) ?_⟩
  · intro h
    exact hε (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,by unfold lo; ring⟩))
  · intro h
    exact hε (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,by unfold hi; ring⟩))

theorem Regular.enters {h : ℝ} (g : Regular T h) (ha : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) (he : box z = h) :
    ∃ y ∈ closedSeg (T.pos u) (T.pos v), box y < h := by
  obtain ⟨y,hy,_,hh⟩ := g.lower ha z hz he 0 rfl
  exact ⟨y,hy,hh⟩

private lemma test_affine (i : Fin 4) (x y : ℂ) (t : ℝ) :
    testLine i (((1-t : ℝ) : ℂ)*x + (t : ℂ)*y) =
      (1-t)*testLine i x + t*testLine i y := by
  fin_cases i <;> simp [testLine] <;> ring

/-- At a corner the segment crosses along the corner ray if it meets
it at all. In particular no edge can graze the reflex corner. -/
theorem Regular.collinear {h : ℝ} (g : Regular T h) (ha : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) (he : box z = h)
    (i : Fin 4) (hi : testLine i z = 0) :
    testLine i (T.pos u) = 0 ∧ testLine i (T.pos v) = 0 := by
  obtain ⟨y,hy,hi',hl⟩ := g.lower ha z hz he i hi
  obtain ⟨a,_,_,rfl⟩ := hz
  obtain ⟨b,_,_,rfl⟩ := hy
  have hn : a ≠ b := by rintro rfl; exact hl.ne he
  rw [test_affine] at hi hi'
  have eq : (a-b)*(testLine i (T.pos v) - testLine i (T.pos u)) = 0 := by linarith
  have ev := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hn))
  rw [ev] at hi ⊢
  constructor <;> linarith

/-! ### Outer contacts and the exposed strip -/

def Skin (T : PeriodicTriangulation) (N ε : ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ hi T N ε - T.dMax ≤ box z ∧ box z ≤ hi T N ε}

def Contact (T : PeriodicTriangulation) (N ε : ℝ) (u : T.V) (p : ℂ) : Prop :=
  u ∈ belt T N ε ∧ box p = hi T N ε ∧
    ∃ v, T.G.Adj u v ∧ 0 < (T.pos v).im ∧ hi T N ε < box (T.pos v) ∧
      p ∈ closedSeg (T.pos u) (T.pos v)

theorem Generic.contact (g : Generic T N ε) (hu : u ∈ exitSites T N ε) :
    ∃ p, Contact T N ε u p := by
  obtain ⟨hb,v,ha,hv,hh⟩ := hu
  let f (t : ℝ) : ℂ := ((1-t : ℝ) : ℂ)*T.pos u + (t : ℂ)*T.pos v
  have hc : Continuous (fun t => box (f t)) := by unfold box f; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show hi T N ε ∈ Set.Icc (box (f 0)) (box (f 1)) by
      simpa [f] using And.intro hb.1.2.le hh)
  exact ⟨f t,hb,he,v,ha,hv,lt_of_le_of_ne hh (g.outer.vertex _ ⟨_,ha.symm⟩).symm,
    t,ht.1,ht.2,rfl⟩

private lemma seg_left (x y : ℂ) : x ∈ closedSeg x y := ⟨0,le_rfl,zero_le_one,by simp⟩

private lemma seg_right (x y : ℂ) : y ∈ closedSeg x y := ⟨1,zero_le_one,le_rfl,by simp⟩

private lemma seg_im (hx : 0 < x.im) (hy : 0 < y.im) (hz : z ∈ closedSeg x y) :
    0 < z.im := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  simp only [Complex.add_im,Complex.im_ofReal_mul]
  rcases eq_or_lt_of_le ht with h|h
  · rw [← h]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos h hy)

private lemma seg_trans {p : ℂ} (hy : y ∈ closedSeg x p) (hz : z ∈ closedSeg x y) :
    z ∈ closedSeg x p := by
  obtain ⟨t, ht, ht', rfl⟩ := hy
  obtain ⟨s, hs, hs', rfl⟩ := hz
  refine ⟨s*t,mul_nonneg hs ht,by nlinarith,?_⟩
  push_cast
  ring

private lemma seg_strict {a : ℝ} (hx : box x < a) (hy : box y ≤ a)
    (hz : z ∈ closedSeg x y) (hne : z ≠ y) : box z < a := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  have hlt : t < 1 := lt_of_le_of_ne ht' (by rintro rfl; simp at hne)
  have aux {b c : ℝ} (hb : |b| < a) (hc : |c| ≤ a) : |(1-t)*b+t*c| < a := by
    rw [abs_lt] at hb ⊢
    rw [abs_le] at hc
    constructor
    · linarith [mul_lt_mul_of_pos_left hb.1 (sub_pos.mpr hlt),mul_le_mul_of_nonneg_left hc.1 ht]
    · linarith [mul_lt_mul_of_pos_left hb.2 (sub_pos.mpr hlt),mul_le_mul_of_nonneg_left hc.2 ht]
  simp only [box,max_lt_iff,max_le_iff,Complex.add_im,Complex.add_re,
    Complex.im_ofReal_mul,Complex.re_ofReal_mul] at hx hy ⊢
  exact ⟨aux hx.1 hy.1,aux hx.2 hy.2⟩

private lemma seg_box {a : ℝ} (hx : box x < a) (hy : box y ≤ a)
    (hz : z ∈ closedSeg x y) : box z ≤ a := by
  by_cases h : z = y
  · exact h.symm ▸ hy
  exact (seg_strict hx hy hz h).le

namespace Contact

variable {p q : ℂ}

theorem positive (h : Contact T N ε u p) : 0 < p.im := by
  obtain ⟨hb,_,v,_,hv,_,hp⟩ := h
  exact seg_im hb.1.1 hv hp

theorem near (h : Contact T N ε u p) : ‖p-T.pos u‖ ≤ T.dMax := by
  obtain ⟨_,_,v,ha,_,_,hp⟩ := h
  rw [norm_sub_rev]; exact (Annular.edge_near ha hp).1

theorem strip (h : Contact T N ε u p) (hz : z ∈ closedSeg (T.pos u) p) :
    z ∈ Skin T N ε := by
  have hu := h.1
  have hy := h.positive
  have hh := h.2.1
  obtain ⟨_,_,v,ha,_,_,hp⟩ := h
  have dist : ‖p-z‖ ≤ T.dMax := by
    obtain ⟨t,ht,ht',rfl⟩ := hz
    rw [show p - (((1-t : ℝ) : ℂ)*T.pos u + (t : ℂ)*p) =
      ((1-t : ℝ) : ℂ)*(p-T.pos u) by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht'), norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (Annular.edge_near ha hp).1
  exact ⟨(seg_im hu.1.1 hy hz).le,by linarith [box_le p z],seg_box hu.1.2 hh.le hz⟩

private lemma endpoint_or_open (h : Contact T N ε u p)
    (_ha : T.G.Adj u v) (hv : hi T N ε < box (T.pos v))
    (hp : p ∈ closedSeg (T.pos u) (T.pos v)) (hz : z ∈ closedSeg (T.pos u) p) :
    z = T.pos u ∨ z ∈ openSeg (T.pos u) (T.pos v) := by
  have hb := (h.strip hz).2.2
  obtain ⟨t,ht,ht',he⟩ := seg_trans hp hz
  rcases eq_or_lt_of_le ht with rfl|h₀
  · left; simpa using he
  refine Or.inr ⟨t,h₀,lt_of_le_of_ne ht' ?_,he⟩
  rintro rfl
  simp at he
  exact hv.not_ge (he ▸ hb)

theorem vertex (h : Contact T N ε u p) (hw : ∃ a, T.G.Adj w a)
    (hz : T.pos w ∈ closedSeg (T.pos u) p) : w = u := by
  obtain ⟨v,ha,_,hv,hp⟩ := h.2.2
  rcases h.endpoint_or_open ha hv hp hz with he|ho
  · exact T.pos_injective he
  obtain ⟨_,ha'⟩ := hw
  obtain ⟨t,j,hj⟩ := T.mem_triVerts_of_adj ha'
  exact (T.vertex_not_mem_openSeg hj ha ho).elim

/-- Even exit edges sharing their *outside* endpoint are disjoint up
to the contacts with the square. -/
theorem disjoint (hp : Contact T N ε u p) (hq : Contact T N ε w q) (hne : u ≠ w) :
    Disjoint (closedSeg (T.pos u) p) (closedSeg (T.pos w) q) := by
  obtain ⟨v,ha,_,hv,hp'⟩ := hp.2.2
  obtain ⟨a,hb,_,ha',hq'⟩ := hq.2.2
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rcases hp.endpoint_or_open ha hv hp' hz with rfl|hi
  · exact hne (hq.vertex ⟨_,ha⟩ hz')
  rcases hq.endpoint_or_open hb ha' hq' hz' with rfl|hj
  · exact hne (hp.vertex ⟨_,hb⟩ hz).symm
  have hn : s(u,v) ≠ s(w,a) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
    · exact hne h
    · exact hp.1.1.2.not_ge (h.symm ▸ ha'.le)
  exact Set.disjoint_left.mp (T.edges_planar ha hb hn) hi hj

theorem avoids_edge {a b : T.V} (h : Contact T N ε u p) (e : (graph T N ε).Adj a b)
    (ha : u ≠ a) (hb : u ≠ b) :
    Disjoint (closedSeg (T.pos u) p) (closedSeg (T.pos a) (T.pos b)) := by
  obtain ⟨v,hv,_,hbox,hp⟩ := h.2.2
  have hn {w : T.V} (hw : w ∈ belt T N ε) : v ≠ w := by
    rintro rfl
    exact hbox.not_ge hw.1.2.le
  exact Set.disjoint_left.mpr fun _ hu hw =>
    Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints hv e.1 ha hb
      (hn e.2.1) (hn e.2.2.1)) (seg_trans hp hu) hw

end Contact

/-! ### The outer arc in its intrinsic orientation -/

def det (p q : ℂ) := p.re*q.im - p.im*q.re

/-- Positive on the side of the specified bottom bank. -/
def orient (b : Bool) (p q : ℂ) := if b then -det p q else det p q

def corner (r : ℝ) (b : Bool) : ℂ := ⟨if b then r else -r,0⟩

private lemma corner_box {r : ℝ} (hr : 0 < r) (b : Bool) : box (corner r b) = r := by
  cases b <;> simp [box,corner,abs_of_pos hr,hr.le]

private lemma seg_connected (x y : ℂ) : IsPreconnected (closedSeg x y) := by
  let f (t : ℝ) := ((1-t : ℝ) : ℂ)*x + (t : ℂ)*y
  have h : closedSeg x y = f '' Set.Icc (0 : ℝ) 1 := by
    ext z
    exact ⟨fun ⟨t,a,b,e⟩ => ⟨t,⟨a,b⟩,e.symm⟩,fun ⟨t,⟨a,b⟩,e⟩ => ⟨t,a,b,e.symm⟩⟩
  rw [h]
  exact isPreconnected_Icc.image f (by unfold f; fun_prop)

private lemma box_pos_of_orient {b : Bool} (h : 0 < orient b x y) : 0 < box y := by
  by_contra! hh
  have he := abs_nonpos_iff.mp (max_le_iff.mp hh).1
  have he' := abs_nonpos_iff.mp (max_le_iff.mp hh).2
  cases b <;> simp [orient,det,he,he'] at h

private lemma oriented_seg {p : ℂ} {b : Bool} (hx : 0 < orient b p x)
    (hy : 0 < orient b p y) (hz : z ∈ closedSeg x y) : 0 < orient b p z := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  have he : orient b p (((1-t : ℝ) : ℂ)*x + (t : ℂ)*y) =
      (1-t)*orient b p x + t*orient b p y := by
    cases b <;> simp [orient,det] <;> ring
  rw [he]
  rcases eq_or_lt_of_le ht with h|h
  · rw [← h]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos h hy)

/-- Project the chord to the outer arc. The strict determinant sign
prevents both a zero denominator and a visit to the prescribed tip. -/
theorem rim_arc {r : ℝ} {p : ℂ} {b : Bool} (hr : 0 < r) (hp : 0 < p.im)
    (hz : box z = r) (hy : 0 < z.im) (ho : 0 < orient b p z) :
    ∃ S : Set ℂ, IsPreconnected S ∧ z ∈ S ∧ corner r b ∈ S ∧
      ∀ y ∈ S, 0 ≤ y.im ∧ box y = r ∧ y ≠ p := by
  let d := corner r b
  have hd : 0 < orient b p d := by
    cases b <;> simp [orient,det,d,corner] <;> positivity
  let I := closedSeg z d
  let f (y : ℂ) := ((r / box y : ℝ) : ℂ) * y
  have pos (y : ℂ) (h : y ∈ I) := box_pos_of_orient (oriented_seg ho hd h)
  have hc : ContinuousOn f I := by
    have hbox : Continuous box := by unfold box; fun_prop
    have hdiv : ContinuousOn (fun y => r / box y) I :=
      continuousOn_const.div hbox.continuousOn (fun y h => (pos y h).ne')
    unfold f
    fun_prop
  refine ⟨f '' I,(seg_connected _ _).image _ hc,⟨z,seg_left _ _,?_⟩,
    ⟨d,seg_right _ _,?_⟩,?_⟩
  · simp [f,hz,hr.ne']
  · simp [f,d,corner_box hr,hr.ne']
  rintro _ ⟨a,ha,rfl⟩
  have hpos := pos _ ha
  have hdv := div_pos hr hpos
  have ha' : 0 ≤ a.im := by
    obtain ⟨t,ht,ht',rfl⟩ := ha
    simp only [Complex.add_im,Complex.im_ofReal_mul,d,corner,mul_zero,add_zero]
    exact mul_nonneg (sub_nonneg.mpr ht') hy.le
  refine ⟨?_,?_,?_⟩
  · rw [show (f a).im = _ from Complex.im_ofReal_mul _ _]
    exact mul_nonneg hdv.le ha'
  · have eq : box (f a) = r / box a * box a := by
      change max |(f a).re| |(f a).im| = r / box a * max |a.re| |a.im|
      simp only [f,Complex.im_ofReal_mul,Complex.re_ofReal_mul,abs_mul,
        abs_of_pos hdv,mul_max_of_nonneg _ _ hdv.le]
    rw [eq, div_mul_cancel₀ _ hpos.ne']
  · have eq : orient b p (f a) = r / box a * orient b p a := by
      cases b <;> simp [orient,det,f] <;> ring
    have h : 0 < orient b p (f a) := eq.symm ▸ mul_pos hdv (oriented_seg ho hd ha)
    intro he
    rw [he] at h
    cases b <;> simp [orient,det,mul_comm] at h

theorem det_rotation (θ : ℝ) (p z : ℂ) :
    det p z = normal θ p * tangent θ z - tangent θ p * normal θ z := by
  let a := Complex.exp (-(θ * Complex.I))
  have hu : ‖a‖ = 1 := by simp [a, Complex.norm_exp]
  have he : a.re*a.re + a.im*a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  change det p z = (a*p).re*(a*z).im - (a*p).im*(a*z).re
  simp only [Complex.mul_re,Complex.mul_im]
  calc
    det p z = 1 * det p z := (one_mul _).symm
    _ = _ := by rw [← he]; unfold det; ring

private lemma face_cmp {a b c r : ℝ} (ha : 0 < a) (hb : max |a| |b| = r)
    (hc : |c| ≤ r) (hlt : b < c) : 0 < a*c - b*r := by
  rw [abs_of_pos ha] at hb
  rcases le_total |b| a with h | h
  · rw [max_eq_left h] at hb
    subst r
    linarith [mul_pos ha (sub_pos.mpr hlt)]
  · rw [max_eq_right h] at hb
    have hneg : b < 0 := by
      by_contra! h'
      rw [abs_of_nonneg h'] at hb
      linarith [(abs_le.mp hc).2]
    rw [abs_of_neg hneg] at hb h
    have hh : 0 < r := by linarith
    have ha' : a ≤ r := by linarith
    linarith [mul_pos ha (sub_pos.mpr hlt), mul_le_mul_of_nonpos_left ha' hneg.le]

/-- The tip's exit edge need not end on the same face as the projection
of its inside endpoint. The square norm also handles adjacent faces. -/
theorem Contact.tangent_order {p : ℂ} {θ : ℝ} (h : Contact T N ε u p)
    (hn : 20*T.dMax ≤ N) (he : ε ≤ T.dMax) (ha : Aligned θ)
    (ht : normal θ (T.pos u) = box (T.pos u))
    (hz : box z = hi T N ε) (hface : normal θ z = hi T N ε) :
    (tangent θ p < tangent θ z → 0 < orient false p z) ∧
    (tangent θ z < tangent θ p → 0 < orient true p z) := by
  have hu : 0 < normal θ p := by
    have hh := (coord_bounds θ (p-T.pos u)).1.trans h.near
    rw [normal_sub,ht] at hh
    have hh' := box_le p (T.pos u)
    rw [h.2.1] at hh'
    unfold hi at hh'
    linarith [(abs_le.mp hh).1,h.near,T.dMax_pos]
  have hp := (ha p).symm.trans h.2.1
  have hc := (le_max_right _ _).trans ((ha z).symm.trans hz).le
  simp only [orient, Bool.false_eq_true, ↓reduceIte, det_rotation θ p z, hface]
  exact ⟨face_cmp hu hp hc, fun hlt => by
    have h := face_cmp hu (r := hi T N ε) (b := -tangent θ p) (c := -tangent θ z)
      (by rwa [abs_neg]) (by rwa [abs_neg]) (neg_lt_neg hlt)
    linarith⟩

/-! ### The geometry needed of the cells near the outer boundary -/

variable {X : Type} [TopologicalSpace X]
  {C : Cells (refined (domain T hn he)) X}

/-- A chart on the outermost strip of thickness one mesh. Only vertex
and actual edge cells are constrained. Each exit vertex may have many
outgoing edges, but its cell uses just one chosen attachment. No order,
side, path separation or sweep property is part of this description. -/
structure Rim (C : Cells (refined (domain T hn he)) X) where
  view : ℂ → X
  continuous : ContinuousOn view (Skin T N ε)
  bank : ∀ b, view (corner (hi T N ε) b) = C.bank b
  vertex : ∀ u : (domain T hn he).belt, u.val ∈ exitSites T N ε →
    C.label (view (T.pos u.val)) = Sum.inl u
  attach : ∀ u : (domain T hn he).belt, u.val ∈ exitSites T N ε →
    ∃ p, Contact T N ε u.val p ∧ ∀ q ∈ Skin T N ε, C.label (view q) = Sum.inl u →
      q ∈ closedSeg (T.pos u.val) p
  bare : ∀ u : (domain T hn he).belt, u.val ∉ exitSites T N ε →
    ∀ q ∈ Skin T N ε, C.label (view q) = Sum.inl u → q = T.pos u.val
  edge : ∀ u v : (domain T hn he).belt, (graph T N ε).Adj u.val v.val →
    ∀ q ∈ Skin T N ε, C.label (view q) = Sum.inr s(u,v) →
      q ∈ closedSeg (T.pos u.val) (T.pos v.val)

private lemma midpoint_edge {V : Type} {G : SimpleGraph V} {l : List V} {e : Sym2 V}
    (hc : l.IsChain G.Adj) (hm : Sum.inr e ∈ expand l) :
    ∃ a ∈ l, ∃ b ∈ l, G.Adj a b ∧ e = s(a,b) := by
  induction l using expand.induct with
  | case1 => contradiction
  | case2 => simp [expand] at hm
  | case3 a b l ih =>
    simp only [expand,List.mem_cons,Sum.inr_ne_inl,Sum.inr.injEq,false_or] at hm
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp hc
    rcases hm with h | h
    · exact ⟨a,by simp,b,by simp,ha,h⟩
    obtain ⟨u,hu,v,hv,hadj,he⟩ := ih hc h
    exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,hadj,he⟩

/-- The relevant physical part of a cut consists of its vertices and
straight edges, with one terminal subsegment. -/
def CutSupport (T : PeriodicTriangulation) (N ε : ℝ) (l : List T.V)
    (tip : T.V) (p q : ℂ) : Prop :=
  q ∈ closedSeg (T.pos tip) p ∨ (∃ u ∈ l, q = T.pos u) ∨
  ∃ u ∈ l, ∃ v ∈ l, (graph T N ε).Adj u v ∧ q ∈ closedSeg (T.pos u) (T.pos v)

variable {l : List T.V} {tip : T.V} {p : ℂ}
  {a : List (domain T hn he).belt} {U : Bool → Set X}

theorem Rim.cut_support (B : Rim C)
    (hc : Crossing (domain T hn he) (a.map Subtype.val))
    (ht : (a.map Subtype.val).getLast? = some tip) :
    ∃ p, Contact T N ε tip p ∧ ∀ q ∈ Skin T N ε, C.label (B.view q) ∈ expand a →
      CutSupport T N ε (a.map Subtype.val) tip p q := by
  obtain ⟨v,hv,hv'⟩ := hc.finish
  have htip : tip ∈ (domain T hn he).outer := (Option.some.inj (hv'.symm.trans ht)) ▸ hv
  let t : (domain T hn he).belt := ⟨tip,(domain T hn he).outer_mem htip⟩
  obtain ⟨p,hp,hs⟩ := B.attach t htip
  refine ⟨p,hp,?_⟩
  intro q hq hm
  cases hl : C.label (B.view q) with
  | inl u =>
    rw [hl,Envelope.Subdivision.vertex_mem] at hm
    have hu : u.val ∈ a.map Subtype.val := List.mem_map_of_mem hm
    by_cases he' : u.val ∈ exitSites T N ε
    · have hut : u = t := Subtype.ext (Option.some.inj ((hc.last _ hu he').symm.trans ht))
      exact Or.inl (hs q hq (hut ▸ hl))
    · exact Or.inr (Or.inl ⟨_,hu,B.bare u he' q hq hl⟩)
  | inr e =>
    rw [hl] at hm
    have hchain : a.IsChain ((graph T N ε).induce (domain T hn he).belt).Adj :=
      (Envelope.Belt.proper_map.mp (Envelope.Belt.crossing_iff.mp hc).1).chain
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := midpoint_edge hchain hm
    exact Or.inr (Or.inr ⟨_,List.mem_map_of_mem hx,_,List.mem_map_of_mem hy,
      hxy,B.edge x y hxy q hq hl⟩)

lemma CutSupport.on_rim (hc : Crossing (domain T hn he) l) (hp : Contact T N ε tip p)
    (hq : box z = hi T N ε) (h : CutSupport T N ε l tip p z) : z = p := by
  have lower (v) (hv : v ∈ l) : box (T.pos v) < hi T N ε :=
    ((domain_belt.mp (hc.inside v hv)).1).2.2
  rcases h with h | ⟨v,hv,rfl⟩ | ⟨u,hu,v,hv,_,hz⟩
  · by_contra hne
    exact (seg_strict hp.1.1.2 hp.2.1.le h hne).ne hq
  · exact ((lower _ hv).ne hq).elim
  · have hn : z ≠ T.pos v := fun h => (lower _ hv).ne (h ▸ hq)
    exact ((seg_strict (lower _ hu) (lower _ hv).le hz hn).ne hq).elim

theorem Contact.clear (hz : Contact T N ε u z) (hp : Contact T N ε tip p)
    (hc : Crossing (domain T hn he) l) (ht : l.getLast? = some tip) (hn' : u ≠ tip)
    (hx : x ∈ closedSeg (T.pos u) z) : ¬ CutSupport T N ε l tip p x := by
  have he' : u ∈ exitSites T N ε := by
    obtain ⟨v,ha,hv,hb,_⟩ := hz.2.2
    exact ⟨hz.1,v,ha,hv,hb.le⟩
  have hu : u ∉ l := fun h => hn' (Option.some.inj ((hc.last _ h he').symm.trans ht))
  rintro (h | ⟨v,hv,rfl⟩ | ⟨a,ha,b,hb,hab,h⟩)
  · exact Set.disjoint_left.mp (hz.disjoint hp hn') hx h
  · exact hu ((hz.vertex (domain_belt.mp (hc.inside _ hv)).2 hx) ▸ hv)
  · exact Set.disjoint_left.mp (hz.avoids_edge hab (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)) hx h

private lemma side_of_connected {W : Type} {D : Envelope.Rectangle W}
    {C : Cells D X} {K : Set W} {U : Bool → Set X} (h : C.Crosscut K U)
    {b : Bool} {S : Set X} (hc : IsPreconnected S)
    (hfree : ∀ z ∈ S, C.label z ∉ K) (hb : C.bank b ∈ S) : S ⊆ U b := by
  have sub : S ⊆ U true ∪ U false := fun z hz => (h.complement z).mp (hfree z hz)
  cases b
  · exact hc.subset_right_of_subset_union (h.isOpen _) (h.isOpen _) h.disjoint sub
      ⟨_,hb,h.bank _⟩
  · exact hc.subset_left_of_subset_union (h.isOpen _) (h.isOpen _) h.disjoint sub
      ⟨_,hb,h.bank _⟩

/-- Join any other exit to the correct bank by its actual edge and a
subarc of the square. This proves the side test even when the outside
neighbor is the very same vertex as for the tip. -/
theorem Rim.exit_side (B : Rim C) (hc : Crossing (domain T hn he) (a.map Subtype.val))
    (ht : (a.map Subtype.val).getLast? = some tip) (cut : C.Crosscut {w | w ∈ expand a} U)
    (hp : Contact T N ε tip p)
    (hs : ∀ q ∈ Skin T N ε, C.label (B.view q) ∈ expand a →
      CutSupport T N ε (a.map Subtype.val) tip p q)
    (hz : Contact T N ε u z) (hne : u ≠ tip) {b : Bool} (ho : 0 < orient b p z) :
    B.view (T.pos u) ∈ U b := by
  have hr : 0 < hi T N ε := by unfold hi; linarith [he.2,T.dMax_pos]
  obtain ⟨A,ha,hz',hb,ha'⟩ := rim_arc hr hp.positive hz.2.1 hz.positive ho
  let S := closedSeg (T.pos u) z ∪ A
  have hS : IsPreconnected S := (seg_connected _ _).union z (seg_right _ _) hz' ha
  have hsub : S ⊆ Skin T N ε := by
    rintro q (h|h)
    · exact hz.strip h
    · obtain ⟨hy,heq,_⟩ := ha' q h
      exact ⟨hy,by linarith [T.dMax_pos],heq.le⟩
  have hc' := hS.image B.view (B.continuous.mono hsub)
  have hbank : C.bank b ∈ B.view '' S := ⟨_,Or.inr hb,B.bank b⟩
  refine side_of_connected cut hc' ?_ hbank ⟨_,Or.inl (seg_left _ _),rfl⟩
  rintro _ ⟨q,hq,rfl⟩ h
  have hsup := hs q (hsub hq) h
  rcases hq with hq | hq
  · exact hz.clear hp hc ht hne hq hsup
  · exact (ha' q hq).2.2 (hsup.on_rim hc hp (ha' q hq).2.1)

/-! ### From the subdivided crossing catalogue to the gate interfaces -/

variable {A : Drawing (domain T hn he) F}

/-- Retain the geometric side interpretation while erasing auxiliary
edge sites and relabelling the finite belt. -/
def Chart (C : Cells (refined (domain T hn he)) X) (A : Drawing (domain T hn he) F) : Prop :=
  ∀ i, ∃ (a : List (domain T hn he).belt) (U : Bool → Set X),
    F.path i = a.map Subtype.val ∧ C.Crosscut {w | w ∈ expand a} U ∧
    ∀ (v : (domain T hn he).belt) (z : X), C.label z = Sum.inl v →
      (v.val ∈ A.right i ↔ z ∈ U true)

/-- A single tip mark works simultaneously for every supporting face
and for every actual exit edge from every other outer vertex. -/
theorem Rim.order (B : Rim C) (ch : Chart C A) (i : Fin n) :
    ∃ p, Contact T N ε (F.tip i) p ∧
      ∀ θ, Aligned θ → normal θ (T.pos (F.tip i)) = box (T.pos (F.tip i)) →
      ∀ u z, Contact T N ε u z → u ≠ F.tip i → normal θ z = hi T N ε →
        (u ∈ A.right i → tangent θ z ≤ tangent θ p) ∧
        (u ∉ A.right i → tangent θ p ≤ tangent θ z) := by
  obtain ⟨a,U,ha,hcut,hside⟩ := ch i
  have hc := A.proper i
  have ht := A.tip i
  rw [ha] at hc ht
  obtain ⟨p,hp,hs⟩ := B.cut_support hc ht
  refine ⟨p,hp,?_⟩
  intro θ hθ hface u z hz hne he'
  obtain ⟨v,ha',hv,hout,_⟩ := hz.2.2
  have hu : u ∈ (domain T hn he).outer := ⟨hz.1,v,ha',hv,hout.le⟩
  let y : (domain T hn he).belt := ⟨u,(domain T hn he).outer_mem hu⟩
  have hy : u ∈ A.right i ↔ B.view (T.pos u) ∈ U true :=
    hside y _ (B.vertex y hu)
  have htang := hp.tangent_order hn he.2 hθ hface hz.2.1 he'
  constructor
  · intro h
    by_contra! hlt
    exact Set.disjoint_left.mp hcut.disjoint (hy.mp h)
      (B.exit_side hc ht hcut hp hs hz hne (htang.1 hlt))
  · intro h
    by_contra! hlt
    exact h (hy.mpr (B.exit_side hc ht hcut hp hs hz hne (htang.2 hlt)))

/-- All local geometry fields, including the orientation along the
outer face. No hypothesis on the colors or selected run is used. -/
theorem geometry_of_order (g : Generic T N ε)
    (order : ∀ i, ∃ p, Contact T N ε (F.tip i) p ∧
      ∀ θ, Aligned θ → normal θ (T.pos (F.tip i)) = box (T.pos (F.tip i)) →
      ∀ u z, Contact T N ε u z → u ≠ F.tip i → normal θ z = hi T N ε →
        (u ∈ A.right i → tangent θ z ≤ tangent θ p) ∧
        (u ∉ A.right i → tangent θ p ≤ tangent θ z))
    (seen : ∀ i v, v ∈ F.seen i ↔ v ∈ F.path i ∨ v ∈ A.right i)
    (nested : ∀ i j, i < j → (F.path i).Disjoint (F.path j) → F.seen i ⊆ F.seen j) :
    Geometry T ε (2*N) A := by
  refine ⟨fun _ _ h => h, fun v hv => hv.2.le, fun _ => domain_belt,
    fun h => domain_interior h, fun _ _ h => h, ?_, ?_, ?_, nested, ?_⟩
  · intro u v hu hadj hv hhi
    exact ⟨buffered_iff.mp (domain_belt.mp hu).1,v,hadj,hv,hhi.le⟩
  · exact fun v hv _ => g.outer.vertex v hv
  · intro i v
    exact (seen i v).trans or_comm
  · intro i θ hθ hface
    obtain ⟨p,hp,ho⟩ := order i
    refine ⟨p,hp.near,hp.2.1,?_⟩
    intro u v hu hne hadj hv hhi z hz heq hn'
    exact ho θ hθ hface u z ⟨hu.1,heq,v,hadj,hv,hhi,hz⟩ hne hn'

theorem geometry (g : Generic T N ε) (B : Rim C) (ch : Chart C A)
    (seen : ∀ i v, v ∈ F.seen i ↔ v ∈ F.path i ∨ v ∈ A.right i)
    (nested : ∀ i j, i < j → (F.path i).Disjoint (F.path j) → F.seen i ⊆ F.seen j) :
    Geometry T ε (2*N) A :=
  geometry_of_order g (B.order ch) seen nested

/-- The original single-crosscut condition from `Square.from_crosscuts`. -/
def Cuts (C : Cells (refined (domain T hn he)) X) : Prop :=
  ∀ a : List (domain T hn he).belt,
    Crossing (domain T hn he) (a.map Subtype.val) →
    ∃ U, C.Crosscut {w | w ∈ expand a} U

/-- An uncolored catalogue with the full gate geometry. This record
can be fixed before any of the trial parameters or colors are chosen. -/
structure Catalogue (T : PeriodicTriangulation) {N ε : ℝ}
    (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax) where
  n : ℕ
  family : Family T.V n
  drawing : Drawing (domain T hn he) family
  fits : Fits T N ε family
  injective : Function.Injective family.path
  geometry : Geometry T ε (2*N) drawing
  last : ∀ {m : ℕ} {ω : T.V → Bool} {run : History n (m+1)}, family.Run ω run →
    family.sites run = family.seen (run (Fin.last m)).1

/-- The strengthened `from_crosscuts` statement. Use the same underlying
catalogue, before its geometric witnesses and strict nesting are erased.
Nesting is a consequence of the sweep priority on the subdivided graph,
for all disjoint ordered pairs, even those that never occur in a run. -/
theorem from_crosscuts_geometry (g : Generic T N ε) (B : Rim C) (cut : Cuts C) :
    ∃ K : Catalogue T hn he, Chart C K.drawing := by
  let D := domain T hn he
  have hf : D.belt.Finite := Finset.finite_toSet _
  let _ := hf.fintype
  have hclosed : ∀ ⦃u v⦄, D.H.Adj u v → v ∈ D.belt → u ∈ D.belt := by
    intro u v h _
    exact mem_sites he.1 h.2.1 h.1
  have hc : C.banks.Cuts := by
    apply Envelope.Belt.cuts_of_crosscuts C
    intro a ha
    refine cut a (Envelope.Belt.crossing_iff.mpr ⟨Envelope.Belt.proper_map.mpr ha, ?_⟩)
    intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  let A := Envelope.Belt.drawing C.banks hc hclosed
  let F := Envelope.Belt.family C.banks hc
  have hs : ∀ i v, v ∈ F.seen i ↔ v ∈ F.path i ∨ v ∈ A.right i :=
    fun _ _ => Envelope.Belt.seen_iff C.banks hc
  have hch : Chart C A := by
    intro i
    obtain ⟨U,hU⟩ := cut ((Envelope.Subdivision.family C.banks hc).path i) (A.proper i)
    exact ⟨_,U,rfl,hU,fun _ _ hz => Envelope.Belt.right_topological hc hU hz⟩
  have hnested : ∀ i j, i < j → (F.path i).Disjoint (F.path j) → F.seen i ⊆ F.seen j :=
    fun _ _ hij hd => (Envelope.Belt.seen_ssubset C.banks hc hij hd).1
  exact ⟨⟨_,F,A,fits_of_drawing A (fun i v => (hs i v).mp),
    Envelope.Belt.path_injective C.banks hc,geometry g B hch hs hnested,
    fun h => Envelope.Belt.run_sites C.banks hc h⟩,hch⟩

theorem Catalogue.trial_extensions (K : Catalogue T hn he)
    {s L η : ℝ} {l count : ℕ} {p : unitInterval} {f : ℝ → ℝ} {ω : T.V → Bool}
    (sc : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (ho : ω ∈ trial T K.family count N ε η) :
    ∃ k < count, ∃ run : History K.n k, K.family.Run ω run ∧
      ∀ {m : ℕ} {start : Fin m → T.V} (place : Placement K.drawing start)
        {word : Fin m → Bool} {original : Fin m → List T.V},
        TurnOrder place → (∀ j, box (T.pos (start j)) ≤ N + 2*T.dMax) →
        Arms (domain T hn he) ω start word original →
        Nonempty (Realization T ω ε η (2*N) place run word original) := by
  obtain ⟨k,hk,run,hr,extend⟩ := ScreenGates.trial_extensions K.fits sc hR he ho
  refine ⟨k,hk,run,hr,?_⟩
  intro m start place word original ht hs ha
  exact extend place K.geometry ht hs ha

/-! ### An alternative without filling the faces

For an actual planar drawing it is inconvenient to label every component
of the complement by an unused subdivision site. Instead record the open
sides of every proper cut. Two sites are adjacent in the access graph
when no cut avoiding both separates them. There are only finitely many
cuts. The open conditions imposed by all cuts missing a point therefore
hold simultaneously in a neighborhood of that point.
-/

namespace Profiles

open Envelope (Rectangle Banks Candidate)
variable {W : Type} {D : Rectangle W}

/-- The side occupied by an ordinary point of the drawing is either
defined for every cut or agrees throughout with a marked site. Points
on an open edge, for example, can use its midpoint. -/
structure System (D : Rectangle W) where
  area : Set ℂ
  bank : Bool → ℂ
  mark : W → ℂ
  side : Candidate D → Bool → Set ℂ
  opened : ∀ i b, IsOpen (side i b)
  connected : ∀ i b, IsPreconnected (area ∩ side i b)
  disjoint : ∀ i, Disjoint (side i true) (side i false)
  starts : ∀ i b, bank b ∈ area ∩ side i b
  off : ∀ i v, v ∉ i.val ↔ ∃ b, mark v ∈ side i b
  marked : ∀ v, mark v ∈ area
  limits : ∀ i v, v ∈ i.val → ∀ b, mark v ∈ closure (area ∩ side i b)
  step : ∀ {u v}, D.graph.Adj u v → ∀ i b c, mark u ∈ side i b → mark v ∈ side i c → b = c
  cover : ∀ z ∈ area, (∀ i, ∃ b, z ∈ side i b) ∨ ∃ v, ∀ i b, mark v ∈ side i b ↔ z ∈ side i b

namespace System

variable (P : System D)

def compatible (x y : ℂ) : Prop :=
  ∀ i b c, x ∈ P.side i b → y ∈ P.side i c → b = c

def banks : Banks D where
  graph := {
    Adj u v := u ≠ v ∧ P.compatible (P.mark u) (P.mark v)
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun i b c hb hc => (h.2 i c b hc hb).symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  extendsGraph := fun {_ _} h => ⟨h.ne,P.step h⟩
  seed b := {v | P.compatible (P.bank b) (P.mark v)}

theorem unique {i : Candidate D} {x : ℂ} {b c : Bool} (h : x ∈ P.side i b)
    (k : x ∈ P.side i c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (Set.disjoint_left.mp (P.disjoint i) k h).elim
  · exact (Set.disjoint_left.mp (P.disjoint i) h k).elim
  · rfl

variable {b : Bool} {v : W}

theorem sound (i : Candidate D) (h : P.banks.OpenSide b {u | u ∈ i.val} v) :
    P.mark v ∈ P.side i b := by
  obtain ⟨ha,hn⟩ := h
  induction ha with
  | @seed v h =>
    obtain ⟨c,hc⟩ := (P.off i v).mp hn
    have e := h i b c (P.starts i b).2 hc
    exact e.symm ▸ hc
  | @step u v _ hu e ih =>
    obtain ⟨c,hc⟩ := (P.off i v).mp hn
    have eq := e.2 i b c (ih hu) hc
    exact eq.symm ▸ hc

def follows (x y : ℂ) : Prop := ∀ i b, x ∈ P.side i b → y ∈ P.side i b

def accessible (i : Candidate D) (b : Bool) : Set ℂ :=
  {y | P.follows (P.bank b) y ∨
    ∃ v, P.banks.OpenSide b {u | u ∈ i.val} v ∧ P.follows (P.mark v) y}

theorem approach {i : Candidate D} {y : ℂ} (h : y ∈ P.accessible i b)
    (hv : P.follows (P.mark v) y) : P.banks.Approach b {u | u ∈ i.val} v := by
  rcases h with h | ⟨u,hu,h⟩
  · exact .seed (fun j c d hc hd => P.unique (h j c hc) (hv j d hd))
  by_cases e : u = v
  · exact e ▸ hu.1
  exact .step hu.1 hu.2 ⟨e,fun j c d hc hd => P.unique (h j c hc) (hv j d hd)⟩

variable [Fintype W]

theorem follows_open (x : ℂ) : IsOpen {y | P.follows x y} := by
  have he : {y | P.follows x y} = ⋂ i, ⋂ b, ⋂ (_ : x ∈ P.side i b), P.side i b := by
    ext y; simp [follows]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun _ => P.opened i b

private lemma access_open (i : Candidate D) (b : Bool) : IsOpen (P.accessible i b) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro y (h|⟨v,hv,h⟩)
  · exact ⟨_,fun _ h' => Or.inl h',P.follows_open _,h⟩
  · exact ⟨_,fun _ h' => Or.inr ⟨v,hv,h'⟩,P.follows_open _,h⟩

private lemma nearby {i : Candidate D} {x : ℂ} (h : x ∈ closure (P.accessible i b)) :
    ∃ y ∈ P.accessible i b, P.follows x y := by
  obtain ⟨y,hy,hz⟩ := mem_closure_iff.mp h _ (P.follows_open x)
    (show P.follows x x from fun _ _ h => h)
  exact ⟨y,hz,hy⟩

private lemma access_closed {i : Candidate D} {x : ℂ} (hx : x ∈ P.area ∩ P.side i b)
    (h : x ∈ closure (P.accessible i b)) : x ∈ P.accessible i b := by
  obtain ⟨y,hy,hxy⟩ := P.nearby h
  rcases P.cover x hx.1 with hfree | ⟨v,hv⟩
  · have lift {p : ℂ} (hp : P.follows p y) : P.follows p x := by
      intro j c hc
      obtain ⟨d,hd⟩ := hfree j
      exact P.unique (hxy j d hd) (hp j c hc) ▸ hd
    rcases hy with hy | ⟨v,hv,hy⟩
    · exact Or.inl (lift hy)
    · exact Or.inr ⟨v,hv,lift hy⟩
  · have hm : P.follows (P.mark v) x := fun j c => (hv j c).mp
    refine Or.inr ⟨v,⟨P.approach hy (fun j c h => hxy j c (hm j c h)),?_⟩,hm⟩
    exact (P.off i v).mpr ⟨b,(hv i b).mpr hx.2⟩

private lemma access (i : Candidate D) (b : Bool) : P.area ∩ P.side i b ⊆ P.accessible i b := by
  intro x hx
  by_contra hn
  have hb : P.bank b ∈ P.accessible i b := Or.inl fun _ _ h => h
  have hcov : P.area ∩ P.side i b ⊆ closure (P.accessible i b) ∪ (P.accessible i b)ᶜ :=
    fun z _ => (Classical.em (z ∈ P.accessible i b)).imp_left (fun h => subset_closure h)
  obtain ⟨y,hy,hc,hn'⟩ := isPreconnected_closed_iff.mp (P.connected i b) _ _
    isClosed_closure (P.access_open i b).isClosed_compl hcov
    ⟨_,P.starts i b,subset_closure hb⟩ ⟨_,hx,hn⟩
  exact hn' (P.access_closed hy hc)

theorem side_iff (i : Candidate D) :
    P.banks.OpenSide b {u | u ∈ i.val} v ↔ P.mark v ∈ P.side i b := by
  refine ⟨P.sound i,fun h => ⟨?_,(P.off i v).mpr ⟨b,h⟩⟩⟩
  exact P.approach (P.access i b ⟨P.marked v,h⟩) (fun _ _ h => h)

theorem cuts : P.banks.Cuts := by
  intro l hl
  let i : Candidate D := ⟨l,hl⟩
  refine Envelope.Banks.minimal_of_approach (fun _ h k =>
    Set.disjoint_left.mp (P.disjoint i) (P.sound i h) (P.sound i k)) ?_
  intro v hv b
  obtain ⟨_,hy,hm⟩ := P.nearby (closure_mono (P.access i b) (P.limits i v hv b))
  exact P.approach hy hm

end System
end Profiles

/-- An ordinary planar crosscut conclusion on a closed rectangle.
The open sets may extend past the rectangle. Only their intersections
with it need be connected. -/
structure Split (area stroke : Set ℂ) (bank : Bool → ℂ) (U : Bool → Set ℂ) : Prop where
  opened : ∀ b, IsOpen (U b)
  connected : ∀ b, IsPreconnected (area ∩ U b)
  disjoint : Disjoint (U true) (U false)
  starts : ∀ b, bank b ∈ area ∩ U b
  complement : ∀ z ∈ area, z ∉ stroke ↔ z ∈ U true ∪ U false
  limits : ∀ z ∈ stroke, ∀ b, z ∈ closure (area ∩ U b)

theorem Split.one_side {area stroke S : Set ℂ} {bank : Bool → ℂ} {U : Bool → Set ℂ}
    {b : Bool} (h : Split area stroke bank U) (hc : IsPreconnected S) (hs : S ⊆ area)
    (hf : ∀ z ∈ S, z ∉ stroke) (hx : x ∈ S) (hb : x ∈ U b) : S ⊆ U b := by
  have sub : S ⊆ U true ∪ U false := fun z hz => (h.complement z (hs hz)).mp (hf z hz)
  cases b
  · exact hc.subset_right_of_subset_union (h.opened _) (h.opened _) h.disjoint sub ⟨x,hx,hb⟩
  · exact hc.subset_left_of_subset_union (h.opened _) (h.opened _) h.disjoint sub ⟨x,hx,hb⟩

namespace Profiles

open Envelope (Rectangle Candidate)
variable {W : Type} {D : Rectangle W}

/-- Only sites used by a crossing need a nonempty drawing. In particular
unused unordered pairs require no points in the complement. -/
structure Picture (D : Rectangle W) where
  area : Set ℂ
  bank : Bool → ℂ
  bank_inside : bank true ∈ area
  piece : W → Set ℂ
  inside : ∀ w, piece w ⊆ area
  disjoint : ∀ {u v z}, z ∈ piece u → z ∈ piece v → u = v
  connected : ∀ w, IsPreconnected (piece w)
  incident : ∀ {u v}, D.graph.Adj u v →
    (piece u).Nonempty ∧ (piece v).Nonempty ∧ IsPreconnected (piece u ∪ piece v)
  active : ∀ i : Candidate D, ∀ v ∈ i.val, (piece v).Nonempty

namespace Picture

variable (P : Picture D)

def trace (l : List W) : Set ℂ := {z | ∃ v ∈ l, z ∈ P.piece v}

def mark (w : W) : ℂ :=
  if h : (P.piece w).Nonempty then h.choose else P.bank true

lemma mem {w : W} (h : (P.piece w).Nonempty) : P.mark w ∈ P.piece w := by
  rw [mark,dite_eq_left h]
  exact h.choose_spec

variable {P} {V : Candidate D → Bool → Set ℂ}

def Divides (P : Picture D) (V : Candidate D → Bool → Set ℂ) : Prop :=
  ∀ i, Split P.area (P.trace i.val) P.bank (V i)

variable (h : P.Divides V)

lemma clear {i : Candidate D} {w : W} (hw : w ∉ i.val) (hz : z ∈ P.piece w) :
    z ∉ P.trace i.val := by
  rintro ⟨v,hv,h⟩
  exact hw ((P.disjoint h hz) ▸ hv)

include h in
lemma same {w : W} (hx : x ∈ P.piece w) (hy : y ∈ P.piece w) (i : Candidate D) (b : Bool)
    (hb : x ∈ V i b) : y ∈ V i b := by
  have hn : w ∉ i.val := fun hw =>
    (h i).complement x (P.inside w hx) |>.mpr
      (by cases b <;> simp [hb]) <| ⟨w,hw,hx⟩
  exact (h i).one_side (P.connected w) (P.inside w) (fun _ hz => clear hn hz) hx hb hy

def system (h : P.Divides V) : System D where
  area := P.area
  bank := P.bank
  mark := P.mark
  side := V
  opened i := (h i).opened
  connected i := (h i).connected
  disjoint i := (h i).disjoint
  starts i := (h i).starts
  off := by
    intro i w
    by_cases hw : (P.piece w).Nonempty
    · have hm := P.mem hw
      constructor
      · intro hn
        rcases ((h i).complement _ (P.inside _ hm)).mp (clear hn hm) with h' | h'
        · exact ⟨true,h'⟩
        · exact ⟨false,h'⟩
      · rintro ⟨b,hb⟩ hi
        exact ((h i).complement _ (P.inside _ hm)).mpr (by cases b <;> simp [hb]) ⟨_,hi,hm⟩
    · rw [mark,dite_eq_right hw]
      exact ⟨fun _ => ⟨_,((h i).starts true).2⟩,fun _ hi => hw (P.active i w hi)⟩
  marked := by
    intro w
    by_cases hw : (P.piece w).Nonempty
    · exact P.inside w (P.mem hw)
    · rw [mark,dite_eq_right hw]
      exact P.bank_inside
  limits := fun i w hw => (h i).limits _ ⟨_,hw,P.mem (P.active i w hw)⟩
  step := by
    intro u v e i b c hb hc
    obtain ⟨hu,hv,hs⟩ := P.incident e
    have hm := P.mem hu
    have hn := P.mem hv
    have hf : ∀ z ∈ P.piece u ∪ P.piece v, z ∉ P.trace i.val := by
      rintro z (hz|hz)
      · exact ((h i).complement z (P.inside _ hz)).mpr
          (by have h' := same h hm hz i b hb; cases b <;> simp [h'])
      · exact ((h i).complement z (P.inside _ hz)).mpr
          (by have h' := same h hn hz i c hc; cases c <;> simp [h'])
    have ht := (h i).one_side hs (Set.union_subset (P.inside u) (P.inside v)) hf
      (Or.inl hm) hb (Or.inr hn)
    cases b <;> cases c
    · rfl
    · exact (Set.disjoint_left.mp (h i).disjoint hc ht).elim
    · exact (Set.disjoint_left.mp (h i).disjoint ht hc).elim
    · rfl
  cover := by
    intro z hz
    by_cases hn : ∃ w, z ∈ P.piece w
    · obtain ⟨w,hw⟩ := hn
      have hm := P.mem (show (P.piece w).Nonempty from ⟨_,hw⟩)
      exact Or.inr ⟨w,fun i b => ⟨same h hm hw i b,same h hw hm i b⟩⟩
    left
    intro i
    have hf : z ∉ P.trace i.val := fun ⟨w,_,hw⟩ => hn ⟨w,hw⟩
    rcases ((h i).complement z hz).mp hf with hr|hl
    · exact ⟨true,hr⟩
    · exact ⟨false,hl⟩

end Picture
end Profiles

/-! ### Concrete primal attachments -/

def slab (T : PeriodicTriangulation) (N ε : ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ lo T N ε ≤ box z ∧ box z ≤ hi T N ε}

lemma skin_subset (hn : 20*T.dMax ≤ N) (he : ε ≤ T.dMax) :
    Skin T N ε ⊆ slab T N ε := by
  rintro z ⟨a,b,c⟩
  exact ⟨a,by unfold hi at b; unfold lo; linarith [T.dMax_pos],c⟩

def blend (x y : ℂ) (t : ℝ) := ((1-t : ℝ) : ℂ)*x + (t : ℂ)*y

private lemma blend_comp (x y : ℂ) (t r : ℝ) :
    blend x (blend x y t) r = blend x y (r*t) := by
  unfold blend; push_cast; ring

private lemma seg_split (hz : z ∈ openSeg x y) :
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

private lemma first_inner {a : ℝ} (hx : a < box x) (hy : box y ≠ a)
    (hz : z ∈ closedSeg x y) (he : box z = a) :
    ∃ p ∈ openSeg x y, box p = a ∧ ∀ q ∈ closedSeg x p, q ≠ p → a < box q := by
  let f := fun t : ℝ => box (blend x y t)
  have hc : Continuous f := by unfold f box blend; fun_prop
  let E := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Iic a
  have hE : IsCompact E := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  have hne : E.Nonempty := by
    obtain ⟨t,ht,ht',rfl⟩ := hz
    exact ⟨t,⟨ht,ht'⟩,he.le⟩
  obtain ⟨t,ht,hmin⟩ := hE.exists_isLeast hne
  have h₀ : f 0 = box x := by simp [f,blend]
  have h₁ : f 1 = box y := by simp [f,blend]
  have hle : f t ≤ a := ht.2
  have heq : f t = a := by
    obtain ⟨s,hs,he'⟩ := intermediate_value_Icc' ht.1.1 hc.continuousOn
      (show a ∈ Set.Icc (f t) (f 0) from ⟨hle,by linarith⟩)
    have hts : t ≤ s := hmin ⟨⟨hs.1,hs.2.trans ht.1.2⟩,he'.le⟩
    rwa [le_antisymm hts hs.2]
  have hp : 0 < t := lt_of_le_of_ne ht.1.1 (by intro h; rw [← h,h₀] at heq; linarith)
  have hp' : t < 1 := lt_of_le_of_ne ht.1.2 (by intro h; rw [h,h₁] at heq; contradiction)
  refine ⟨blend x y t,⟨t,hp,hp',rfl⟩,heq,?_⟩
  rintro q ⟨s,hs,hs',eq⟩ hn
  have hlt : s < 1 := lt_of_le_of_ne hs' (by rintro rfl; exact hn (by simpa using eq))
  change q = blend x (blend x y t) s at eq
  rw [blend_comp] at eq
  rw [eq]
  by_contra! hbad
  exact (mul_lt_of_lt_one_left hp hlt).not_ge
    (hmin ⟨⟨mul_nonneg hs hp.le,by nlinarith⟩,hbad⟩)

private lemma op_cl {a b : ℂ} (h : z ∈ openSeg a b) : z ∈ closedSeg a b := by
  obtain ⟨t,h₀,h₁,ht⟩ := h
  exact ⟨t,h₀.le,h₁.le,ht⟩

/-- At an entry the terminal segment stops at the first intersection.
At an exit it follows a fixed witness edge to the outer square. -/
structure Stub (T : PeriodicTriangulation) (N ε : ℝ) (u : T.V) (p : ℂ) : Prop where
  base : u ∈ belt T N ε
  edge : p = T.pos u ∨ ∃ v, T.G.Adj u v ∧ ¬ (graph T N ε).Adj u v ∧
    p ∈ openSeg (T.pos u) (T.pos v)
  stays : closedSeg (T.pos u) p ⊆ slab T N ε
  enters : u ∈ entry T N ε → box p = lo T N ε ∧
    ∀ q ∈ closedSeg (T.pos u) p, q ≠ p → lo T N ε < box q
  exits : u ∈ exitSites T N ε → Contact T N ε u p
  plain : u ∉ entry T N ε → u ∉ exitSites T N ε → p = T.pos u

theorem Generic.stub (g : Generic T N ε) (hn : 20*T.dMax ≤ N) (hu : u ∈ belt T N ε) :
    ∃ p, Stub T N ε u p := by
  have sep : u ∈ entry T N ε → u ∉ exitSites T N ε :=
    fun h => Set.disjoint_left.mp (separate hn g.range.2) h
  by_cases hi' : u ∈ entry T N ε
  · obtain ⟨_,v,ha,hv,z,hz,he⟩ := hi'
    have hv' := g.inner.vertex v ⟨_,ha.symm⟩
    obtain ⟨p,hp,h₀,h₁⟩ := first_inner hu.2 hv' hz he
    have hentry : u ∈ entry T N ε := ⟨hu,v,ha,hv,z,hz,he⟩
    have hlo : lo T N ε ≤ hi T N ε := by unfold hi lo; linarith [g.range.2,T.dMax_pos]
    refine ⟨p,hu,Or.inr ⟨v,ha,fun h => (h.2.2.2 z hz).ne he.symm,hp⟩,?_,
      fun _ => ⟨h₀,h₁⟩,fun h => (sep hentry h).elim,fun h => (h hentry).elim⟩
    intro q hq
    refine ⟨(seg_im hu.1.1 (seg_im hu.1.1 hv (op_cl hp)) hq).le, ?_,
      seg_box hu.1.2 (h₀.le.trans hlo) hq⟩
    by_cases h : q = p
    · exact h.symm ▸ h₀.ge
    exact (h₁ q hq h).le
  by_cases ho : u ∈ exitSites T N ε
  · obtain ⟨p,hp⟩ := g.contact ho
    obtain ⟨v,ha,hv,hb,t,ht,ht',eq⟩ := hp.2.2
    have hs : 0 < t := lt_of_le_of_ne ht (by
      intro h; rw [← h] at eq; simp at eq
      exact hu.1.2.ne (eq ▸ hp.2.1))
    have hs' : t < 1 := lt_of_le_of_ne ht' (by
      intro h; rw [h] at eq; simp at eq
      exact hb.ne' (eq ▸ hp.2.1))
    exact ⟨p,hu,Or.inr ⟨v,ha,fun h => hb.not_ge h.2.2.1.1.2.le,t,hs,hs',eq⟩,
      fun _ hz => skin_subset hn g.range.2 (hp.strip hz),
      fun h => (hi' h).elim,fun _ => hp,fun _ h => (h ho).elim⟩
  refine ⟨T.pos u,hu,Or.inl rfl,?_,fun h => (hi' h).elim,fun h => (ho h).elim,fun _ _ => rfl⟩
  rintro q ⟨t,_,_,e⟩
  have h : q = T.pos u := by rw [e]; push_cast; ring
  rw [h]
  exact ⟨hu.1.1.le,hu.2.le,hu.1.2.le⟩

namespace Stub

theorem supported (s : Stub T N ε u p) (hz : z ∈ closedSeg (T.pos u) p) :
    z = T.pos u ∨ ∃ v, T.G.Adj u v ∧ ¬ (graph T N ε).Adj u v ∧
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

lemma no_vertex (s : Stub T N ε u p) (hv : ∃ w, T.G.Adj v w)
    (hz : T.pos v ∈ closedSeg (T.pos u) p) : v = u := by
  rcases s.supported hz with h|⟨w,ha,_,h⟩
  · exact T.pos_injective h
  obtain ⟨_,he⟩ := hv
  obtain ⟨_,_,ht⟩ := T.mem_triVerts_of_adj he
  exact (T.vertex_not_mem_openSeg ht ha h).elim

/-- Two entry vertices may choose the same omitted edge. An overlap
of their initial subsegments would keep that whole edge on or above
the inner level, contradicting the generic choice at an edge minimum. -/
theorem unique {q : ℂ} (g : Generic T N ε) (s : Stub T N ε u p) (t : Stub T N ε v q)
    (hu : ∃ w, T.G.Adj u w) (hv : ∃ w, T.G.Adj v w)
    (hz : z ∈ closedSeg (T.pos u) p) (hz' : z ∈ closedSeg (T.pos v) q) : u = v := by
  rcases s.supported hz with rfl|⟨w,ha,hn,hw⟩
  · exact t.no_vertex hu hz'
  rcases t.supported hz' with rfl|⟨a,hb,_,ha'⟩
  · exact (s.no_vertex hv hz).symm
  have eq : s(u,w) = s(v,a) := by
    by_contra h
    exact Set.disjoint_left.mp (T.edges_planar ha hb h) hw ha'
  rcases Sym2.eq_iff.mp eq with ⟨he,_⟩|⟨_,rfl⟩
  · exact he
  exfalso
  have le (y : ℂ) (hy : y ∈ closedSeg (T.pos u) (T.pos w)) : lo T N ε ≤ box y := by
    rcases seg_split hw hy with h|h
    · exact (s.stays (seg_trans hz h)).2.1
    · exact (t.stays (seg_trans hz' h)).2.1
  refine hn ⟨ha,s.base,t.base,?_⟩
  intro y hy
  refine lt_of_le_of_ne (le y hy) ?_
  intro h
  obtain ⟨z,hz,he⟩ := g.inner.enters ha hy h.symm
  exact he.not_ge (le _ hz)

lemma avoids {a b : T.V} (s : Stub T N ε u p) (hu : ∃ w, T.G.Adj u w)
    (e : (graph T N ε).Adj a b) (hz : z ∈ closedSeg (T.pos u) p) :
    z ∉ openSeg (T.pos a) (T.pos b) := by
  rcases s.supported hz with rfl|⟨w,ha,hn,hw⟩
  · obtain ⟨_,he⟩ := hu
    obtain ⟨_,_,ht⟩ := T.mem_triVerts_of_adj he
    exact T.vertex_not_mem_openSeg ht e.1
  have hne : s(u,w) ≠ s(a,b) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hn e
    · exact hn e.symm
  exact Set.disjoint_left.mp (T.edges_planar ha e.1 hne) hw

lemma bare (s : Stub T N ε u p) (hn : 20*T.dMax ≤ N) (he : ε ≤ T.dMax)
    (h : u ∉ exitSites T N ε) (hs : z ∈ Skin T N ε)
    (hz : z ∈ closedSeg (T.pos u) p) : z = T.pos u := by
  by_cases ha : u ∈ entry T N ε
  · obtain ⟨heq,_⟩ := s.enters ha
    have hd : ‖z-p‖ ≤ T.dMax := by
      have hu : ‖T.pos u-p‖ ≤ T.dMax := by
        rcases s.edge with h|⟨_,hv,_,hp⟩
        · simpa [h] using T.dMax_nonneg
        · exact (Annular.edge_near hv (op_cl hp)).1
      obtain ⟨a,ha,ha',rfl⟩ := hz
      rw [show (((1-a : ℝ) : ℂ)*T.pos u + (a : ℂ)*p) - p =
        ((1-a : ℝ) : ℂ)*(T.pos u-p) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha')]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hu
    have hhi := hs.2.1
    unfold hi at hhi
    unfold lo at heq
    linarith [T.dMax_pos, box_le z p]
  obtain ⟨a,_,_,eq⟩ := hz
  rw [eq,s.plain ha h]
  push_cast
  ring

end Stub

/-! ### The actual drawing, with no labels for open faces -/

open Envelope.Subdivision (Site Incident erase)
open Envelope (Candidate)

/-- The choices consist solely of first-hit segments on primal edges.
They are made before any crossing or color is specified. -/
structure Attachments (T : PeriodicTriangulation) {N ε : ℝ}
    (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax) where
  point : (domain T hn he).belt → ℂ
  stub : ∀ u, Stub T N ε u.val (point u)

theorem Generic.attachments (g : Generic T N ε) (hn : 20*T.dMax ≤ N) :
    Nonempty (Attachments T hn he) := by
  choose f hf using fun u : (domain T hn he).belt =>
    g.stub hn (buffered_iff.mp (domain_belt.mp u.property).1)
  exact ⟨⟨f,hf⟩⟩

private lemma open_rev (x y : ℂ) : openSeg x y = openSeg y x := by
  have aux (x y : ℂ) : openSeg x y ⊆ openSeg y x := by
    rintro _ ⟨t,ht,ht',rfl⟩
    refine ⟨1-t,by linarith,by linarith,?_⟩
    push_cast; ring
  exact Set.Subset.antisymm (aux _ _) (aux _ _)

private lemma open_image (x y : ℂ) :
    openSeg x y = blend x y '' Set.Ioo (0 : ℝ) 1 := by
  ext z
  exact ⟨fun ⟨t,a,b,e⟩ => ⟨t,⟨a,b⟩,e.symm⟩,fun ⟨t,⟨a,b⟩,e⟩ => ⟨t,a,b,e.symm⟩⟩

private lemma open_conn (x y : ℂ) : IsPreconnected (openSeg x y) := by
  rw [open_image]
  exact isPreconnected_Ioo.image _ (by unfold blend; fun_prop)

private lemma open_union (x y p : ℂ) :
    IsPreconnected (closedSeg x p ∪ openSeg x y) := by
  have h : x ∈ closure (openSeg x y) := by
    rw [open_image]
    have hc : Continuous (blend x y) := by unfold blend; fun_prop
    have h₀ : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; simp
    apply mem_closure_iff.mpr
    intro U hu hx
    obtain ⟨t,ht,ht'⟩ := mem_closure_iff.mp h₀ _ (hu.preimage hc)
      (by simpa [blend] using hx)
    exact ⟨_,ht,t,ht',rfl⟩
  have hu := (open_conn x y).subset_closure (Set.subset_insert x _) (Set.insert_subset h subset_closure)
  have hv := (seg_connected x p).union x (seg_left _ _) (Set.mem_insert _ _) hu
  rwa [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left _ (seg_left _ _))] at hv

namespace Attachments

variable (P : Attachments T hn he)
local notation "K" => Reroute.Domain.belt (domain T hn he)

def piece : Site K → Set ℂ
  | .inl u => closedSeg (T.pos u.val) (P.point u)
  | .inr e => {z | ∃ a b : K, e = s(a,b) ∧ (graph T N ε).Adj a.val b.val ∧
      z ∈ openSeg (T.pos a.val) (T.pos b.val)}

theorem edge_eq {a b : K} (h : (graph T N ε).Adj a.val b.val) :
    P.piece (.inr s(a,b)) = openSeg (T.pos a.val) (T.pos b.val) := by
  ext z
  constructor
  · rintro ⟨u,v,he,_,hz⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · rwa [open_rev]
  · exact fun hz => ⟨a,b,rfl,h,hz⟩

theorem inside (w : Site K) : P.piece w ⊆ slab T N ε := by
  cases w with
  | inl v => exact (P.stub v).stays
  | inr e =>
    rintro z ⟨a,b,_,ha,hz⟩
    have hm := op_cl hz
    have hx := ha.2.1.1
    have hy := ha.2.2.1.1
    exact ⟨(seg_im hx.1 hy.1 hm).le,(ha.2.2.2 z hm).le,seg_box hx.2 hy.2.le hm⟩

theorem disjoint (g : Generic T N ε) {i j : Site K} (hi : z ∈ P.piece i)
    (hj : z ∈ P.piece j) : i = j := by
  cases i with
  | inl u =>
    have hu := (domain_belt.mp u.property).2
    cases j with
    | inl v =>
      exact congrArg _ (Subtype.ext (Stub.unique g (P.stub u) (P.stub v)
        hu (domain_belt.mp v.property).2 hi hj))
    | inr e =>
      obtain ⟨a,b,_,ha,hz⟩ := hj
      exact ((P.stub u).avoids hu ha hi hz).elim
  | inr e =>
    obtain ⟨a,b,rfl,ha,hz⟩ := hi
    cases j with
    | inl u =>
      exact ((P.stub u).avoids (domain_belt.mp u.property).2 ha hj hz).elim
    | inr d =>
      obtain ⟨c,f,rfl,hb,hw⟩ := hj
      have eq : s(a.val,b.val) = s(c.val,f.val) := by
        by_contra h
        exact Set.disjoint_left.mp (T.edges_planar ha.1 hb.1 h) hz hw
      apply congrArg Sum.inr
      rw [Sym2.eq_iff]
      exact (Sym2.eq_iff.mp eq).imp (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
        (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)

theorem connected (w : Site K) : IsPreconnected (P.piece w) := by
  cases w with
  | inl v => exact seg_connected _ _
  | inr e =>
    by_cases h : (P.piece (.inr e)).Nonempty
    · obtain ⟨z,a,b,rfl,ha,_⟩ := h
      rw [P.edge_eq ha]; exact open_conn _ _
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

private lemma adjacent {u : K} {e : Sym2 K} (hu : u ∈ e)
    (he' : e ∈ ((graph T N ε).induce K).edgeSet) :
    (P.piece (.inl u)).Nonempty ∧ (P.piece (.inr e)).Nonempty ∧
    IsPreconnected (P.piece (.inl u) ∪ P.piece (.inr e)) := by
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hu
  have ha : (graph T N ε).Adj u.val v.val := he'
  rw [P.edge_eq ha]
  exact ⟨⟨_,seg_left _ _⟩,⟨_,1/2,by norm_num,by norm_num,rfl⟩,open_union _ _ _⟩

theorem incident {i j : Site K} (h : (refined (domain T hn he)).graph.Adj i j) :
    (P.piece i).Nonempty ∧ (P.piece j).Nonempty ∧ IsPreconnected (P.piece i ∪ P.piece j) := by
  cases i <;> cases j
  · contradiction
  · exact P.adjacent h.1 h.2
  · obtain ⟨h₁,h₂,h₃⟩ := P.adjacent h.1 h.2
    exact ⟨h₂,h₁,Set.union_comm _ _ ▸ h₃⟩
  · contradiction

lemma active (i : Candidate (refined (domain T hn he))) (w : Site K) (hw : w ∈ i.val) :
    (P.piece w).Nonempty := by
  cases w with
  | inl u => exact ⟨_,seg_left _ _⟩
  | inr e =>
    rw [← Envelope.Subdivision.expand_erase i.property] at hw
    obtain ⟨u,_,v,_,ha,rfl⟩ := midpoint_edge
      (Envelope.Subdivision.proper_erase i.property).chain hw
    exact ⟨_,u,v,rfl,ha,1/2,by norm_num,by norm_num,rfl⟩

def picture (g : Generic T N ε) : Profiles.Picture (refined (domain T hn he)) where
  area := slab T N ε
  bank := corner (hi T N ε)
  bank_inside := by
    have hr : 0 < hi T N ε := by unfold hi; linarith [he.2,T.dMax_pos]
    refine ⟨le_rfl,?_,(corner_box hr true).le⟩
    rw [corner_box hr]
    unfold lo hi
    linarith [he.2,T.dMax_pos]
  piece := P.piece
  inside := P.inside
  disjoint := P.disjoint g
  connected := P.connected
  incident := P.incident
  active := P.active

end Attachments

namespace Attachments

variable (P : Attachments T hn he)
local notation "K" => Reroute.Domain.belt (domain T hn he)
local notation "D" => refined (domain T hn he)

/-- Union of the vertex stubs and open interiors of the consecutive
edges, with no thickening of the polygonal curve. -/
def stroke (a : List K) : Set ℂ := {z | ∃ i ∈ expand a, z ∈ P.piece i}

/-- This sole planar input refers to one actual polygonal crosscut
at a time. It does not quantify over sweeps, orders or colorings. -/
def PolygonCuts : Prop :=
  ∀ a : List K, Crossing (domain T hn he) (a.map Subtype.val) →
    ∃ U, Split (slab T N ε) (P.stroke a) (corner (hi T N ε)) U

/-- Exact interpretation of the strict right side for vertices and
chords in the resulting drawing. -/
def Represents (A : Drawing (domain T hn he) F) : Prop :=
  ∀ i, ∃ (a : List K) (U : Bool → Set ℂ),
    F.path i = a.map Subtype.val ∧ Split (slab T N ε) (P.stroke a) (corner (hi T N ε)) U ∧
    (∀ v : K, v.val ∈ A.right i ↔ T.pos v.val ∈ U true) ∧
    ∀ x y : K, (graph T N ε).Adj x.val y.val →
      ∀ z ∈ openSeg (T.pos x.val) (T.pos y.val), A.chord i x.val y.val ↔ z ∈ U true

theorem support (hc : Crossing (domain T hn he) (a.map Subtype.val))
    (ht : (a.map Subtype.val).getLast? = some tip) :
    ∃ p, Contact T N ε tip p ∧ ∀ z ∈ Skin T N ε, z ∈ P.stroke a →
      CutSupport T N ε (a.map Subtype.val) tip p z := by
  obtain ⟨v,hv,hv'⟩ := hc.finish
  have ho : tip ∈ (domain T hn he).outer := (Option.some.inj (hv'.symm.trans ht)) ▸ hv
  let t : K := ⟨tip,(domain T hn he).outer_mem ho⟩
  refine ⟨P.point t,(P.stub t).exits ho,?_⟩
  rintro z hs ⟨i,hi,hz⟩
  cases i with
  | inl u =>
    have hu : u.val ∈ a.map Subtype.val :=
      List.mem_map_of_mem (Envelope.Subdivision.vertex_mem.mp hi)
    by_cases h : u.val ∈ exitSites T N ε
    · have eq : u = t := Subtype.ext (Option.some.inj ((hc.last _ hu h).symm.trans ht))
      subst u
      exact Or.inl hz
    · exact Or.inr (Or.inl ⟨_,hu,(P.stub u).bare hn he.2 h hs hz⟩)
  | inr e =>
    obtain ⟨x,y,rfl,hxy,hz⟩ := hz
    exact Or.inr (Or.inr ⟨_,List.mem_map_of_mem (Envelope.Subdivision.endpoint_mem hi
        (Sym2.mem_iff.mpr (Or.inl rfl))),_,
      List.mem_map_of_mem (Envelope.Subdivision.endpoint_mem hi
        (Sym2.mem_iff.mpr (Or.inr rfl))),hxy,op_cl hz⟩)

theorem order (h : P.Represents A) (i : Fin n) :
    ∃ p, Contact T N ε (F.tip i) p ∧
      ∀ θ, Aligned θ → normal θ (T.pos (F.tip i)) = box (T.pos (F.tip i)) →
      ∀ u z, Contact T N ε u z → u ≠ F.tip i → normal θ z = hi T N ε →
        (u ∈ A.right i → tangent θ z ≤ tangent θ p) ∧
        (u ∉ A.right i → tangent θ p ≤ tangent θ z) := by
  obtain ⟨a,U,ha,hcut,hside,_⟩ := h i
  have hc := A.proper i
  have ht := A.tip i
  rw [ha] at hc ht
  obtain ⟨p,hp,hs⟩ := P.support hc ht
  refine ⟨p,hp,?_⟩
  intro θ hθ hface u z hz hne he'
  obtain ⟨v,ha',hv,hout,_⟩ := hz.2.2
  let y : K := ⟨u,mem_sites he.1 hz.1 ha'⟩
  have hy : u ∈ A.right i ↔ T.pos u ∈ U true := hside y
  have side {b : Bool} (ho : 0 < orient b p z) : T.pos u ∈ U b := by
    have hr : 0 < hi T N ε := by unfold hi; linarith [he.2,T.dMax_pos]
    obtain ⟨S,hS,hz',hb,hS'⟩ := rim_arc hr hp.positive hz.2.1 hz.positive ho
    have hcon := (seg_connected (T.pos u) z).union z (seg_right _ _) hz' hS
    have sub : closedSeg (T.pos u) z ∪ S ⊆ Skin T N ε := by
      rintro q (h|h)
      · exact hz.strip h
      obtain ⟨hy',heq,_⟩ := hS' q h
      exact ⟨hy',by linarith [T.dMax_pos],heq.le⟩
    refine hcut.one_side hcon (sub.trans (skin_subset hn he.2)) ?_
      (Or.inr hb) (hcut.starts b).2 (Or.inl (seg_left _ _))
    intro q hq hm
    have hsup := hs q (sub hq) hm
    rcases hq with hq | hq
    · exact hz.clear hp hc ht hne hq hsup
    · exact (hS' q hq).2.2 (hsup.on_rim hc hp (hS' q hq).2.1)
  have htang := hp.tangent_order hn he.2 hθ hface hz.2.1 he'
  exact ⟨fun h => le_of_not_gt fun hlt =>
    Set.disjoint_left.mp hcut.disjoint (hy.mp h) (side (htang.1 hlt)),
    fun h => le_of_not_gt fun hlt => h (hy.mpr (side (htang.2 hlt)))⟩

private lemma erase_crossing (i : Candidate D) :
    Crossing (domain T hn he) ((erase i.val).map Subtype.val) := by
  refine Envelope.Belt.crossing_iff.mpr ⟨Envelope.Belt.proper_map.mpr
    (Envelope.Subdivision.proper_erase i.property),?_⟩
  intro v hv
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  exact w.property

theorem divides (g : Generic T N ε) (cut : P.PolygonCuts) :
    ∃ V, (P.picture g).Divides V := by
  choose V hV using fun i : Candidate D => cut _ (erase_crossing i)
  refine ⟨V,fun i => ?_⟩
  have h : P.stroke (erase i.val) = (P.picture g).trace i.val := by
    unfold stroke
    rw [Envelope.Subdivision.expand_erase i.property]
    rfl
  have h' := hV i
  rw [h] at h'
  exact h'

private lemma interpretation [Fintype K] {g : Generic T N ε}
    {V : Candidate D → Bool → Set ℂ} (h : (P.picture g).Divides V)
    (closed : ∀ ⦃u v⦄, (domain T hn he).H.Adj u v → v ∈ K → u ∈ K) :
    P.Represents (Envelope.Belt.drawing (Profiles.Picture.system h).banks
      (Profiles.Picture.system h).cuts closed) := by
  let B := Profiles.Picture.system h
  let G := Envelope.Subdivision.family B.banks B.cuts
  intro i
  let j : Candidate D := ⟨expand (G.path i), Envelope.Subdivision.proper_expand.mpr
    (Envelope.Subdivision.proper_path B.banks B.cuts i)⟩
  have bridge {w : Site K} {z : ℂ} (hz : z ∈ P.piece w) :
      B.banks.OpenSide true {x | x ∈ expand (G.path i)} w ↔ z ∈ V j true := by
    have hm : (P.picture g).mark w ∈ (P.picture g).piece w :=
      (P.picture g).mem ⟨z,hz⟩
    refine (B.side_iff j).trans ?_
    exact ⟨Profiles.Picture.same h hm hz j true,Profiles.Picture.same h hz hm j true⟩
  refine ⟨G.path i,V j,rfl,h j,?_,?_⟩
  · intro v
    exact (Envelope.Belt.right_iff B.banks B.cuts).trans (bridge (seg_left _ _))
  · intro x y e z hz
    exact (Envelope.Belt.chord_iff B.banks B.cuts).trans
      (bridge (show z ∈ P.piece (.inr s(x,y)) by rwa [P.edge_eq e]))

theorem shield_catalogue (g : Generic T N ε) (cut : P.PolygonCuts) :
    ∃ K' : Catalogue T hn he, P.Represents K'.drawing ∧ K'.family.Shield := by
  have hf : (domain T hn he).belt.Finite := Finset.finite_toSet _
  let _ := hf.fintype
  have closed : ∀ ⦃u v⦄, (domain T hn he).H.Adj u v → v ∈ K → u ∈ K :=
    fun {_ _} h _ => mem_sites he.1 h.2.1 h.1
  obtain ⟨V,h⟩ := P.divides g cut
  let B := Profiles.Picture.system h
  let A := Envelope.Belt.drawing B.banks B.cuts closed
  let F := Envelope.Belt.family B.banks B.cuts
  have hrep : P.Represents A := P.interpretation h closed
  have hs : ∀ i v, v ∈ F.seen i ↔ v ∈ F.path i ∨ v ∈ A.right i :=
    fun _ _ => Envelope.Belt.seen_iff B.banks B.cuts
  have hnested : ∀ i j, i < j → (F.path i).Disjoint (F.path j) → F.seen i ⊆ F.seen j :=
    fun _ _ hij hd => (Envelope.Belt.seen_ssubset B.banks B.cuts hij hd).1
  exact ⟨⟨_,F,A,fits_of_drawing A (fun i v => (hs i v).mp),
    Envelope.Belt.path_injective B.banks B.cuts,geometry_of_order g (P.order hrep) hs hnested,
    fun hrun => Envelope.Belt.run_sites B.banks B.cuts hrun⟩,hrep,
    Envelope.Belt.shield B.banks B.cuts⟩

theorem catalogue (g : Generic T N ε) (cut : P.PolygonCuts) :
    ∃ K' : Catalogue T hn he, P.Represents K'.drawing := by
  obtain ⟨K',h,_⟩ := P.shield_catalogue g cut
  exact ⟨K',h⟩

end Attachments

/-- All choices through the boundary stubs are unconditional. For this
particular choice, separation of each individual crosscut suffices to
obtain a fixed uncolored sweep and its actual gate geometry. -/
theorem square_sweep (hn : 20*T.dMax ≤ N) :
    ∃ ε : ℝ, ∃ g : Generic T N ε, ∃ P : Attachments T hn g.range,
      P.PolygonCuts → ∃ K : Catalogue T hn g.range, P.Represents K.drawing := by
  obtain ⟨ε,g⟩ := exists_generic hn
  obtain ⟨P⟩ := g.attachments (he := g.range) hn
  exact ⟨ε,g,P,P.catalogue g⟩

end PercolationRSW.ArmSweep.Square
