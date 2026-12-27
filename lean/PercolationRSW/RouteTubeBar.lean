-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridBars
public import PercolationRSW.TubeCrossings

@[expose] public section

/-!
# A local event for a route beginning across a grid bar

The paid event uses only the colors on a bounded part of the tube. Its
initial linked subset straddles the tile in the moved coordinates. Trimming
a walk there gives a crossing meeting every bar, even in another coloring.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.RouteTube

open GuardAnnuli
open scoped Classical

variable {T : PeriodicTriangulation} {out c : Bool} {R B η s L : ℝ} {m l : ℕ}
  {u : Index m η} {i : Fin m} {U V : Set ℂ} {ω : T.V → Bool} {S : Set T.V}

/-- Both curves are in the original plane at scale one. Take V = univ
when the terminal point has no extra constraint. -/
structure Data (out : Bool) (u : Index m η) (i : Fin m) (U V : Set ℂ) where
  p : unitInterval → ℂ
  q : unitInterval → ℂ
  continuous_p : Continuous p
  continuous_q : Continuous q
  join : p 1 = q 0
  openU : IsOpen U
  inside_p : ∀ t, p t ∈ U
  inside_q : ∀ t, q t ∈ U
  left : ((faces u i).view out 1 (p 0)).re < 8 + η*8/4
  right : 8 + 3*(η*8)/4 < ((faces u i).view out 1 (p 1)).re
  strip : ∀ t, |((faces u i).view out 1 (p t)).im - (rounded 1 u i).im| < rad η 8 (3/4)
  openV : IsOpen V
  finish : q 1 ∈ V

def scaled (R : ℝ) (U : Set ℂ) : Set ℂ := (fun z : ℂ => (R : ℂ)*z) '' U

def sites (T : PeriodicTriangulation) (R B : ℝ) (U : Set ℂ) : Finset T.V :=
  (T.ballVertsFinset 0 (R*B)).filter fun v => T.pos v ∈ scaled R U

theorem sites_spec {v : T.V} (h : v ∈ sites T R B U) : T.pos v ∈ scaled R U :=
  (Finset.mem_filter.mp h).2

structure Start (T : PeriodicTriangulation) (out : Bool) (R : ℝ) (u : Index m η)
    (i : Fin m) (P : Set T.V) : Prop where
  linked : Annular.Linked T P
  left : ∃ v ∈ P, ((faces u i).view out R (T.pos v)).re < 8*R + η*(8*R)/4
  right : ∃ v ∈ P, 8*R + 3*(η*(8*R))/4 < ((faces u i).view out R (T.pos v)).re
  strip : ∀ v ∈ P, |((faces u i).view out R (T.pos v)).im - (rounded R u i).im| ≤
    rad η (8*R) (3/4)

/-- A single geometric witness works irrespective of the eventual choice of bars. -/
def event (T : PeriodicTriangulation) (out : Bool) (R B : ℝ) (u : Index m η)
    (i : Fin m) (U V : Set ℂ) (c : Bool) : ArmSeparation.Event T :=
  {ω | ∃ S : Set T.V, Annular.Linked T S ∧ (∀ v ∈ S, v ∈ sites T R B U ∧ ω v = c) ∧
    (∃ v ∈ S, T.pos v ∈ scaled R V) ∧ ∃ P ⊆ S, Start T out R u i P}

theorem preserves : Annular.Preserves c (event T out R B u i U V c) := by
  rintro ω σ he ⟨S,hS,hc,ht,hp⟩
  exact ⟨S,hS,fun v hv => ⟨(hc v hv).1,he v (hc v hv).2⟩,ht,hp⟩

theorem depends : DependsOnFinset (event T out R B u i U V c) (sites T R B U) := by
  suffices h : ∀ ω σ, (∀ v ∈ sites T R B U, ω v = σ v) →
      ω ∈ event T out R B u i U V c → σ ∈ event T out R B u i U V c from
    fun ω σ he => ⟨h ω σ he,h σ ω fun v hv => (he v hv).symm⟩
  rintro ω σ he ⟨S,hS,hc,ht,hp⟩
  exact ⟨S,hS,fun v hv => ⟨(hc v hv).1,(he v (hc v hv).1).symm.trans (hc v hv).2⟩,ht,hp⟩

private theorem hit {z w : ℂ} {a y d : ℝ} (hz : z.re ≤ a) (hw : a ≤ w.re)
    (hy : |z.im-y| ≤ d) (hy' : |w.im-y| ≤ d) :
    ∃ x ∈ closedSeg z w, x.re = a ∧ |x.im-y| ≤ d := by
  let g := fun t : ℝ => ((1-t : ℝ) : ℂ)*z + (t : ℂ)*w
  have hc : ContinuousOn (fun t => (g t).re) (Set.Icc 0 1) := by unfold g; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc
    (show a ∈ Set.Icc (g 0).re (g 1).re by simpa [g] using And.intro hz hw)
  refine ⟨g t,⟨t,ht.1,ht.2,rfl⟩,he,?_⟩
  simp only [g,Complex.add_im,Complex.im_ofReal_mul]
  rw [abs_le] at hy hy' ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy'.1 ht.1]
  · linarith [mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy'.2 ht.1]

/-- Between the last visit to the left of the rectangle and the first
visit to its right, every internal vertex is in the rectangle. The end
edges may be the same edge. -/
theorem strip_crossing {a d : ℝ} {x : ℂ} {v w : T.V} (ha : 0 ≤ a)
    (p : T.G.Walk v w) (hs : ∀ z ∈ p.support, z ∈ S)
    (hl : (T.pos v).re < x.re - a/2) (hr : x.re + a/2 < (T.pos w).re)
    (hy : ∀ z ∈ p.support, |(T.pos z).im - x.im| ≤ d/2) :
    HasColorCrossing T true (rotatedRect 0 x a d) (rectLeftSide 0 x a d)
      (rectRightSide 0 x a d) (fun z => decide (z ∈ S)) := by
  let l := p.support
  have hn : 0 < l.length := List.length_pos_of_ne_nil p.support_ne_nil
  have hf : l[0] = v := by simp [l]
  have ht : l[l.length-1] = w := by
    have h := p.getLast_support
    rw [List.getLast_eq_getElem] at h
    exact h
  let X := fun j : Fin l.length => (T.pos l[j.val]).re
  let D := Finset.univ.filter fun j => x.re + a/2 < X j
  have hd : D.Nonempty := by
    refine ⟨⟨l.length-1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact show x.re + a/2 < (T.pos l[l.length-1]).re from ht.symm ▸ hr
  let b := D.min' hd
  have hb : x.re + a/2 < (T.pos l[b.val]).re := (Finset.mem_filter.mp (D.min'_mem hd)).2
  have hbp : 0 < b.val := by
    by_contra! h
    have e : l[b.val] = v := (show l[b.val] = l[0] by congr 1; omega).trans hf
    rw [e] at hb
    linarith
  let A := Finset.univ.filter fun j => j < b ∧ X j < x.re - a/2
  have hA : A.Nonempty := by
    refine ⟨⟨0,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbp,?_⟩⟩
    exact show (T.pos l[0]).re < x.re - a/2 from hf.symm ▸ hl
  let k := A.max' hA
  have hkb : k.val < b.val := (Finset.mem_filter.mp (A.max'_mem hA)).2.1
  have hk : (T.pos l[k.val]).re < x.re - a/2 := (Finset.mem_filter.mp (A.max'_mem hA)).2.2
  let q := (l.drop k.val).take (b.val-k.val+1)
  have hlen : q.length = b.val-k.val+1 := by simp [q]; omega
  have hq : 2 ≤ q.length := by omega
  have get (j : ℕ) (hj : j < q.length) : q[j] = l[k.val+j]'(by omega) := by simp [q]
  have sub : ∀ z ∈ q, z ∈ p.support :=
    fun _ hz => List.mem_of_mem_drop (List.mem_of_mem_take hz)
  have y (j : ℕ) (hj : j < q.length) := hy _ (sub _ (List.getElem_mem hj))
  have lo (j : ℕ) (hj : 0 < j) (hj' : j < q.length) :
      x.re - a/2 ≤ (T.pos q[j]).re := by
    rw [get]
    rcases eq_or_lt_of_le (show k.val+j ≤ b.val by omega) with e|e
    · simp only [e]
      linarith
    by_contra! h
    let r : Fin l.length := ⟨k.val+j,by omega⟩
    have he : r ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h⟩
    have : k.val+j ≤ k.val := Finset.le_max' A r he
    omega
  have hi (j : ℕ) (hj : j+1 < q.length) : (T.pos q[j]).re ≤ x.re + a/2 := by
    rw [get]
    by_contra! h
    let r : Fin l.length := ⟨k.val+j,by omega⟩
    have he : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have : b.val ≤ k.val+j := Finset.min'_le D r he
    omega
  refine ⟨q,hq,?_,fun _ hz => decide_eq_true (hs _ (sub _ hz)),?_,?_,?_⟩
  · exact List.isChain_iff_getElem.mp ((p.isChain_adj_support.drop _).take _)
  · intro j hj hj'
    simp only [rotatedRect,Set.mem_ofPred_eq,Complex.ofReal_zero,zero_mul,neg_zero,
      Complex.exp_zero,one_mul,Complex.sub_re,Complex.sub_im]
    refine ⟨abs_le.mpr ?_,y j (by omega)⟩
    constructor <;> linarith [lo j hj (by omega),hi j hj']
  · have he : (T.pos q[0]).re ≤ x.re - a/2 := by rw [get]; exact hk.le
    obtain ⟨z,hz,hx,hy⟩ := hit he (lo 1 (by omega) (by omega)) (y _ _) (y _ _)
    refine ⟨z,hz,?_⟩
    simp [rectLeftSide,hx,hy]
  · have he : x.re + a/2 ≤ (T.pos q[q.length-1]).re := by
      simp only [get,show k.val+(q.length-1) = b.val by omega]
      exact hb.le
    obtain ⟨z,hz,hx,hy⟩ := hit (hi (q.length-2) (by omega)) he (y _ _) (y _ _)
    refine ⟨z,hz,?_⟩
    simp [rectRightSide,hx,hy]

private theorem coordinates (R : ℝ) (u : Index m η) (i : Fin m) :
    (tile R u i).center.re - η*(8*R)/2/2 = 8*R + η*(8*R)/4 ∧
    (tile R u i).center.re + η*(8*R)/2/2 = 8*R + 3*(η*(8*R))/4 ∧
    (tile R u i).center.im = (rounded R u i).im := by
  have h := ScreenGates.center_coord 0 η (8*R) (rounded R u i)
  simp [ScreenGates.normal,ScreenGates.tangent] at h
  simp only [tile,h.1,h.2,and_true]
  constructor <;> ring

theorem Start.crossing (h : Start T out R u i S) (ha : 0 ≤ η*(8*R)/2) :
    let x := (tile R u i).center
    let a := η*(8*R)/2
    let d := 3*rad η (8*R) (3/4)
    HasColorCrossing ((faces u i).moved out R T) true
      (rotatedRect 0 x a d) (rectLeftSide 0 x a d) (rectRightSide 0 x a d)
      (fun z => decide (z ∈ S)) := by
  obtain ⟨v,hv,hl⟩ := h.left
  obtain ⟨w,hw,hr⟩ := h.right
  obtain ⟨p,hp⟩ := h.linked v hv w hw
  obtain ⟨hL,hR,hy⟩ := coordinates R u i
  refine strip_crossing (T := (faces u i).moved out R T) ha p hp
    (by rw [Face.position,hL]; exact hl) (by rw [Face.position,hR]; exact hr) ?_
  intro z hz
  rw [(faces u i).position out R T z,hy]
  have h' := h.strip z (hp z hz)
  linarith [(abs_nonneg _).trans h']

theorem Start.meet (h : Start T out R u i S) (sc : Scales s L η (8*R) l)
    {paths : Fin m → List T.V} (b : Bar T out R u paths i c ω) :
    ∃ v ∈ S, v ∈ b.path := by
  have ha := (half_pos (mul_pos sc.pos sc.M_pos)).le
  obtain ⟨q,hq,hqw,hqc,hi,h₀,h₁⟩ := h.crossing ha
  obtain ⟨hL,hR,hy⟩ := coordinates R u i
  obtain ⟨z,hz,hz'⟩ := b.meet sc (x := (tile R u i).center) (d := 3*rad η (8*R) (3/4))
    ha (by linarith [sc.rad_pos (3/4)]) hL.le hR.ge (by rw [hy,sub_self,abs_zero,zero_add])
    hq hqw hi h₀ h₁
  exact ⟨z,of_decide_eq_true (hqc z hz),hz'⟩

/-- Even without scale hypotheses the two required signs follow from
the existence of the bottom contact and the initial strip witness. -/
theorem Start.meet_any (h : Start T out R u i S)
    {paths : Fin m → List T.V} (b : Bar T out R u paths i c ω) :
    ∃ v ∈ S, v ∈ b.path := by
  obtain ⟨_,_,hy⟩ := b.bottom
  have ha : 0 ≤ η*(8*R)/2 := by linarith [(abs_nonneg _).trans hy.1]
  obtain ⟨w,hw,_⟩ := h.left
  have hd : 0 ≤ 3*rad η (8*R) (3/4) := by linarith [(abs_nonneg _).trans (h.strip w hw)]
  obtain ⟨q,hq,hqw,hqc,hi,h₀,h₁⟩ := h.crossing ha
  obtain ⟨z,hz,hz'⟩ := overlapping_rect_crossings_share_vertex ((faces u i).moved out R T) 0
    (x₁ := (tile R u i).center) (x₂ := (tile R u i).center)
    (c₁ := c) (c₂ := c) (ω₁ := ω) (ω₂ := ω)
    ha hd ha hd le_rfl le_rfl le_rfl le_rfl hq hqw hi h₀ h₁
    b.len b.walk b.interior b.bottom b.top
  exact ⟨z,of_decide_eq_true (hqc z hz),hz'⟩

/-- Retain the finite support of the witness, with no scale hypotheses. -/
theorem realize_any (h : ω ∈ event T out R B u i U V c) :
    ∃ S : Set T.V, Annular.Linked T S ∧ (∀ v ∈ S, v ∈ sites T R B U ∧ ω v = c) ∧
      (∃ v ∈ S, T.pos v ∈ scaled R V) ∧
      ∀ {paths : Fin m → List T.V} {c' : Bool} {σ : T.V → Bool}
        (b : Bar T out R u paths i c' σ), ∃ v ∈ S, v ∈ b.path := by
  obtain ⟨S,hS,hc,ht,P,hP,hp⟩ := h
  refine ⟨S,hS,hc,ht,?_⟩
  intro paths c' σ b
  obtain ⟨v,hv,hb⟩ := hp.meet_any b
  exact ⟨v,hP hv,hb⟩

/-- The contact conclusion is simultaneous in the paths, bar color,
configuration and choice of bar. -/
theorem realize (sc : Scales s L η (8*R) l) (h : ω ∈ event T out R B u i U V c) :
    ∃ S : Set T.V, Annular.Linked T S ∧ (∀ v ∈ S, ω v = c) ∧
      (∀ v ∈ S, T.pos v ∈ scaled R U) ∧ (∃ v ∈ S, T.pos v ∈ scaled R V) ∧
      ∀ {paths : Fin m → List T.V} {c' : Bool} {σ : T.V → Bool}
        (b : Bar T out R u paths i c' σ), ∃ v ∈ S, v ∈ b.path := by
  obtain ⟨S,hS,hc,ht,P,hP,hp⟩ := h
  refine ⟨S,hS,fun v hv => (hc v hv).2,fun v hv => sites_spec (hc v hv).1,ht,?_⟩
  intro paths c' σ b
  obtain ⟨v,hv,hb⟩ := hp.meet sc b
  exact ⟨v,hP hv,hb⟩

end PercolationRSW.ArmSweep.Flat.Grid.RouteTube
