-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SwitchArrival

@[expose] public section

/-!
# Translated Hex for an arbitrary site predicate

Label a site of each color according to whether it is reachable in that
color from its starting strip. A triangle cannot carry both labels of
one color. The open triangle patches give the two coordinates for
Poincaré–Miranda on the translated testing square. Only vertices within
one edge length of that square need to be colored.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.FiveQuad.FloodHex

open SimpleGraph PeriodicTriangulation Garban.Grid.QuadDisk
open scoped Classical

variable {T : PeriodicTriangulation} {o z : ℂ} {a A r : ℝ} {v : T.V}

private def reach (T : PeriodicTriangulation) (P : T.V → Prop)
    (f : T.V → ℝ) (a : ℝ) (y : T.V) : Prop :=
  ∃ x, ∃ w : T.G.Walk x y, f x ≤ -a ∧ ∀ u ∈ w.support, P u

private def rest (T : PeriodicTriangulation) (P : T.V → Prop)
    (f : T.V → ℝ) (a : ℝ) (y : T.V) := P y ∧ ¬ reach T P f a y

private def span (T : PeriodicTriangulation) (P : T.V → Prop)
    (f : T.V → ℝ) (a : ℝ) : Prop :=
  ∃ x y, ∃ w : T.G.Walk x y, f x ≤ -a ∧ a ≤ f y ∧ ∀ u ∈ w.support, P u

private lemma apart (T : PeriodicTriangulation) (P : T.V → Prop)
    (f : T.V → ℝ) (a : ℝ) : Apart T (reach T P f a) (rest T P f a) := by
  intro u v hu hv h
  apply hv.2
  rcases h with rfl|h
  · exact hu
  obtain ⟨x,w,hx,hw⟩ := hu
  refine ⟨x,w.append (.cons h .nil),hx,?_⟩
  intro z hz
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with hz|hz
  · exact hw z hz
  simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact hw _ w.end_mem_support
  · exact hv.1

private lemma not_rest {P : T.V → Prop} {f : T.V → ℝ} (hv : f v ≤ -a) :
    ¬ rest T P f a v := by
  intro h
  exact h.2 ⟨v,.nil,hv,by simpa using h.1⟩

private lemma not_reach {P : T.V → Prop} {f : T.V → ℝ} (h : ¬ span T P f a)
    (hv : a ≤ f v) : ¬ reach T P f a v := by
  rintro ⟨x,w,hx,hw⟩
  exact h ⟨x,v,w,hx,hv,hw⟩

private lemma near (h : ‖T.pos v-z‖ ≤ T.dMax) (o : ℂ) :
    |(T.pos v-o).re - (z-o).re| ≤ T.dMax ∧ |(T.pos v-o).im - (z-o).im| ≤ T.dMax := by
  rw [← Complex.sub_re,← Complex.sub_im,sub_sub_sub_cancel_right]
  exact ⟨(Complex.abs_re_le_norm _).trans h,(Complex.abs_im_le_norm _).trans h⟩

private lemma patch_near {P : T.V → Prop} (h : z ∈ patch T P) :
    ∃ v, P v ∧ ‖T.pos v-z‖ ≤ T.dMax := by
  obtain ⟨t,ht⟩ := T.closedTri_cover z
  obtain ⟨i,hi⟩ := h t ht
  exact ⟨_,hi,T.dist_vert_le_dMax_of_mem_closedTriangle t ht i⟩

private lemma detector (T : PeriodicTriangulation) (P : T.V → Prop) :
    ∃ f : ℂ → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, z ∈ patch T P ↔ 0 < f z) := by
  rcases (patch T P)ᶜ.eq_empty_or_nonempty with h|h
  · have hu : patch T P = Set.univ := by simpa using h
    exact ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,by simp [hu]⟩
  refine ⟨fun z => Metric.infDist z (patch T P)ᶜ,Metric.continuous_infDist_pt _,
    fun _ => Metric.infDist_nonneg,fun z => ?_⟩
  rw [← (patch_open T P).isClosed_compl.notMem_iff_infDist_pos h]
  simp

/-- A single continuous coordinate distinguishes reachable and
unreachable sites in the two open patches. -/
private lemma coordinate (T : PeriodicTriangulation) (P : T.V → Prop)
    (f : T.V → ℝ) {g : ℂ → ℝ} (h : ¬ span T P f a)
    (hlip : ∀ v z, ‖T.pos v-z‖ ≤ T.dMax → |f v - g z| ≤ T.dMax)
    (hgap : a + T.dMax ≤ A) :
    ∃ d : ℂ → ℝ, Continuous d ∧
      (∀ z, g z = -A → d z ≤ 0) ∧ (∀ z, g z = A → 0 ≤ d z) ∧
      ∀ z, d z = 0 → ∀ v, Common T z v → ¬ P v := by
  obtain ⟨l,hl,hln,hlp⟩ := detector T (reach T P f a)
  obtain ⟨r,hr,hrn,hrp⟩ := detector T (rest T P f a)
  refine ⟨fun z => r z - l z,hr.sub hl,?_,?_,?_⟩
  · intro z he
    refine sub_nonpos.mpr ((not_lt.mp ?_).trans (hln z))
    intro hp
    obtain ⟨v,hv,hd⟩ := patch_near ((hrp z).mpr hp)
    exact not_rest (by linarith [(abs_le.mp (hlip v z hd)).2]) hv
  · intro z he
    refine sub_nonneg.mpr ((not_lt.mp ?_).trans (hrn z))
    intro hp
    obtain ⟨v,hv,hd⟩ := patch_near ((hlp z).mpr hp)
    exact not_reach h (by linarith [(abs_le.mp (hlip v z hd)).1]) hv
  · intro z hd v hv hP
    have he : z ∈ patch T (rest T P f a) ↔ z ∈ patch T (reach T P f a) := by
      rw [hrp,hlp,sub_eq_zero.mp hd]
    have han := Set.disjoint_left.mp (apart T P f a).disjoint
    by_cases hm : reach T P f a v
    · exact han (hv.mem hm) (he.mpr (hv.mem hm))
    have hn : z ∈ patch T (rest T P f a) := hv.mem ⟨hP,hm⟩
    exact han (he.mp hn) hn

/-- A test square of half-width A only needs labels in the square
padded by one mesh. Use the same argument for both coordinates. -/
private theorem force (T : PeriodicTriangulation) (o : ℂ) (P Q : T.V → Prop)
    (hA : 0 < A) (hd : a + T.dMax ≤ A)
    (cover : ∀ v, |(T.pos v-o).re| ≤ A + T.dMax → |(T.pos v-o).im| ≤ A + T.dMax →
      P v ∨ Q v) :
    span T P (fun v => (T.pos v-o).re) a ∨ span T Q (fun v => (T.pos v-o).im) a := by
  by_contra! hn
  obtain ⟨f,hf,hL,hR,hF⟩ := coordinate T P _ (g := fun z => (z-o).re) hn.1
    (fun _ _ h => (near h o).1) hd
  obtain ⟨g,hg,hB,hU,hG⟩ := coordinate T Q _ (g := fun z => (z-o).im) hn.2
    (fun _ _ h => (near h o).2) hd
  let p (t : ℝ × ℝ) : ℂ := o + (((2*t.1-1)*A : ℝ) : ℂ) +
    (((2*t.2-1)*A : ℝ) : ℂ) * Complex.I
  have hp : Continuous p := by unfold p; fun_prop
  have px (t : ℝ × ℝ) : (p t-o).re = (2*t.1-1)*A := by simp [p]
  have py (t : ℝ × ℝ) : (p t-o).im = (2*t.2-1)*A := by simp [p]
  obtain ⟨t,ht,h₁,h₂⟩ := poincare_miranda_2d (f ∘ p) (g ∘ p)
    (hf.comp hp).continuousOn (hg.comp hp).continuousOn
    (fun y _ => hL _ (by rw [px]; simp))
    (fun y _ => hR _ (by rw [px]; norm_num))
    (fun x _ => hB _ (by rw [py]; simp))
    (fun x _ => hU _ (by rw [py]; norm_num))
  obtain ⟨v,hv,_⟩ := common_extreme T (p t) 1
  obtain ⟨hx,hy⟩ := near hv.near o
  rw [px] at hx
  rw [py] at hy
  have bound {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (hx : |x - (2*s-1)*A| ≤ T.dMax) : |x| ≤ A + T.dMax := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [mul_nonneg hs.1 hA.le,mul_le_mul_of_nonneg_right hs.2 hA.le]
  exact (cover v (bound ht.1 hx) (bound ht.2 hy)).elim (hF _ h₁ v hv) (hG _ h₂ v hv)

/-- Weak Hex with arbitrary center and arbitrary predicate. All sites,
including both endpoints of the winning walk, stay in the given box. -/
theorem cross (T : PeriodicTriangulation) (o : ℂ) {r : ℝ} (hr : 100*T.dMax ≤ r)
    (W : T.V → Prop) :
    (∃ x y, ∃ w : T.G.Walk x y, (T.pos x-o).re ≤ -(115*r/100) ∧
      115*r/100 ≤ (T.pos y-o).re ∧ ∀ z ∈ w.support,
        |(T.pos z-o).re| ≤ 12*r/10 ∧ |(T.pos z-o).im| ≤ 12*r/10 ∧ W z) ∨
    (∃ x y, ∃ w : T.G.Walk x y, (T.pos x-o).im ≤ -(115*r/100) ∧
      115*r/100 ≤ (T.pos y-o).im ∧ ∀ z ∈ w.support,
        |(T.pos z-o).re| ≤ 12*r/10 ∧ |(T.pos z-o).im| ≤ 12*r/10 ∧ ¬ W z) := by
  have hp : 0 < r := by linarith [T.dMax_pos]
  refine force T o
    (fun z => |(T.pos z-o).re| ≤ 12*r/10 ∧ |(T.pos z-o).im| ≤ 12*r/10 ∧ W z)
    (fun z => |(T.pos z-o).re| ≤ 12*r/10 ∧ |(T.pos z-o).im| ≤ 12*r/10 ∧ ¬ W z)
    (a := 115*r/100) (A := 117*r/100) (by positivity) (by linarith) ?_
  intro v hx hy
  exact (Classical.em (W v)).imp (fun h => ⟨by linarith,by linarith,h⟩)
    (fun h => ⟨by linarith,by linarith,h⟩)

end PercolationRSW.FiveQuad.FloodHex
