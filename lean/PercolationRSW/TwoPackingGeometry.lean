-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.HalfPlanePacking
public import PercolationRSW.CircuitContact
public import PercolationRSW.CriticalArms
public import PercolationRSW.PortGrid
public import PercolationRSW.GuardedSeparation

@[expose] public section

/-!
# The two-arm packing cell

In the coordinates of the translated source, join a vertical crossing to
the inner endpoint of each arm and a horizontal crossing to its outer
endpoint. Small four-rectangle circuits make both joins. Cut the resulting
walk at its last edge leaving the lower half-plane. The two exits are in
one common window, independently of the packing center and lattice shift.

The two joining points lie on the same ray. This allows radial crossings
in the bounded-ratio case. For long annuli the signed horizontal coordinate
on the guarded collars rules out every visit to an opposite-color box.
Theorems `cells` and `upper` use only guarded separation and critical RSW.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.HalfPlanePacking.Two

open MeasureTheory PeriodicTriangulation SimpleGraph
open scoped Classical

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {c : Bool}
  {r R s x φ : ℝ} {z y : ℂ} {u v w : T.V} {l : List T.V} {D : Window T}

/-! ### Joining walks and cutting at the base -/

private lemma hit {a b : T.V} {cyc : List T.V} (p : T.G.Walk a b)
    (ha : ‖T.pos a - y‖ < s) (hb : 2*s ≤ ‖T.pos b - y‖)
    (h : ∀ (l : List T.V) (hl : 2 ≤ l.length), IsVertexWalk T.G l →
      ‖T.pos l[0] - y‖ < s → 2*s ≤ ‖T.pos l[l.length - 1] - y‖ →
      ∃ v ∈ l, v ∈ cyc) :
    ∃ v ∈ p.support, v ∈ cyc := by
  have hn : 2 ≤ p.support.length := by
    cases p with
    | nil => linarith [norm_nonneg (T.pos a - y)]
    | cons e q => simp [Walk.length_support]
  exact h _ hn (List.isChain_iff_getElem.mp p.isChain_adj_support)
    (by simpa using ha) (by simpa [Walk.length_support] using hb)

/-- Circuit contact while retaining a site restriction on the joined walk. -/
theorem join {a b d e : T.V} {P : T.V → Prop} (p : T.G.Walk a b) (q : T.G.Walk d e)
    (ha : 2*s ≤ ‖T.pos a - y‖) (hb : ‖T.pos b - y‖ < s)
    (hd : ‖T.pos d - y‖ < s) (he : 2*s ≤ ‖T.pos e - y‖)
    (hp : ∀ v ∈ p.support, P v) (hq : ∀ v ∈ q.support, P v)
    (hP : ∀ v, (∃ w, T.G.Adj v w) → ω v = c → ‖T.pos v - y‖ < 2*s → P v)
    (hc : ω ∈ AnnulusCircuitEvent T c y s (2*s)) :
    ∃ t : T.G.Walk a e, ∀ v ∈ t.support, P v := by
  obtain ⟨cyc, hn, hw, hcol, hmeet⟩ := Annular.circuit_contacts hc
  obtain ⟨i, hi, hi'⟩ := hit p.reverse hb ha hmeet
  obtain ⟨j, hj, hj'⟩ := hit q hd he hmeet
  have hip : i ∈ p.support := by simpa using hi
  obtain ⟨m, hm⟩ := walk_of_isVertexWalk cyc (List.ne_nil_of_mem hi') hw
  have him : i ∈ m.support := hm.symm ▸ hi'
  have hjm : j ∈ m.support := hm.symm ▸ hj'
  have hcyc (v : T.V) (h : v ∈ m.support) : P v := by
    rw [hm] at h
    refine hP v ?_ (hcol v h).1 (hcol v h).2.2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    by_cases hnext : k + 1 < cyc.length
    · exact ⟨_, hw k hnext⟩
    · refine ⟨cyc[k-1]'(by omega), ?_⟩
      simpa only [show k - 1 + 1 = k by omega] using (hw (k-1) (by omega)).symm
  refine ⟨(p.takeUntil i hip).append (((m.takeUntil i him).reverse.append
      (m.takeUntil j hjm)).append (q.dropUntil j hj)), fun v hv => ?_⟩
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
  rcases hv with h | ((h | h) | h)
  · exact hp _ (p.support_takeUntil_subset_support hip h)
  · exact hcyc _ (m.support_takeUntil_subset_support him h)
  · exact hcyc _ (m.support_takeUntil_subset_support hjm h)
  · exact hq _ (q.support_dropUntil_subset_support hj h)

/-- The first vertex in reverse order on or below the line determines
an oriented edge and a strictly positive suffix. -/
private lemma last_edge (p : T.G.Walk u w)
    (hu : ∃ a ∈ p.support, (D.atSite a).im ≤ 0) (hw : 0 < (D.atSite w).im) :
    ∃ a ∈ p.support, ∃ b, T.G.Adj a b ∧ (D.atSite a).im ≤ 0 ∧
      ∃ q : T.G.Walk b w, ∀ v ∈ q.support, v ∈ p.support ∧ 0 < (D.atSite v).im := by
  induction p with
  | nil =>
    obtain ⟨a, ha, he⟩ := hu
    simp only [Walk.support_nil, List.mem_singleton] at ha
    exact (he.not_gt (ha.symm ▸ hw)).elim
  | @cons u v w e p ih =>
    by_cases h : ∀ a ∈ p.support, 0 < (D.atSite a).im
    · obtain ⟨a, ha, ha'⟩ := hu
      rcases List.mem_cons.mp ha with rfl | h'
      · exact ⟨a, (Walk.cons e p).start_mem_support, v, e, ha', p,
        fun a ha => ⟨List.mem_cons_of_mem _ ha, h _ ha⟩⟩
      · exact (ha'.not_gt (h _ h')).elim
    push Not at h
    obtain ⟨a, ha, b, e', h₀, q, hq⟩ := ih h hw
    exact ⟨a, List.mem_cons_of_mem _ ha, b, e', h₀, q,
      fun j hj => ⟨List.mem_cons_of_mem _ (hq j hj).1, (hq j hj).2⟩⟩

/-- The signed horizontal coordinate points toward the desired side. -/
def along (c : Bool) (q : ℂ) : ℝ := if c then q.re else -q.re

def Strip (c : Bool) (R : ℝ) (q : ℂ) : Prop :=
  -3*R/2 ≤ along c q ∧ along c q ≤ 7*R/2 ∧ q.im ≤ 2*R

private lemma combo {a b q : ℂ} {t : ℝ}
    (_ht : 0 ≤ t) (_ht' : t ≤ 1)
    (he : q = ((1-t : ℝ) : ℂ) * a + (t : ℂ) * b) :
    along c q = (1-t)*along c a + t*along c b ∧ q.im = (1-t)*a.im + t*b.im := by
  rw [he]
  cases c <;> simp [along]
  ring

private lemma Strip.seg {a b q : ℂ} (ha : Strip c R a) (hb : Strip c R b)
    (h : q ∈ closedSeg a b) : Strip c R q := by
  obtain ⟨t, ht, ht', he⟩ := h
  obtain ⟨h₁,h₂⟩ := combo (c := c) ht ht' he
  unfold Strip
  rw [h₁,h₂]
  have lo {a b m : ℝ} (ha : m ≤ a) (hb : m ≤ b) : m ≤ (1-t)*a + t*b := by
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hb ht]
  have hi {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) : (1-t)*a + t*b ≤ m := by
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hb ht]
  exact ⟨lo ha.1 hb.1, hi ha.2.1 hb.2.1, hi ha.2.2 hb.2.2⟩

private lemma initial {a b q : ℂ} (h : q ∈ closedSeg a b)
    {p : ℂ} (hp : p ∈ closedSeg q b) : p ∈ closedSeg a b := by
  obtain ⟨s, hs, hs', rfl⟩ := h
  obtain ⟨t, ht, ht', rfl⟩ := hp
  refine ⟨(1-t)*s + t, by nlinarith, by nlinarith, ?_⟩
  push_cast
  ring

private lemma curve_cases (a b : ℂ) (l : List ℂ) {t : ℝ} (ht : t ∈ J) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (0 < t → 0 < s) ∧
      plCurve (a :: b :: l) t = ((1-s : ℝ) : ℂ) * a + (s : ℂ) * b) ∨
    ∃ (i : ℕ) (hi : i+1 < (b :: l).length),
      plCurve (a :: b :: l) t ∈ closedSeg (b :: l)[i] (b :: l)[i+1] := by
  cases l with
  | nil => exact Or.inl ⟨t, ht.1, ht.2, id, rfl⟩
  | cons d l =>
    by_cases h : t ≤ 1/2
    · exact Or.inl ⟨2*t, by linarith [ht.1], by linarith, by intro; linarith,
        by simp only [plCurve, h, ↓reduceIte]⟩
    · right
      rw [plCurve, ite_eq_right h]
      exact plCurve_mem_seg _ (by simp) ⟨by linarith, by linarith [ht.2]⟩

/-- Clipping a walk at the last upward step works even if some edges
run along the base. Only the starting point has height zero. -/
theorem cut (p : T.G.Walk u w) {A : Set T.V}
    (hu : (D.atSite u).im ≤ 0) (hw : 0 < (D.atSite w).im)
    (hp : ∀ v ∈ p.support, v ∈ A ∧ Strip c R (D.atSite v)) :
    ∃ e, Bottom D A e ∧ e.1 ∈ p.support ∧ ∃ γ, Trace D A γ ∧
      γ 0 = footPoint D e ∧ γ 1 = D.atSite w ∧
      ∀ t ∈ J, Strip c R (γ t) ∧ (0 < t → 0 < (γ t).im) := by
  obtain ⟨a, ha, b, e, h₀, q, hq⟩ := last_edge p ⟨_, p.start_mem_support, hu⟩ hw
  have hb := hq b q.start_mem_support
  have hbot : Bottom D A (a,b) := ⟨(hp a ha).1, (hp b hb.1).1, e, h₀, hb.2⟩
  let f := footPoint D (a,b)
  have hseg : f ∈ closedSeg (D.atSite a) (D.atSite b) := by
    have hd : 0 < (D.atSite b).im - (D.atSite a).im := by linarith [hb.2]
    refine ⟨-(D.atSite a).im / _, div_nonneg (neg_nonneg.mpr h₀) hd.le, ?_, rfl⟩
    rw [div_le_iff₀ hd]
    linarith [hb.2]
  have hf : f.im = 0 := hbot.point.2
  let pts := f :: q.support.map D.atSite
  have hn : 2 ≤ pts.length := by simp [pts, Walk.length_support]
  refine ⟨(a,b), hbot, ha, plCurve pts, ?_⟩
  have step (t : ℝ) (ht : t ∈ J) :
      plCurve pts t ∈ track D A ∧ Strip c R (plCurve pts t) ∧
        (0 < t → 0 < (plCurve pts t).im) := by
    have cases' : (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (0 < t → 0 < s) ∧
        plCurve pts t = ((1-s : ℝ) : ℂ) * f + (s : ℂ) * D.atSite b) ∨
        ∃ (i : ℕ) (hi : i+1 < q.support.length),
          plCurve pts t ∈ closedSeg (D.atSite q.support[i]) (D.atSite q.support[i+1]) := by
      have h : (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (0 < t → 0 < s) ∧
          plCurve pts t = ((1-s : ℝ) : ℂ) * f + (s : ℂ) * D.atSite b) ∨
          ∃ (i : ℕ) (hi : i+1 < (q.support.map D.atSite).length),
            plCurve pts t ∈ closedSeg (q.support.map D.atSite)[i] (q.support.map D.atSite)[i+1] := by
        cases q with
        | nil => exact curve_cases f (D.atSite w) [] ht
        | cons e q => exact curve_cases f (D.atSite b) (q.support.map D.atSite) ht
      simpa only [List.length_map, List.getElem_map] using h
    rcases cases' with ⟨s, hs, hs', hs₀, he⟩ | ⟨i, hi, hs⟩
    · have h := initial hseg (show plCurve pts t ∈ closedSeg f (D.atSite b)
        from ⟨s, hs, hs', he⟩)
      refine ⟨⟨a, hbot.1, b, hbot.2.1, e, h⟩, (hp a ha).2.seg (hp b hb.1).2 h, ?_⟩
      intro ht'
      rw [(combo (c := c) hs hs' he).2, hf, mul_zero, zero_add]
      exact mul_pos (hs₀ ht') hb.2
    · have hi₀ := hq q.support[i] (List.getElem_mem _)
      have hi₁ := hq q.support[i+1] (List.getElem_mem hi)
      have h₁ := hp _ hi₀.1
      have h₂ := hp _ hi₁.1
      refine ⟨⟨_, h₁.1, _, h₂.1, List.isChain_iff_getElem.mp q.isChain_adj_support i hi, hs⟩,
        h₁.2.seg h₂.2 hs, fun _ => ?_⟩
      obtain ⟨s, hs, hs', he⟩ := hs
      rw [(combo (c := c) hs hs' he).2]
      rcases eq_or_lt_of_le hs with h | h
      · rw [← h]; simpa using hi₀.2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs') hi₀.2.le)
          (mul_pos h hi₁.2)
  refine ⟨⟨plCurve_continuousOn _ hn, fun t ht => (step t ht).1⟩,
    by rw [plCurve_zero _ hn]; rfl, ?_, fun t ht => (step t ht).2⟩
  rw [plCurve_one _ hn]
  simp [pts, Walk.length_support]

/-! ### Rotations, ports and disjoint supports -/

def localCoord (φ : ℝ) (z p : ℂ) : ℂ := Complex.exp (-(φ * Complex.I)) * (p - z)

def point (φ : ℝ) (z : ℂ) (c : Bool) (a b : ℝ) : ℂ :=
  z + Complex.exp (φ * Complex.I) * (⟨if c then a else -a, b⟩ : ℂ)

private lemma coord_point (φ : ℝ) (z : ℂ) (c : Bool) (a b : ℝ) :
    localCoord φ z (point φ z c a b) = ⟨if c then a else -a, b⟩ := by
  rw [localCoord, point, add_sub_cancel_left, undo_rotation]

private lemma coord_norm (φ : ℝ) (z p : ℂ) : ‖localCoord φ z p‖ = ‖p-z‖ := by
  rw [localCoord, norm_mul, show -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by simp,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma coord_sub (φ : ℝ) (z p q : ℂ) :
    localCoord φ z p - localCoord φ z q = localCoord φ q p := by
  unfold localCoord
  rw [← mul_sub, sub_sub_sub_cancel_right]

private lemma along_abs (c : Bool) (q : ℂ) : |along c q| = |q.re| := by
  cases c <;> simp [along]

private lemma coord_near {d : ℝ} {p q : ℂ} (φ : ℝ) (z : ℂ) (c : Bool) (h : ‖p-q‖ ≤ d) :
    |along c (localCoord φ z p) - along c (localCoord φ z q)| ≤ d ∧
    |(localCoord φ z p).im - (localCoord φ z q).im| ≤ d := by
  have h' : ‖localCoord φ z p - localCoord φ z q‖ ≤ d := by
    rwa [coord_sub, coord_norm]
  have hr := (Complex.abs_re_le_norm _).trans h'
  rw [Complex.sub_re] at hr
  refine ⟨?_, (Complex.abs_im_le_norm _).trans h'⟩
  cases c
  · change |-(localCoord φ z p).re - -(localCoord φ z q).re| ≤ d
    rw [neg_sub_neg, abs_sub_comm]; exact hr
  · exact hr

private lemma port_dist (φ : ℝ) (z : ℂ) (c : Bool) (a b : ℝ) (p : ℂ) :
    ‖p - point φ z c a b‖ ≤ |along c (localCoord φ z p) - a| + |(localCoord φ z p).im - b| := by
  rw [← coord_norm φ, ← coord_sub φ z, coord_point]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  cases c
  · change |(localCoord φ z p).re - -a| + _ ≤ |-(localCoord φ z p).re - a| + _
    rw [show -(localCoord φ z p).re - a = -((localCoord φ z p).re - -a) by ring, abs_neg]
  · exact le_rfl

private lemma quarter (φ : ℝ) (z p : ℂ) :
    (localCoord (φ + Real.pi/2) z p).re = (localCoord φ z p).im ∧
    (localCoord (φ + Real.pi/2) z p).im = -(localCoord φ z p).re := by
  have he : Complex.exp (-(((φ + Real.pi/2 : ℝ) : ℂ) * Complex.I)) =
      -Complex.I * Complex.exp (-(φ * Complex.I)) := by
    rw [show -(((φ + Real.pi/2 : ℝ) : ℂ) * Complex.I) =
      -((Real.pi/2 : ℂ) * Complex.I) + -(φ * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  unfold localCoord
  rw [he, mul_assoc, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg,
    Complex.neg_im, Complex.I_mul_im]
  exact ⟨rfl, rfl⟩

def outward (φ : ℝ) (c : Bool) := if c then φ else φ + Real.pi/2 + Real.pi/2

private lemma outward_coord (φ : ℝ) (z p : ℂ) (c : Bool) :
    (localCoord (outward φ c) z p).re = along c (localCoord φ z p) ∧
    |(localCoord (outward φ c) z p).im| = |(localCoord φ z p).im| := by
  cases c
  · simp only [outward, Bool.false_eq_true, ↓reduceIte, (quarter _ _ _).1, (quarter _ _ _).2,
      along, abs_neg]
    exact ⟨trivial, trivial⟩
  · exact ⟨rfl, rfl⟩

/-- The reference points have radii exactly 3r and R. -/
def inner (φ : ℝ) (z : ℂ) (c : Bool) (r : ℝ) := point φ z c (21*r/25) (72*r/25)
def outer (φ : ℝ) (z : ℂ) (c : Bool) (R : ℝ) := point φ z c (7*R/25) (24*R/25)

def Band (c : Bool) (r R : ℝ) (q : ℂ) : Prop :=
  (74*r/100 ≤ along c q ∧ along c q ≤ 94*r/100 ∧ -r/5 ≤ q.im ∧ q.im ≤ 298*r/100) ∨
  (18*R/100 ≤ along c q ∧ along c q ≤ 238*R/100 ∧ 86*R/100 ≤ q.im ∧ q.im ≤ 106*R/100)

private lemma band_pos {q : ℂ} (hr : 0 < r) (hR : 0 < R) (h : Band c r R q) :
    0 < along c q := by
  rcases h with h|h <;> linarith [h.1]

theorem bands_disjoint (hr : 0 < r) (hR : 0 < R) :
    Disjoint {q | Band true r R q} {q | Band false r R q} := by
  refine Set.disjoint_left.mpr fun q h k => ?_
  have h₁ : 0 < q.re := band_pos hr hR h
  have h₂ : 0 < -q.re := band_pos hr hR k
  linarith

private lemma inner_band {p : ℂ} (hr : 0 < r) (h : ‖p - inner φ z c r‖ ≤ r/10) :
    Band c r R (localCoord φ z p) := by
  obtain ⟨a,b⟩ := coord_near φ z c h
  rw [inner, coord_point, show along c ⟨if c then 21*r/25 else -(21*r/25), 72*r/25⟩ =
    21*r/25 by cases c <;> simp [along]] at a
  rw [inner, coord_point] at b
  left
  rcases abs_le.mp a with ⟨a₁,a₂⟩
  rcases abs_le.mp b with ⟨b₁,b₂⟩
  dsimp only at b₁ b₂
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma outer_band {p : ℂ} (hR : 0 < R) (h : ‖p - outer φ z c R‖ ≤ R/10) :
    Band c r R (localCoord φ z p) := by
  obtain ⟨a,b⟩ := coord_near φ z c h
  rw [outer, coord_point, show along c ⟨if c then 7*R/25 else -(7*R/25), 24*R/25⟩ =
    7*R/25 by cases c <;> simp [along]] at a
  rw [outer, coord_point] at b
  right
  rcases abs_le.mp a with ⟨a₁,a₂⟩
  rcases abs_le.mp b with ⟨b₁,b₂⟩
  dsimp only at b₁ b₂
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def window (T : PeriodicTriangulation) (φ R : ℝ) : Window T :=
  ⟨0, φ, T.ballVertsFinset 0 (10*R), 2*R⟩

structure Setup (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (r R x : ℝ) : Prop where
  mesh : 3200*T.dMax ≤ r
  period : 100*T.dLambda ≤ r
  scale : 40*r ≤ R
  cell : |x| + 2*r ≤ R/4
  near : Near (window T φ R) x 0 z

variable (H : Setup T φ z r R x)

namespace Setup
include H

lemma pos : 0 < r := by linarith [H.mesh, T.dMax_pos]
lemma large : 0 < R := by linarith [H.pos, H.scale]
lemma le : r ≤ R := by linarith [H.pos, H.scale]

lemma offset :
    |along c ((window T φ R).view z)| ≤ R/4 ∧
    0 ≤ ((window T φ R).view z).im ∧ ((window T φ R).view z).im ≤ 3*r/100 := by
  have h := H.near
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  rw [along_abs]
  have hx := abs_le.mp (show |x| ≤ R/4 - 2*r by linarith [H.cell])
  have hz := abs_le.mp h.1
  exact ⟨abs_le.mpr ⟨by linarith [H.period], by linarith [H.period]⟩,
    by linarith [h.2.1], by linarith [h.2.2, H.period]⟩

end Setup

private lemma global_coord (T : PeriodicTriangulation) (φ R : ℝ) (z : ℂ) (c : Bool) (v : T.V) :
    along c ((window T φ R).atSite v) =
      along c (localCoord φ z (T.pos v)) + along c ((window T φ R).view z) ∧
    ((window T φ R).atSite v).im = (localCoord φ z (T.pos v)).im + ((window T φ R).view z).im := by
  have e : (window T φ R).atSite v = localCoord φ z (T.pos v) + (window T φ R).view z := by
    simp only [Window.atSite, Window.view, window, localCoord]
    ring
  rw [e]
  cases c <;> simp [along, add_comm]

/-- Site information retained during gluing. -/
def Allowed (c : Bool) (r R : ℝ) (q : ℂ) : Prop :=
  Band c r R q ∨ (‖q‖ ≤ 101*R/100 ∧ 0 < q.im)

namespace Setup
include H

lemma bounds (h : Allowed c r R (localCoord φ z (T.pos v))) :
    Strip c R ((window T φ R).atSite v) ∧
    -R ≤ ((window T φ R).atSite v).im ∧
    (((window T φ R).atSite v).im ≤ 0 → |((window T φ R).atSite v).re - x| ≤ r) := by
  let q := localCoord φ z (T.pos v)
  let D := window T φ R
  obtain ⟨a,b⟩ := global_coord T φ R z c v
  obtain ⟨hs, hz, hz'⟩ := H.offset (c := c)
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hr := H.pos
  have hR := H.scale
  have hbase : (D.atSite v).im ≤ 0 → |(D.atSite v).re - x| ≤ r := by
    intro hv
    have hq : |along c q| ≤ 94*r/100 := by
      rcases h with (⟨i,j,-,-⟩ | ⟨-,-,i,-⟩) | ⟨-,i⟩
      · exact abs_le.mpr ⟨by dsimp [q]; linarith, j⟩
      · dsimp [D] at hv; linarith
      · dsimp [D] at hv; linarith
    rw [along_abs] at hq
    have h₁ := (global_coord T φ R z true v).1
    change (D.atSite v).re = q.re + (D.view z).re at h₁
    have h₂ : |(D.view z).re - x| ≤ T.dLambda := H.near.1
    rw [h₁, abs_le]
    constructor <;> linarith [abs_le.mp hq, abs_le.mp h₂, H.period]
  refine ⟨?_, ?_, hbase⟩
  · unfold Strip
    rw [a,b]
    rcases h with (⟨i,j,k,m⟩ | ⟨i,j,k,m⟩) | ⟨i,j⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · have hx : |along c q| ≤ 101*R/100 := by rw [along_abs]; exact (Complex.abs_re_le_norm _).trans i
      have hy := (Complex.abs_im_le_norm _).trans i
      dsimp [q] at hx
      exact ⟨by linarith [abs_le.mp hx], by linarith [abs_le.mp hx], by linarith [abs_le.mp hy]⟩
  · rw [b]
    rcases h with (⟨-,-,i,-⟩ | ⟨-,-,i,-⟩) | ⟨-,i⟩ <;> linarith

lemma site (hv : ∃ w, T.G.Adj v w) (h : Allowed c r R (localCoord φ z (T.pos v))) :
    v ∈ (window T φ R).sites := by
  obtain ⟨w,hw⟩ := hv
  refine T.mem_ballVertsFinset_of_adj _ _ hw ?_
  obtain ⟨⟨a,b,d⟩, e, _⟩ := H.bounds h
  rw [← coord_norm φ]
  change ‖(window T φ R).atSite v‖ ≤ 10*R
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [← along_abs c]
  have hx := abs_le.mpr (And.intro (show -(7*R/2) ≤ along c ((window T φ R).atSite v)
    by linarith [H.large]) b)
  have hy := abs_le.mpr (And.intro (show -(2*R) ≤ ((window T φ R).atSite v).im
    by linarith [H.large]) d)
  linarith [H.large]

end Setup

/-! ### Rectangle crossings, including the two end edges -/

private lemma inside {b : Box} {S : Finset T.V} (hw : 0 ≤ b.ratio * b.side)
    (h : ∀ v : T.V, (∃ w, T.G.Adj v w) → ∀ p ∈
      rotatedRect b.angle b.center (b.ratio*b.side) b.side, ‖T.pos v-p‖ ≤ T.dMax → v ∈ S) :
    b.Inside T S := by
  have hw' : 0 ≤ b.ratio*b.side / 2 := by linarith
  refine ⟨fun a d hadj hp => h a ⟨d, hadj⟩ _ hp (by simpa using T.dMax_nonneg), ?_, ?_⟩
  · intro a d hadj p hp hl
    exact h a ⟨d, hadj⟩ p ⟨by rw [hl.1, abs_neg, abs_of_nonneg hw'], hl.2⟩
      (Annular.edge_near hadj hp).1
  · intro a d hadj p hp hr
    exact h d ⟨a, hadj.symm⟩ p ⟨by rw [hr.1, abs_of_nonneg hw'], hr.2⟩
      (Annular.edge_near hadj hp).2

private lemma run {b : Box} {S : Finset T.V} (h : b.Inside T S) (hc : ω ∈ b.crossing T c) :
    ∃ a d, ∃ p : T.G.Walk a d, (∀ v ∈ p.support, v ∈ S ∧ ω v = c) ∧
      (∃ y ∈ rectLeftSide b.angle b.center (b.ratio*b.side) b.side, ‖T.pos a-y‖ ≤ T.dMax) ∧
      (∃ y ∈ rectRightSide b.angle b.center (b.ratio*b.side) b.side, ‖T.pos d-y‖ ≤ T.dMax) := by
  obtain ⟨l, hn, hw, hs, _, ⟨y,hy,hy'⟩, z,hz,hz'⟩ := b.supported h hc
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨p,hp⟩ := walk_of_isVertexWalk l hne hw
  refine ⟨_, _, p, by rwa [hp], ⟨y, hy', ?_⟩, z, hz', ?_⟩
  · rw [List.head_eq_getElem]
    exact (Annular.edge_near (hw 0 (by omega)) hy).1
  · rw [List.getLast_eq_getElem]
    have h' := hw (l.length-2) (by omega)
    simp only [show l.length-2+1 = l.length-1 by omega] at h'
    exact (Annular.edge_near h' hz).2

def frame (y : ℂ) (s : ℝ) : List Box :=
  let w := 27/100*s
  let a : ℂ := ((1215/1000*s : ℝ) : ℂ)
  [⟨y-a*Complex.I, 0, 10, w⟩, ⟨y+a, 0+Real.pi/2, 10, w⟩,
   ⟨y+a*Complex.I, 0, 10, w⟩, ⟨y-a, 0+Real.pi/2, 10, w⟩]

private lemma vertical {a b θ : ℝ} {p : ℂ}
    (h : HasColorCrossing T c (rotatedRect (θ+Real.pi/2) p b a)
      (rectLeftSide (θ+Real.pi/2) p b a) (rectRightSide (θ+Real.pi/2) p b a) ω) :
    HasColorCrossing T c (rotatedRect θ p a b) (rectBottomSide θ p a b)
      (rectTopSide θ p a b) ω := by
  have hq := quarter θ p
  unfold localCoord at hq
  have h₁ : rotatedRect (θ+Real.pi/2) p b a = rotatedRect θ p a b := by
    ext t
    simp only [rotatedRect, Set.mem_ofPred_eq, (hq t).1, (hq t).2, abs_neg]
    exact and_comm
  have h₂ : rectLeftSide (θ+Real.pi/2) p b a = rectBottomSide θ p a b := by
    ext t
    simp only [rectLeftSide, rectBottomSide, Set.mem_ofPred_eq, (hq t).1, (hq t).2, abs_neg]
    exact and_comm
  have h₃ : rectRightSide (θ+Real.pi/2) p b a = rectTopSide θ p a b := by
    ext t
    simp only [rectRightSide, rectTopSide, Set.mem_ofPred_eq, (hq t).1, (hq t).2, abs_neg]
    exact and_comm
  rwa [h₁,h₂,h₃] at h

theorem frame_circuit (hm : 100*T.dMax ≤ s) :
    corridor T c (frame y s) ⊆ AnnulusCircuitEvent T c y s (2*s) := by
  intro ω h
  exact four_rects_subset_annulusCircuit T c y hm
    ⟨⟨⟨h.1, vertical h.2.1⟩, h.2.2.1⟩, vertical h.2.2.2.1⟩

private lemma frame_boxes {a : ℝ} {S : Finset T.V}
    (hm : 100*T.dMax ≤ s) (ha : a ≤ 27/100*s) (hR : 3*s ≤ R)
    (hS : ∀ v : T.V, (∃ w, T.G.Adj v w) → ‖T.pos v-y‖ ≤ 3*s → v ∈ S) :
    ∀ b ∈ frame y s, b.Fits a R ∧ b.Inside T S := by
  have hs : 0 < s := by linarith [T.dMax_pos]
  have aux (z : ℂ) (θ : ℝ) (hz : ‖z-y‖ ≤ 1215/1000*s) :
      let b : Box := ⟨z, θ, 10, 27/100*s⟩
      b.Fits a R ∧ b.Inside T S := by
    dsimp only [Box.Fits]
    refine ⟨⟨by norm_num, ha, by linarith, by linarith, by linarith⟩,
      inside (by dsimp; positivity) ?_⟩
    intro v hv p hp hd
    refine hS v hv ?_
    have hu := rotatedRect_norm_le hp
    dsimp only at hu
    have h₁ := norm_add_le (T.pos v - p) (p - z)
    have h₂ := norm_add_le (T.pos v - z) (z - y)
    rw [sub_add_sub_cancel] at h₁ h₂
    linarith
  intro b hb
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> apply aux <;>
    simp [Complex.norm_real, abs_of_pos hs]

/-- The lower side starts below the translated base, allowing room
for both the lattice displacement and an entire contact edge. -/
def down (φ : ℝ) (z : ℂ) (c : Bool) (r : ℝ) : Box :=
  ⟨point φ z c (21*r/25) (69*r/50), φ+Real.pi/2, 96, r/32⟩

def exitBox (φ : ℝ) (z : ℂ) (c : Bool) (R : ℝ) : Box :=
  ⟨point φ z c (32*R/25) (24*R/25), outward φ c, 64, R/32⟩

def boxes (φ : ℝ) (z : ℂ) (r R : ℝ) (c : Bool) : List Box :=
  down φ z c r :: exitBox φ z c R ::
    (frame (inner φ z c r) (r/32) ++ frame (outer φ z c R) (R/32))

private lemma down_coord (φ : ℝ) (z : ℂ) (c : Bool) (r : ℝ) (p : ℂ) :
    let b := down φ z c r
    (localCoord b.angle b.center p).re = (localCoord φ z p).im - 69*r/50 ∧
    |(localCoord b.angle b.center p).im| = |along c (localCoord φ z p) - 21*r/25| := by
  dsimp only [down]
  rw [(quarter _ _ _).1, (quarter _ _ _).2, abs_neg, ← coord_sub φ z, coord_point,
    Complex.sub_im, Complex.sub_re]
  refine ⟨rfl, ?_⟩
  cases c
  · change |(localCoord φ z p).re - -(21*r/25)| = |-(localCoord φ z p).re - 21*r/25|
    rw [show -(localCoord φ z p).re - 21*r/25 = -((localCoord φ z p).re - -(21*r/25)) by ring,
      abs_neg]
  · rfl

private lemma exit_coord (φ : ℝ) (z : ℂ) (c : Bool) (R : ℝ) (p : ℂ) :
    let b := exitBox φ z c R
    (localCoord b.angle b.center p).re = along c (localCoord φ z p) - 32*R/25 ∧
    |(localCoord b.angle b.center p).im| = |(localCoord φ z p).im - 24*R/25| := by
  dsimp only [exitBox]
  rw [(outward_coord _ _ _ _).1, (outward_coord _ _ _ _).2, ← coord_sub φ z, coord_point]
  refine ⟨?_, rfl⟩
  cases c <;> simp [along]
  ring

/-- The support of the exterior arm may meet the RSW sites of its own
color. Only the other color must avoid those sites. -/
def Ready (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (r R : ℝ) (c : Bool)
    (ω : T.V → Bool) (l : List T.V) : Prop :=
  IsArmIn T {p | p-z ∈ rotHalfPlane φ} c z (3*r) R ω l ∧
  (∀ v ∈ l.head?, ‖T.pos v - inner φ z c r‖ < r/32) ∧
  (∀ v ∈ l.getLast?, ‖T.pos v - outer φ z c R‖ < R/32) ∧
  ∀ v ∈ l, ¬ Band (!c) r R (localCoord φ z (T.pos v))

def prepared (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∀ c : Bool, ∃ l, Ready T φ z r R c ω l}

def zone (φ : ℝ) (z : ℂ) (r R : ℝ) (p : ℂ) : Option Bool :=
  if Band true r R (localCoord φ z p) then some true
  else if Band false r R (localCoord φ z p) then some false else none

def layout (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (r R : ℝ) : Layout T where
  active := (window T φ R).sites
  zone v := zone φ z r R (T.pos v)
  witnesses c := {A | ∃ ω l, Ready T φ z r R c ω l ∧ A = l.toFinset}
  boxes := boxes φ z r R

private lemma band_of_site {v : T.V} (h : v ∈ (layout T φ z r R).sites (some c)) :
    Band c r R (localCoord φ z (T.pos v)) := by
  have he : zone φ z r R (T.pos v) = some c := (Finset.mem_filter.mp h).2
  unfold zone at he
  split at he
  · cases he; assumption
  split at he
  · cases he; assumption
  · contradiction

namespace Setup
include H

lemma band_site (hv : ∃ w, T.G.Adj v w) (h : Band c r R (localCoord φ z (T.pos v))) :
    v ∈ (layout T φ z r R).sites (some c) := by
  refine Finset.mem_filter.mpr ⟨H.site hv (Or.inl h), ?_⟩
  change zone φ z r R (T.pos v) = some c
  cases c
  · have hh : ¬ Band true r R (localCoord φ z (T.pos v)) :=
      fun h' => Set.disjoint_left.mp (bands_disjoint H.pos H.large) h' h
    simp [zone, hh, h]
  · simp [zone, h]

lemma down_inside : (down φ z c r).Inside T ((layout T φ z r R).sites (some c)) := by
  have hr := H.pos
  have hd := H.mesh
  refine inside (by dsimp [down]; positivity) ?_
  intro v hv p hp he
  change |(localCoord (down φ z c r).angle (down φ z c r).center p).re| ≤ 96*(r/32)/2 ∧
    |(localCoord (down φ z c r).angle (down φ z c r).center p).im| ≤ r/32/2 at hp
  rw [(down_coord φ z c r p).1, (down_coord φ z c r p).2] at hp
  obtain ⟨a,b⟩ := coord_near φ z c he
  have h₁ := abs_le.mp hp.1
  have h₂ := abs_le.mp hp.2
  have h₃ := abs_le.mp a
  have h₄ := abs_le.mp b
  exact H.band_site hv (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)

lemma exit_inside : (exitBox φ z c R).Inside T ((layout T φ z r R).sites (some c)) := by
  have hR := H.large
  have hd : 3200*T.dMax ≤ R := H.mesh.trans H.le
  refine inside (by dsimp [exitBox]; positivity) ?_
  intro v hv p hp he
  change |(localCoord (exitBox φ z c R).angle (exitBox φ z c R).center p).re| ≤ 64*(R/32)/2 ∧
    |(localCoord (exitBox φ z c R).angle (exitBox φ z c R).center p).im| ≤ R/32/2 at hp
  rw [(exit_coord φ z c R p).1, (exit_coord φ z c R p).2] at hp
  obtain ⟨a,b⟩ := coord_near φ z c he
  have h₁ := abs_le.mp hp.1
  have h₂ := abs_le.mp hp.2
  have h₃ := abs_le.mp a
  have h₄ := abs_le.mp b
  exact H.band_site hv (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)

lemma rectangles (hs : 128*s ≤ r) (c : Bool) :
    ∀ b ∈ boxes φ z r R c, b.Fits s (2*R) ∧ b.Inside T ((layout T φ z r R).sites (some c)) := by
  have hr := H.pos
  have hR := H.scale
  have hd := H.mesh
  intro b hb
  simp only [boxes, List.mem_cons, List.mem_append] at hb
  rcases hb with rfl | rfl | hi | ho
  · refine ⟨?_, H.down_inside⟩
    dsimp [down, Box.Fits]
    exact ⟨by norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨?_, H.exit_inside⟩
    dsimp [exitBox, Box.Fits]
    exact ⟨by norm_num, by linarith, by linarith, by linarith, by linarith⟩
  · exact frame_boxes (by linarith) (by linarith) (by linarith)
      (fun _ hv h => H.band_site hv (inner_band hr (by linarith))) b hi
  · exact frame_boxes (by linarith) (by linarith) (by linarith)
      (fun _ hv h => H.band_site hv (outer_band H.large (by linarith))) b ho

end Setup

/-! ### Locations of the four contacts -/

private lemma im_near (φ : ℝ) (z p : ℂ) (c : Bool) (a b : ℝ) :
    |(localCoord φ z p).im - b| ≤ ‖p - point φ z c a b‖ := by
  have h := (coord_near φ z c (show ‖p - point φ z c a b‖ ≤ ‖p - point φ z c a b‖
    from le_rfl)).2
  rw [coord_point] at h
  exact h

private lemma re_near (φ : ℝ) (z p : ℂ) (c : Bool) (a b : ℝ) :
    |along c (localCoord φ z p) - a| ≤ ‖p - point φ z c a b‖ := by
  have h := (coord_near φ z c (show ‖p - point φ z c a b‖ ≤ ‖p - point φ z c a b‖
    from le_rfl)).1
  rw [coord_point, show along c ⟨if c then a else -a,b⟩ = a by cases c <;> simp [along]] at h
  exact h

def Usable (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (r R : ℝ)
    (ω : T.V → Bool) (c : Bool) (v : T.V) : Prop :=
  v ∈ ink (window T φ R) ω c ∧ Allowed c r R (localCoord φ z (T.pos v))

private lemma usable_of_site (hv : v ∈ (layout T φ z r R).sites (some c)) (hw : ω v = c) :
    Usable T φ z r R ω c v := ⟨⟨(Finset.mem_filter.mp hv).1, hw⟩, Or.inl (band_of_site hv)⟩

namespace Setup
include H

lemma bottom_walk (h : ω ∈ (down φ z c r).crossing T c) :
    ∃ a b, ∃ p : T.G.Walk a b, (∀ v ∈ p.support, Usable T φ z r R ω c v) ∧
      ((window T φ R).atSite a).im ≤ 0 ∧
      2*(r/32) ≤ ‖T.pos a - inner φ z c r‖ ∧ 2*(R/32) ≤ ‖T.pos a - outer φ z c R‖ ∧
      ‖T.pos b - inner φ z c r‖ < r/32 := by
  obtain ⟨a,b,p,hp,⟨i,hi,hi'⟩,j,hj,hj'⟩ := run H.down_inside h
  have hd := H.mesh
  have hr := H.pos
  have hR := H.scale
  let B := down φ z c r
  have hi₁ : (localCoord B.angle B.center i).re = -(96*(r/32)/2) := hi.1
  have hj₁ : (localCoord B.angle B.center j).re = 96*(r/32)/2 := hj.1
  have hj₂ : |(localCoord B.angle B.center j).im| ≤ r/32/2 := hj.2
  rw [(down_coord φ z c r i).1] at hi₁
  rw [(down_coord φ z c r j).1] at hj₁
  rw [(down_coord φ z c r j).2] at hj₂
  have ha : (localCoord φ z (T.pos a)).im ≤ -r/10 := by
    linarith [(abs_le.mp (coord_near φ z c hi').2).2]
  refine ⟨a,b,p, fun v hv => usable_of_site (hp v hv).1 (hp v hv).2,
    ?_, ?_, ?_, ?_⟩
  · rw [(global_coord T φ R z c a).2]
    linarith [(H.offset (c := c)).2.2]
  · unfold inner
    linarith [(abs_le.mp (im_near φ z (T.pos a) c (21*r/25) (72*r/25))).1]
  · unfold outer
    linarith [(abs_le.mp (im_near φ z (T.pos a) c (7*R/25) (24*R/25))).1]
  · have he := port_dist φ z c (21*r/25) (72*r/25) j
    rw [show (localCoord φ z j).im - 72*r/25 = 0 by linarith, abs_zero] at he
    have ht := norm_add_le (T.pos b-j) (j-inner φ z c r)
    rw [sub_add_sub_cancel] at ht
    unfold inner at *
    linarith

lemma side_walk (h : ω ∈ (exitBox φ z c R).crossing T c) :
    ∃ a b, ∃ p : T.G.Walk a b, (∀ v ∈ p.support, Usable T φ z r R ω c v) ∧
      ‖T.pos a - outer φ z c R‖ < R/32 ∧ 2*(R/32) ≤ ‖T.pos b - outer φ z c R‖ ∧
      2*R ≤ along c ((window T φ R).atSite b) ∧ 0 < ((window T φ R).atSite b).im := by
  obtain ⟨a,b,p,hp,⟨i,hi,hi'⟩,j,hj,hj'⟩ := run H.exit_inside h
  have hd := H.mesh.trans H.le
  have hR := H.large
  let B := exitBox φ z c R
  have hi₁ : (localCoord B.angle B.center i).re = -(64*(R/32)/2) := hi.1
  have hi₂ : |(localCoord B.angle B.center i).im| ≤ R/32/2 := hi.2
  have hj₁ : (localCoord B.angle B.center j).re = 64*(R/32)/2 := hj.1
  have hj₂ : |(localCoord B.angle B.center j).im| ≤ R/32/2 := hj.2
  rw [(exit_coord φ z c R i).1] at hi₁
  rw [(exit_coord φ z c R i).2] at hi₂
  rw [(exit_coord φ z c R j).1] at hj₁
  rw [(exit_coord φ z c R j).2] at hj₂
  have hb : 227*R/100 ≤ along c (localCoord φ z (T.pos b)) := by
    linarith [(abs_le.mp (coord_near φ z c hj').1).1]
  refine ⟨a,b,p, fun v hv => usable_of_site (hp v hv).1 (hp v hv).2, ?_, ?_, ?_, ?_⟩
  · have he := port_dist φ z c (7*R/25) (24*R/25) i
    rw [show along c (localCoord φ z i) - 7*R/25 = 0 by linarith, abs_zero] at he
    have ht := norm_add_le (T.pos a-i) (i-outer φ z c R)
    rw [sub_add_sub_cancel] at ht
    unfold outer at *
    linarith
  · unfold outer
    linarith [(abs_le.mp (re_near φ z (T.pos b) c (7*R/25) (24*R/25))).2]
  · rw [(global_coord T φ R z c b).1]
    linarith [(abs_le.mp (H.offset (c := c)).1).1]
  · rw [(global_coord T φ R z c b).2]
    linarith [(H.offset (c := c)).2.1, (abs_le.mp (coord_near φ z c hj').2).1, abs_le.mp hj₂]

lemma arm_sites {σ : T.V → Bool} (h : Ready T φ z r R c σ l) (hv : v ∈ l) :
    v ∈ (window T φ R).sites ∧ Allowed c r R (localCoord φ z (T.pos v)) ∧
    ¬ Band (!c) r R (localCoord φ z (T.pos v)) := by
  have hd := H.mesh
  have hr := H.pos
  have hR := H.scale
  have hw : 3*r + T.dMax ≤ R := by linarith
  have hmem := ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr h.1) hw hv
  have hrad : 3*r - T.dMax ≤ ‖T.pos v-z‖ ∧ ‖T.pos v-z‖ < R + T.dMax :=
    (Finset.mem_filter.mp hmem).2
  have hh : ‖T.pos v-z‖ ≤ 101*R/100 := by linarith [hrad.2]
  have ha : Allowed c r R (localCoord φ z (T.pos v)) := by
    right
    refine ⟨by rwa [coord_norm], ?_⟩
    obtain ⟨_, _, _, hc, _⟩ := h.1
    exact (hc v hv).2
  exact ⟨H.site (h.1.vertex_bound (by linarith) hv).1 ha, ha, h.2.2.2 v hv⟩

lemma support (c : Bool) (A : Finset T.V) (h : A ∈ (layout T φ z r R).witnesses c) :
    A ⊆ (layout T φ z r R).sites none ∪ (layout T φ z r R).sites (some c) := by
  obtain ⟨σ,l,hl,rfl⟩ := h
  intro v hv
  obtain ⟨hs,_,hbad⟩ := H.arm_sites hl (List.mem_toFinset.mp hv)
  by_cases h : Band c r R (localCoord φ z (T.pos v))
  · exact Finset.mem_union_right _ (H.band_site (hl.1.vertex_bound
      (by linarith [H.scale,H.pos]) (List.mem_toFinset.mp hv)).1 h)
  refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, ?_⟩)
  change zone φ z r R (T.pos v) = none
  cases c <;> simp_all only [Bool.not_false, Bool.not_true, zone, ↓reduceIte]

end Setup

/-! ### Gluing and the extremal-foot event -/

private lemma corridor_append {l k : List Box} :
    corridor T c (l ++ k) ⊆ corridor T c l ∩ corridor T c k := by
  induction l with
  | nil => exact fun _ h => ⟨trivial,h⟩
  | cons b l ih => exact fun _ h => ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

private lemma foot_near {A : Set T.V} {e : T.V × T.V} (h : Bottom D A e) :
    |(D.atSite e.1).re - foot D e| ≤ T.dMax := by
  obtain ⟨hu,hv,ha,h₁,h₂⟩ := h
  have hf := (show Bottom D A e from ⟨hu,hv,ha,h₁,h₂⟩).point.2
  have he : LowerAt D A (footPoint D e) e.1 := by
    refine ⟨hu, by rwa [hf], e.2, hv, ha, ?_, ?_⟩
    · intro he
      rw [he] at hf
      linarith
    · have hd : 0 < (D.atSite e.2).im - (D.atSite e.1).im := by linarith
      refine ⟨-(D.atSite e.1).im / _, div_nonneg (neg_nonneg.mpr h₁) hd.le, ?_, rfl⟩
      rw [div_le_iff₀ hd]
      linarith
  exact he.near

namespace Setup
include H

/-- Join both ends of the old arm. The new crossings need no prescribed
contact vertex, and the old arm can wander back toward either circle. -/
theorem extend (h : ω ∈ (layout T φ z r R).outer c)
    (hc : ω ∈ corridor T c (boxes φ z r R c)) :
    ∃ a b, ∃ p : T.G.Walk a b, (∀ v ∈ p.support, Usable T φ z r R ω c v) ∧
      ((window T φ R).atSite a).im ≤ 0 ∧
      2*R ≤ along c ((window T φ R).atSite b) ∧ 0 < ((window T φ R).atSite b).im := by
  obtain ⟨A, ⟨σ,l,hl,rfl⟩, hω⟩ := h
  obtain ⟨hn, _, hw, _⟩ := hl.1
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l hne hw
  have hp' : ∀ v ∈ p.support, Usable T φ z r R ω c v := by
    rw [hp]
    intro v hv
    obtain ⟨hs, ha, _⟩ := H.arm_sites hl hv
    exact ⟨⟨hs,hω _ (List.mem_toFinset.mpr hv)⟩, ha⟩
  obtain ⟨a,b,q,hq,ha,ha₁,ha₂,hb⟩ := H.bottom_walk (c := c) (ω := ω) hc.1
  obtain ⟨d,e,t,ht,hd,he,he₁,he₂⟩ := H.side_walk (c := c) (ω := ω) hc.2.1
  have hcir : ω ∈ corridor T c (frame (inner φ z c r) (r/32)) ∩
      corridor T c (frame (outer φ z c R) (R/32)) := corridor_append hc.2.2
  have hm := H.mesh
  have hr := H.pos
  have hR := H.scale
  have hstart := hl.2.1 _ (List.head?_eq_some_head hne)
  have hend := hl.2.2.1 _ (List.getLast?_eq_some_getLast hne)
  have hfar : 2*(r/32) ≤ ‖T.pos (l.getLast hne) - inner φ z c r‖ := by
    unfold inner
    unfold outer at hend
    linarith [(abs_le.mp (im_near φ z (T.pos (l.getLast hne)) c (7*R/25) (24*R/25))).1,
      (abs_le.mp (im_near φ z (T.pos (l.getLast hne)) c (21*r/25) (72*r/25))).2]
  have hi (v : T.V) (hv : ∃ w, T.G.Adj v w) (hv' : ω v = c)
      (hs : ‖T.pos v - inner φ z c r‖ < 2*(r/32)) : Usable T φ z r R ω c v :=
    usable_of_site (H.band_site hv (inner_band hr (by linarith))) hv'
  have ho (v : T.V) (hv : ∃ w, T.G.Adj v w) (hv' : ω v = c)
      (hs : ‖T.pos v - outer φ z c R‖ < 2*(R/32)) : Usable T φ z r R ω c v :=
    usable_of_site (H.band_site hv (outer_band H.large (by linarith))) hv'
  obtain ⟨m,hm'⟩ := join q p ha₁ hb hstart hfar hq hp' hi (frame_circuit (by linarith) hcir.1)
  obtain ⟨n,hn'⟩ := join m t ha₂ hend hd he hm' ht ho (frame_circuit (by linarith) hcir.2)
  exact ⟨a,e,n,hn',ha,he₁,he₂⟩

theorem trace (h : ω ∈ (layout T φ z r R).outer c)
    (hc : ω ∈ corridor T c (boxes φ z r R c)) :
    let D := window T φ R
    ∃ e, Bottom D (ink D ω c) e ∧ |foot D e - x| ≤ 2*r ∧
      ∃ γ, Trace D (ink D ω c) γ ∧ γ 0 = footPoint D e ∧ 2*R ≤ along c (γ 1) ∧
        ∀ t ∈ J, Strip c R (γ t) ∧ (0 < t → 0 < (γ t).im) := by
  obtain ⟨a,b,p,hp,ha,hb,hb'⟩ := H.extend h hc
  obtain ⟨e,he,he',γ,hγ,h₀,h₁,ht⟩ := cut p ha hb' (fun v hv =>
    And.intro (hp v hv).1 (H.bounds (hp v hv).2).1)
  refine ⟨e,he,?_,γ,hγ,h₀,by rwa [h₁],ht⟩
  have hbase := (H.bounds (hp _ he').2).2.2 he.2.2.2.1
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (foot_near he), abs_le.mp hbase, H.mesh, T.dMax_pos]

/-- The actual inclusion in the event used by the packing lemma. -/
theorem glue :
    let L := layout T φ z r R
    L.outer true ∩ L.outer false ∩
      (corridor T true (L.boxes true) ∩ corridor T false (L.boxes false)) ⊆
      twoPaths (window T φ R) true x r := by
  rintro L ω ⟨⟨h,k⟩,hi,ho⟩
  have hR := H.large
  constructor
  · obtain ⟨e,he,hx,γ,hγ,h₀,h₁,ht⟩ := H.trace h hi
    refine ⟨e, ⟨he,γ,hγ,h₀,h₁,?_⟩, by linarith [(abs_le.mp hx).2]⟩
    intro t h
    obtain ⟨⟨a,_,b⟩,hpos⟩ := ht t h
    change -3*R/2 ≤ (γ t).re at a
    refine ⟨show -(2*R) < (γ t).re by linarith, ?_, b⟩
    rcases eq_or_lt_of_le h.1 with h'|h'
    · rw [← h', h₀, he.point.2]
    · exact (hpos h').le
  · obtain ⟨e,he,hx,γ,hγ,h₀,h₁,ht⟩ := H.trace k ho
    change 2*R ≤ -(γ 1).re at h₁
    refine ⟨e, ⟨he,γ,hγ,h₀,show (γ 1).re ≤ -(2*R) by linarith,
      (ht 1 ⟨zero_le_one,le_rfl⟩).1.2.2, ?_⟩, by linarith [(abs_le.mp hx).1]⟩
    intro t h
    obtain ⟨⟨a,b,_⟩,hpos⟩ := ht t h
    change -3*R/2 ≤ -(γ t).re at a
    change -(γ t).re ≤ 7*R/2 at b
    exact ⟨show -2*(2*R) ≤ (γ t).re by linarith, show (γ t).re ≤ 2*R by linarith, hpos⟩

end Setup

/-! ### The landing estimate and its translation -/

variable {p : unitInterval} {η δ t : ℝ} {f : ℝ → ℝ}

/-- Only the original half-plane is used in this input. The witnesses
are arms of the specified kind with prepared landings. There is no base
crossing, exit extension, or joining circuit in the event. -/
def Landing (T : PeriodicTriangulation) (p : unitInterval) (η r R φ : ℝ) : Prop :=
  ∀ t : ℝ, η * (T.percMeasure p).real
      (halfPlaneArmEvent T φ word2BW (boundaryPoint φ t) (3*r) R) ≤
    (T.percMeasure p).real (prepared T φ (boundaryPoint φ t) r R)

def PreparedSeparation (T : PeriodicTriangulation) : Prop :=
  ∃ η r₀ : ℝ, 0 < η ∧ ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
    Landing T halfParam η r R φ

theorem prepared_depends (hw : 3*r + T.dMax ≤ R) :
    DependsOnFinset (prepared T φ z r R)
      (T.annulusVertsFinset z (3*r - T.dMax) (R + T.dMax)) := by
  intro ω σ he
  simp only [prepared, Ready, Set.mem_ofPred_eq, ArmLanding.arm_congr hw he]

theorem Ready.translate (a : ℤ × ℤ) (h : Ready T φ z r R c (shiftConfig T a ω) l) :
    Ready T φ (z + latticeVector T a) r R c ω (l.map (T.shiftV a)) := by
  have he (v : T.V) (c : Bool) (x y : ℝ) :
      T.pos (T.shiftV a v) - point φ (z + latticeVector T a) c x y =
        T.pos v - point φ z c x y := by
    rw [point, point, ← sub_sub, shift_relative, sub_sub]
  have inv {v : T.V} {b : Option T.V} (hv : v ∈ b.map (T.shiftV a)) :
      ∃ u ∈ b, T.shiftV a u = v := by
    cases b with
    | none => simp at hv
    | some u => exact ⟨u,rfl,by simpa using hv⟩
  refine ⟨shift_local_arm a h.1, ?_, ?_, ?_⟩
  · intro v hv
    rw [List.head?_map] at hv
    obtain ⟨u,hu,rfl⟩ := inv hv
    rw [inner, he]
    exact h.2.1 u hu
  · intro v hv
    rw [List.getLast?_map] at hv
    obtain ⟨u,hu,rfl⟩ := inv hv
    rw [outer, he]
    exact h.2.2.1 u hu
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [localCoord, shift_relative]
    exact h.2.2.2 u hu

theorem prepared_outer :
    prepared T φ z r R ⊆ (layout T φ z r R).outer true ∩ (layout T φ z r R).outer false := by
  intro ω h
  have aux (c : Bool) : ω ∈ (layout T φ z r R).outer c := by
    obtain ⟨l,hl⟩ := h c
    refine ⟨l.toFinset, ⟨ω,l,hl,rfl⟩, fun v hv => ?_⟩
    obtain ⟨_,_,_,hc,_⟩ := hl.1
    exact (hc _ (List.mem_toFinset.mp hv)).1
  exact ⟨aux true, aux false⟩

theorem Landing.shift (h : Landing T p η r R φ) (hw : 3*r + T.dMax ≤ R)
    (t : ℝ) (a : ℤ × ℤ) :
    let z := boundaryPoint φ t + latticeVector T a
    η * (T.percMeasure p).real (localArms T φ word2BW z (3*r) R) ≤ (T.percMeasure p).real
      ((layout T φ z r R).outer true ∩ (layout T φ z r R).outer false) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  dsimp only
  rw [← preimage_localArms, localArms_boundary, percMeasure_shift_eq T p a (ArmLanding.depends_halfPlane hw)]
  refine (h t).trans ?_
  rw [← percMeasure_shift_eq T p a (prepared_depends hw)]
  refine measureReal_mono ?_
  intro ω hω
  apply prepared_outer
  intro c
  obtain ⟨l,hl⟩ := hω c
  exact ⟨_,hl.translate a⟩

/-- Per color, two long rectangles and two four-rectangle circuits. -/
def price (f : ℝ → ℝ) : ℝ := (f 96 * (f 64 * f 10 ^ 8)) ^ 2

theorem price_pos (h : ∀ a, 0 < a → 0 < f a) : 0 < price f := by
  have := h 10 (by norm_num)
  have := h 64 (by norm_num)
  have := h 96 (by norm_num)
  unfold price
  positivity

theorem works (hs : 128*s ≤ r) (hm : 3200*T.dMax ≤ r) (hp : 100*T.dLambda ≤ r)
    (hR : 40*r ≤ R) (hx : |x| + 2*r ≤ R/4) (h : Landing T p η r R φ) (t : ℝ) (a : ℤ × ℤ)
    (hn : Near (window T φ R) x 0 (boundaryPoint φ t + latticeVector T a)) :
    let z := boundaryPoint φ t + latticeVector T a
    (layout T φ z r R).Works p s (2*R) f η (price f)
      (localArms T φ word2BW z (3*r) R) (twoPaths (window T φ R) true x r) := by
  have H : Setup T φ (boundaryPoint φ t + latticeVector T a) r R x := ⟨hm,hp,hR,hx,hn⟩
  refine ⟨H.support, H.rectangles hs, ?_, h.shift (by linarith [H.pos]) t a, H.glue⟩
  apply le_of_eq
  simp only [layout, boxes, down, exitBox, frame, List.cons_append, List.nil_append, cost, price]
  ring

/-- This is the two-arm component of the cell input, with a specific
window and cutoff and an explicit price independent of φ, r and R. -/
theorem twoData (hs : 128*s ≤ r) (hm : 3200*T.dMax ≤ r) (hp : 100*T.dLambda ≤ r)
    (hR : 40*r ≤ R) (h : Landing T p η r R φ) (f : ℝ → ℝ) :
    TwoData (window T φ R) p s (2*R) f η (price f) r R true := by
  intro x hx t a z hn
  exact ⟨layout T φ z r R, works hs hm hp hR hx h t a hn⟩

theorem PreparedSeparation.cells (h : PreparedSeparation T) (s : ℝ) (f : ℝ → ℝ)
    (hrs : ∀ L, HasUniformEuclideanRSW T halfParam s L f) :
    ∃ η r₀ : ℝ, 0 < η ∧ 0 < price f ∧ 1 ≤ r₀ ∧ 3200*T.dMax ≤ r₀ ∧
      ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
        TwoData (window T φ R) halfParam s (2*R) f η (price f) r R true := by
  obtain ⟨η,a,hη,h⟩ := h
  refine ⟨η,max 1 (max (3200*T.dMax) (max (100*T.dLambda) (max (128*s) a))), hη,
    price_pos (fun _ ha => ((hrs 0).2.1 _ ha).1), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro r R hr hR φ
  simp only [max_le_iff] at hr
  exact twoData hr.2.2.2.1 hr.2.1 hr.2.2.1 hR (h r R hr.2.2.2.2 hR φ) f

/-- Uniform in the angle and the boundary point. The only probabilistic
inputs are critical RSW and the prepared exterior landing estimate. -/
theorem PreparedSeparation.upper (h : PreparedSeparation T) (hBR : BollobasRiordanLR T) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word2BW r R ≤ C * (r/R) := by
  obtain ⟨s,f,_,_,hrs⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨η,r₀,hη,hδ,h₀,hd,hcell⟩ := h.cells s f hrs
  refine ⟨max 1600 (20/(η*price f)), r₀, by positivity, h₀, ?_⟩
  intro r R hr hrR φ
  have hp := zero_lt_one.trans_le (h₀.trans hr)
  have hdiv := div_nonneg hp.le (hp.le.trans hrR)
  rcases le_total R (40*r) with hsmall | hlarge
  · exact (ArmCorridors.halfPlane_upper T halfParam hp hrR hsmall φ word2BW).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiv)
  · have hu := (hcell r R hr hlarge φ).upper (hrs (2*R)) hη hδ hp (by linarith) hlarge
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdiv)

/-! ### Reduction to the angular separation and local clearance

Use fixed separated arcs of length 1/1000 at each end. An endpoint in
one of these arcs lies inside the small joining circuit even with the
one-edge discrepancy in the definition. The collars give
clearance from the opposite bands for both colors.
-/

structure Direction where
  a : ℝ
  b : ℝ
  ha : 1/4 ≤ a
  hb : 1/2 ≤ b
  unit : a*a + b*b = 1

def portDir : Direction := ⟨7/25,24/25,by norm_num,by norm_num,by norm_num⟩

namespace Direction

variable (d : Direction)

def vec (c : Bool) : ℂ := ⟨if c then d.a else -d.a, d.b⟩

lemma norm (c : Bool) : ‖d.vec c‖ = 1 := by
  have h : ‖d.vec c‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases c <;> simpa [vec] using d.unit
  nlinarith [norm_nonneg (d.vec c)]

lemma bounds (c : Bool) : 1/2 ≤ (d.vec c).arg ∧ (d.vec c).arg ≤ Real.pi - 1/2 := by
  have hp := Complex.arg_nonneg_iff.mpr (show 0 ≤ (d.vec c).im from
    (by norm_num : (0 : ℝ) ≤ 1/2).trans d.hb)
  have hs : Real.sin (d.vec c).arg = d.b := by rw [Complex.sin_arg, d.norm, div_one]; rfl
  have h₁ := Real.abs_sin_le_abs (x := (d.vec c).arg)
  have h₂ := Real.abs_sin_le_abs (x := Real.pi - (d.vec c).arg)
  rw [abs_of_nonneg hp, hs] at h₁
  rw [Real.sin_pi_sub, hs, abs_of_nonneg (sub_nonneg.mpr (Complex.arg_le_pi _))] at h₂
  constructor <;> linarith [d.hb, le_abs_self d.b]

lemma gap : (d.vec true).arg + 1/2 ≤ (d.vec false).arg := by
  have hc (c : Bool) : Real.cos (d.vec c).arg = (d.vec c).re := by
    rw [Complex.cos_arg (norm_ne_zero_iff.mp (by rw [d.norm]; norm_num)), d.norm, div_one]
  have ha : Real.cos (d.vec true).arg = d.a := hc true
  have hb : Real.cos (d.vec false).arg = -d.a := hc false
  have hmem (c : Bool) : (d.vec c).arg ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [(d.bounds c).1], Complex.arg_le_pi _⟩
  have hle : (d.vec true).arg ≤ (d.vec false).arg := by
    by_contra! hlt
    linarith [Real.antitoneOn_cos (hmem false) (hmem true) hlt.le, d.ha]
  have h := Real.abs_cos_sub_cos_le (d.vec true).arg (d.vec false).arg
  rw [ha,hb,abs_of_nonpos (sub_nonpos.mpr hle)] at h
  linarith [le_abs_self (d.a - -d.a), d.ha]

def arcs (i : Fin 2) : AngleArc :=
  let t := (d.vec (word2BW i)).arg
  ⟨t,t+1/1000,by dsimp [t]; linarith [(d.bounds (word2BW i)).1],
    by dsimp [t]; linarith [(d.bounds (word2BW i)).2, Real.pi_pos], by linarith⟩

theorem separated : IsSeparatedHalfPlaneArcs (1/1000) d.arcs := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i
    obtain ⟨a,b⟩ := d.bounds (word2BW i)
    dsimp only [arcs]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    change (d.vec true).arg + 1/1000 + 1/1000 ≤ (d.vec false).arg
    linarith [d.gap]

private lemma near_ray (i : Fin 2) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : (d.arcs i).lo ≤ posAngle q ∧ posAngle q ≤ (d.arcs i).hi) :
    ‖q - (ρ : ℂ) * d.vec (word2BW i)‖ ≤ |‖q‖-ρ| + ρ/1000 := by
  let a := (d.vec (word2BW i)).arg
  let b := posAngle q
  let F := Garban.Grid.Ports.point 0 (8*ρ)
  have he : F a = (ρ : ℂ) * d.vec (word2BW i) := by
    have hv := Complex.norm_mul_exp_arg_mul_I (d.vec (word2BW i))
    rw [d.norm, Complex.ofReal_one, one_mul] at hv
    dsimp only [F, Garban.Grid.Ports.point, a]
    rw [zero_add, show 8*ρ/8 = ρ by ring, hv, mul_comm]
  have hr : ‖q - F b‖ = |‖q‖-ρ| := by
    have h := Garban.Grid.Ports.radial_error 0 q (8*ρ)
    rw [sub_zero, show 8*ρ/8 = ρ by ring] at h
    exact h
  have hu : |b-a| ≤ 1/1000 := by
    change a ≤ b ∧ b ≤ a + 1/1000 at ha
    exact abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ht : ‖F b - F a‖ ≤ ρ/1000 := by
    refine (Garban.Grid.Ports.point_lipschitz 0 (by positivity : 0 ≤ 8*ρ) b a).trans ?_
    linarith [mul_le_mul_of_nonneg_right hu hρ.le]
  have h := norm_add_le (q-F b) (F b-F a)
  rw [sub_add_sub_cancel, hr] at h
  rw [← he]
  linarith

end Direction

private lemma inner_coord (φ : ℝ) (z : ℂ) (c : Bool) (r : ℝ) :
    localCoord φ z (inner φ z c r) = ((3*r : ℝ) : ℂ) * portDir.vec c := by
  rw [inner, coord_point]
  cases c <;> apply Complex.ext <;> simp [Direction.vec, portDir] <;> ring

private lemma outer_coord (φ : ℝ) (z : ℂ) (c : Bool) (R : ℝ) :
    localCoord φ z (outer φ z c R) = (R : ℂ) * portDir.vec c := by
  rw [outer, coord_point]
  cases c <;> apply Complex.ext <;> simp [Direction.vec, portDir] <;> ring

/-- One color with the prescribed inner and outer angular windows. -/
def Lands (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (r R : ℝ) (i : Fin 2)
    (ω : T.V → Bool) (l : List T.V) : Prop :=
  IsArmIn T (rotHalfPlane φ) (word2BW i) z (3*r) R ω l ∧
  (∀ v ∈ l.head?, (portDir.arcs i).lo ≤ posAngle (localCoord φ z (T.pos v)) ∧
    posAngle (localCoord φ z (T.pos v)) ≤ (portDir.arcs i).hi) ∧
  ∀ v ∈ l.getLast?, (portDir.arcs i).lo ≤ posAngle (localCoord φ z (T.pos v)) ∧
    posAngle (localCoord φ z (T.pos v)) ≤ (portDir.arcs i).hi

theorem Lands.endpoints {i : Fin 2} (h : Lands T φ z r R i ω l)
    (hm : 3200*T.dMax ≤ r) (hR : 40*r ≤ R) :
    (∀ v ∈ l.head?, ‖T.pos v - inner φ z (word2BW i) r‖ < r/32) ∧
    (∀ v ∈ l.getLast?, ‖T.pos v - outer φ z (word2BW i) R‖ < R/32) := by
  have hr : 0 < r := by linarith [T.dMax_pos]
  have hw : 3*r + T.dMax ≤ R := by linarith
  constructor
  · intro v hv
    have hd := Garban.Grid.Ports.head_shell h.1 hw hv
    have ha := portDir.near_ray i (by positivity : 0 < 3*r) (h.2.1 v hv)
    rw [coord_norm] at ha
    rw [← coord_norm φ, ← coord_sub φ z, inner_coord]
    linarith
  · intro v hv
    have hd := Garban.Grid.Ports.endpoint_shell h.1 hw hv
    have ha := portDir.near_ray i (by linarith : 0 < R) (h.2.2 v hv)
    rw [coord_norm] at ha
    rw [← coord_norm φ, ← coord_sub φ z, outer_coord]
    linarith

/-- All of a sector is on its intended side of the vertical through
the source. No small-mesh argument is needed for this fact. -/
theorem Direction.side (d : Direction) (i : Fin 2) {p : ℂ}
    (h : p ∈ RadialArm.halfSector φ z (d.arcs i)) :
    0 ≤ along (word2BW i) (localCoord φ z p) := by
  let q := localCoord φ z p
  change 0 ≤ along (word2BW i) q
  by_cases hz : q = 0
  · rw [hz]
    cases word2BW i <;> simp [along]
  have hp := norm_pos_iff.mpr hz
  have h₁ := d.near_ray i (q := q) hp ⟨h.2.1.le,h.2.2.le⟩
  rw [sub_self, abs_zero, zero_add] at h₁
  have h₂ := (Complex.abs_re_le_norm _).trans h₁
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left d.ha hp.le
  cases e : word2BW i <;> rw [e] at h₂ <;>
    simp only [along, vec, Bool.false_eq_true, ↓reduceIte] at h₂ ⊢ <;>
    linarith [abs_le.mp h₂]

/-- The entire padded inner band lies in the inner collar. Every point
of the padded outer band is in the outer collar. -/
theorem band_in_collar {p : ℂ} (hr : 0 < r) (hR : 0 < R)
    (h : Band c r R (localCoord φ z p)) :
    ‖p-z‖ ≤ 3*(3*r)/2 ∨ 2*R/3 ≤ ‖p-z‖ := by
  rw [← coord_norm φ]
  rcases h with ⟨a,b,d,e⟩ | ⟨_,_,d,_⟩
  · left
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [← along_abs c, abs_of_nonneg (by linarith : 0 ≤ along c (localCoord φ z p))]
    have hy : |(localCoord φ z p).im| ≤ 298*r/100 := abs_le.mpr ⟨by linarith,e⟩
    linarith
  · right
    exact le_trans (by linarith : 2*R/3 ≤ (localCoord φ z p).im) (Complex.im_le_norm _)

/-- Consequence of the guarded approach at both ends. An arm can make
arbitrary excursions between the two collars. -/
theorem collared_subset (hm : 3200*T.dMax ≤ r) (hR : 40*r ≤ R) :
    Annular.collared T φ word2BW portDir.arcs portDir.arcs (boundaryPoint φ t) (3*r) R ⊆
      prepared T φ (boundaryPoint φ t) r R := by
  rintro ω ⟨arms,ha,_,hi,ho,hguard⟩
  let z := boundaryPoint φ t
  have he : {p | p-z ∈ rotHalfPlane φ} = rotHalfPlane φ := by
    ext u
    simp only [rotHalfPlane, Set.mem_ofPred_eq, z, boundaryPoint, mul_sub, undo_rotation,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hr : 0 < r := by linarith [T.dMax_pos]
  have hR' : 0 < R := by linarith
  have aux (i : Fin 2) : ∃ l, Ready T φ z r R (word2BW i) ω l := by
    have hh : Lands T φ z r R i ω (arms i) := ⟨ha i, hi i, ho i⟩
    obtain ⟨hin,hout⟩ := hh.endpoints hm hR
    refine ⟨arms i, by rw [he]; exact ha i, hin, hout, ?_⟩
    intro v hv hbad
    have hp := (band_in_collar hr hR' hbad).elim (hguard i v hv).1 (hguard i v hv).2
    have hs := portDir.side i hp
    have hneg := band_pos hr hR' hbad
    rw [show along (!(word2BW i)) (localCoord φ z (T.pos v)) =
      -along (word2BW i) (localCoord φ z (T.pos v)) by cases word2BW i <;> simp [along]] at hneg
    exact (neg_pos.mp hneg).not_ge hs
  intro c
  cases c
  · exact aux 1
  · exact aux 0

/-! ### Matching radial windows at the remaining bounded ratios -/

private lemma radial_collared :
    (⋂ i, RadialArm.event T (RadialArm.halfSector φ z (portDir.arcs i))
      (word2BW i) z r R) ⊆
      Annular.collared T φ word2BW portDir.arcs portDir.arcs z r R := by
  intro ω h
  have hex (i : Fin 2) : ∃ l, IsArmIn T (RadialArm.halfSector φ z (portDir.arcs i))
      (word2BW i) z r R ω l := by
    obtain ⟨l,hl,_⟩ := Set.mem_iInter.mp h i
    exact ⟨l,hl⟩
  choose arms ha using hex
  have hm (i : Fin 2) (v : T.V) (hv : v ∈ arms i) :
      T.pos v ∈ RadialArm.halfSector φ z (portDir.arcs i) := by
    obtain ⟨_,_,_,hc,_⟩ := ha i
    exact (hc _ hv).2
  refine ⟨arms, ?_, ?_, ?_, ?_, fun i v hv => ⟨fun _ => hm i v hv, fun _ => hm i v hv⟩⟩
  · intro i
    obtain ⟨n,hn,hw,hc,hi,hs,he⟩ := ha i
    exact ⟨n,hn,hw,fun v hv => ⟨(hc v hv).1,(hm i v hv).1⟩,hi,hs,he⟩
  · intro i j hij v hv hv'
    exact Set.disjoint_left.mp (RadialArm.halfSectors_disjoint φ z portDir.separated hij)
      (hm i v hv) (hm j v hv')
  · intro i v hv
    have h' := (hm i v (List.mem_of_mem_head? hv)).2
    exact ⟨h'.1.le,h'.2.le⟩
  · intro i v hv
    have h' := (hm i v (List.mem_of_mem_getLast? hv)).2
    exact ⟨h'.1.le,h'.2.le⟩

theorem short_collared (hrs : HasUniformEuclideanRSW T p s R f)
    (hs : RadialArm.aspect (1/1000)*s ≤ r) (hr : r ≤ R) (hR : R ≤ 256*r) :
    f (RadialArm.aspect (1/1000)) ^ 2 ≤ (T.percMeasure p).real
      (Annular.collared T φ word2BW portDir.arcs portDir.arcs (boundaryPoint φ t) r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have hi := portDir.separated
  have hd := RadialArm.halfSectors_disjoint φ (boundaryPoint φ t) hi
  refine le_trans ?_ (measureReal_mono radial_collared)
  refine RadialArm.iInter_lower (hrs.2.1 _ (RadialArm.aspect_pos hi.1)).1.le hr hd ?_
  intro i
  obtain ⟨_,hπ,hw⟩ := hi.2.1 i
  exact (RadialArm.lower_of_uniform_rsw hrs (word2BW i) (boundaryPoint φ t) hi.1 hw
    hs hr hR le_rfl).2 φ (by linarith [hi.1]) (RadialArm.on_boundary φ t).ge

/-! ### Guarded separation supplies all two-arm cells -/

/-- The long construction uses the input at radii 3r and R. For
40r ≤ R ≤ 768r direct radial RSW gives the same guarded approaches. -/
theorem of_guarded (hg : Annular.GuardedData T)
    (hrs : ∀ L, HasUniformEuclideanRSW T halfParam s L f) : PreparedSeparation T := by
  obtain ⟨k,a,hk,ha,hclear⟩ := hg.half_clear (j := 2) le_rfl word2BW
    (η := 1/1000) (η' := 1/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  let q := f (RadialArm.aspect (1/1000)) ^ 2
  have hq : 0 < q := pow_pos ((hrs 0).2.1 _ (RadialArm.aspect_pos (by norm_num))).1 _
  refine ⟨min k q, max a (max (3200*T.dMax) (RadialArm.aspect (1/1000)*s)), lt_min hk hq, ?_⟩
  intro r R hr hR φ t
  simp only [max_le_iff] at hr
  have hr' := zero_lt_one.trans_le (ha.trans hr.1)
  refine le_trans ?_ (measureReal_mono (collared_subset hr.2.1 hR))
  rcases le_total (256*(3*r)) R with hlong | hshort
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans ?_
    exact hclear φ t (3*r) R portDir.arcs portDir.arcs (by linarith [hr.1]) hlong
      portDir.separated portDir.separated
  · refine le_trans ?_ (short_collared (hrs R) (by linarith [hr.2.2]) (by linarith) hshort)
    exact (mul_le_of_le_one_right (le_min hk.le hq.le)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)).trans (min_le_right _ _)

/-- The two-arm clause of the critical cell construction. -/
theorem cells (hg : Annular.GuardedData T) :
    ∀ (s : ℝ) (f : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) →
      ∃ η δ r₀ : ℝ, 0 < η ∧ 0 < δ ∧
        ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
          ∃ (D : Window T) (L : ℝ), D.angle = φ ∧ TwoData D halfParam s L f η δ r R true := by
  intro s f hrs
  obtain ⟨η,r₀,hη,hδ,_,_,h⟩ := (of_guarded hg hrs).cells s f hrs
  exact ⟨η,price f,r₀,hη,hδ,fun r R hr hR φ =>
    ⟨window T φ R,2*R,rfl,h r R hr hR φ⟩⟩

/-- Uniform critical two-arm upper bound with no separate landing,
clearance, cell construction or extension assumption. -/
theorem upper (hBR : BollobasRiordanLR T) (hg : Annular.GuardedData T) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word2BW r R ≤ C * (r/R) := by
  obtain ⟨_,_,_,_,hrs⟩ := critical_uniform_rsw_of_br T hBR
  exact (of_guarded hg hrs).upper hBR

end PercolationRSW.HalfPlanePacking.Two
