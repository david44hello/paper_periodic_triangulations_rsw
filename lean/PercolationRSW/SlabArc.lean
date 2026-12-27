-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SquareGeometry
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-!
# Simple polygonal arcs in the buffered slab

The knots are the inner foot, all vertices of the crossing in their given
order, and the outer foot. We use the piecewise linear interpolation from
`PlanarGeometry`, keeping the entire stroke including both terminal stubs.
-/

namespace PercolationRSW.ArmSweep.Square

set_option autoImplicit false

open Reroute GuardAnnuli PeriodicTriangulation
open Envelope.Subdivision (expand vertex_mem endpoint_mem)

noncomputable section

variable {x y z : ℂ}

private lemma blend_injective (hne : x ≠ y) : Function.Injective (blend x y) := by
  intro s t h
  have hzero : ((s : ℂ) - (t : ℂ)) * (y - x) = 0 := by
    rw [show ((s : ℂ) - (t : ℂ)) * (y - x) = blend x y s - blend x y t by
      unfold blend
      push_cast
      ring, h, sub_self]
  exact Complex.ofReal_injective (sub_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne.symm)))

/-- A certificate for a nonempty chain of segments with first knot `x`
and remaining knots `l`. The set parameter records the exact image. -/
private structure ChainArc (x : ℂ) (l : List ℂ) (y : ℂ) (S : Set ℂ) : Prop where
  rest : l ≠ []
  finish : plCurve (x :: l) 1 = y
  inj : Set.InjOn (plCurve (x :: l)) (Set.Icc 0 1)
  image : plCurve (x :: l) '' Set.Icc (0 : ℝ) 1 = S

namespace ChainArc

private lemma segment (hne : x ≠ y) : ChainArc x [y] y (closedSeg x y) := by
  refine ⟨by simp, by simp [plCurve], (blend_injective hne).injOn, ?_⟩
  ext z
  exact ⟨fun ⟨t, ht, e⟩ => ⟨t, ht.1, ht.2, e.symm⟩,
    fun ⟨t, h₀, h₁, e⟩ => ⟨t, ⟨h₀, h₁⟩, e.symm⟩⟩

variable {l : List ℂ} {S : Set ℂ}

private lemma prepend (h : ChainArc y l z S) (hne : x ≠ y)
    (meet : ∀ p ∈ closedSeg x y, p ∈ S → p = y) :
    ChainArc x (y :: l) z (closedSeg x y ∪ S) := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil h.rest
  let f := plCurve (x :: y :: b :: r)
  let g := plCurve (y :: b :: r)
  have g₀ : g 0 = y := plCurve_zero _ (by simp)
  have left {t : ℝ} (ht : t ≤ 1 / 2) : f t = blend x y (2*t) := by
    simp only [f, plCurve, ht, ↓reduceIte, blend]
  have right {t : ℝ} (ht : 1 / 2 ≤ t) : f t = g (2*t-1) := by
    rcases ht.eq_or_lt with e | e
    · rw [← e, left le_rfl, show 2 * (1/2 : ℝ) = 1 by norm_num, sub_self, g₀]
      simp [blend]
    · simp only [f, plCurve, e.not_ge, ↓reduceIte, g]
  have lmem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hl : t ≤ 1/2) :
      f t ∈ closedSeg x y := ⟨2*t, by linarith [ht.1], by linarith, left hl⟩
  have arg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : 1/2 ≤ t) :
      2*t-1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have rmem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : 1/2 ≤ t) : f t ∈ S :=
    h.image ▸ (show f t ∈ g '' Set.Icc (0 : ℝ) 1 from ⟨_, arg ht hr, (right hr).symm⟩)
  have cross {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hl : s ≤ 1/2) (hr : 1/2 ≤ t) (e : f s = f t) : s = t := by
    have hsy := meet _ (lmem hs hl) (e.symm ▸ rmem ht hr)
    have h₁ := blend_injective hne ((left hl).symm.trans
      (hsy.trans (show y = blend x y 1 by simp [blend])))
    have h₂ := h.inj (arg ht hr) (Set.left_mem_Icc.mpr zero_le_one)
      ((right hr).symm.trans (e.symm.trans (hsy.trans g₀.symm)))
    linarith
  refine ⟨by simp, ?_, ?_, ?_⟩
  · change f 1 = z
    rw [right (by norm_num), show 2 * (1 : ℝ) - 1 = 1 by norm_num]
    exact h.finish
  · intro s hs t ht e
    change f s = f t at e
    rcases le_total s (1/2) with ls | rs <;> rcases le_total t (1/2) with lt | rt
    · rw [left ls, left lt] at e
      linarith [blend_injective hne e]
    · exact cross hs ht ls rt e
    · exact (cross ht hs lt rs e.symm).symm
    · rw [right rs, right rt] at e
      linarith [h.inj (arg hs rs) (arg ht rt) e]
  · change f '' Set.Icc (0 : ℝ) 1 = _
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (le_total t (1/2)).imp (lmem ht) (rmem ht)
    · rintro (⟨t, ht, ht', e⟩ | hp)
      · refine ⟨t/2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [left (by linarith), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact e.symm
      · obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := h.image.symm ▸ hp
        refine ⟨(t+1)/2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [right (by linarith), show 2*((t+1)/2)-1 = t by ring]

end ChainArc

/-! ### Strict inequalities along the pieces -/

variable {T : PeriodicTriangulation} {N ε : ℝ} {u v : T.V}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}

private lemma first_mem (x y : ℂ) : x ∈ closedSeg x y :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

private lemma last_mem (x y : ℂ) : y ∈ closedSeg x y := flip_segment (first_mem y x)

private lemma seg_cases (hz : z ∈ closedSeg x y) :
    z = x ∨ z = y ∨ z ∈ openSeg x y := by
  obtain ⟨t, ht, ht', e⟩ := hz
  rcases ht.eq_or_lt with e₀ | h₀
  · left
    simpa [← e₀] using e
  rcases ht'.eq_or_lt with e₁ | h₁
  · right; left
    simpa [e₁] using e
  exact Or.inr (Or.inr ⟨_, h₀, h₁, e⟩)

private lemma open_closed (hz : z ∈ openSeg x y) : z ∈ closedSeg x y := by
  obtain ⟨t, ht, ht', e⟩ := hz
  exact ⟨t, ht.le, ht'.le, e⟩

private lemma collapsed (hz : z ∈ closedSeg x x) : z = x := by
  obtain ⟨t, _, _, rfl⟩ := hz
  push_cast
  ring

private lemma positive_on_segment (hx : 0 < x.im) (hy : 0 < y.im)
    (hz : z ∈ closedSeg x y) : 0 < z.im := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  simp only [Complex.add_im, Complex.im_ofReal_mul]
  rcases ht.eq_or_lt with e | h
  · simpa [← e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos h hy)

private lemma box_lt_of_segment {r : ℝ} (hx : box x < r) (hy : box y ≤ r)
    (hz : z ∈ closedSeg x y) (hne : z ≠ y) : box z < r := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  have h₀ : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht' (by rintro rfl; simp at hne))
  have bound {a b : ℝ} (ha : |a| < r) (hb : |b| ≤ r) : |(1-t)*a + t*b| < r := by
    calc
      _ ≤ |(1-t)*a| + |t*b| := abs_add_le _ _
      _ = (1-t)*|a| + t*|b| := by rw [abs_mul, abs_mul, abs_of_pos h₀, abs_of_nonneg ht]
      _ < (1-t)*r + t*r := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha h₀)
          (mul_le_mul_of_nonneg_left hb ht)
      _ = r := by ring
  simp only [box, max_lt_iff, max_le_iff, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hx hy ⊢
  exact ⟨bound hx.1 hy.1, bound hx.2 hy.2⟩

/-- Even an arbitrary allowed choice of inner stub cannot end on the base.
At a zero of the imaginary part, regularity would put the entire supporting
edge on the base, whereas its initial vertex lies above it. -/
theorem Stub.positive (s : Stub T N ε u x) (g : Generic T N ε) : 0 < x.im := by
  have hu := s.base.1.1
  by_cases hi' : u ∈ entry T N ε
  · refine lt_of_le_of_ne (s.stays (last_mem _ _)).1 ?_
    intro h
    rcases s.edge with rfl | ⟨v, ha, _, hx⟩
    · exact hu.ne h
    have hz := g.inner.collinear ha (open_closed hx) (s.enters hi').1 3 h.symm
    exact hu.ne' hz.1
  by_cases ho : u ∈ exitSites T N ε
  · exact (s.exits ho).positive
  rwa [s.plain hi' ho]

/-- All points before a stub's terminal foot are strictly between the rims. -/
theorem Stub.between (s : Stub T N ε u x) (hn : 20*T.dMax ≤ N) (he : ε ≤ T.dMax)
    (hz : z ∈ closedSeg (T.pos u) x) (hne : z ≠ x) :
    lo T N ε < box z ∧ box z < hi T N ε := by
  refine ⟨?_, box_lt_of_segment s.base.1.2 (s.stays (last_mem _ _)).2.2 hz hne⟩
  by_cases hi' : u ∈ entry T N ε
  · exact (s.enters hi').2 z hz hne
  by_cases ho : u ∈ exitSites T N ε
  · have h := ((s.exits ho).strip hz).2.1
    unfold hi at h
    unfold lo
    linarith [T.dMax_pos]
  have e := s.plain hi' ho
  rw [e] at hz
  rw [collapsed hz]
  exact s.base.2

private lemma edge_inside (ha : (graph T N ε).Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    0 < z.im ∧ lo T N ε < box z ∧ box z < hi T N ε := by
  have hu := ha.2.1.1
  have hv := ha.2.2.1.1
  refine ⟨positive_on_segment hu.1 hv.1 hz, ha.2.2.2 _ hz, ?_⟩
  by_cases h : z = T.pos v
  · exact h.symm ▸ hv.2
  exact box_lt_of_segment hu.2 hv.2.le hz h

/-! ### Gluing consecutive segments in the order of the crossing -/

namespace Attachments

variable (P : Attachments T hn he)
local notation "K" => Reroute.Domain.belt (domain T hn he)
variable {a b w : (domain T hn he).belt} {l : List (domain T hn he).belt}

private def fromVertex (a b : K) (l : List K) : Set ℂ :=
  closedSeg (T.pos a.val) (T.pos b.val) ∪ P.stroke (b :: l)

private lemma stroke_cons (ha : (graph T N ε).Adj a.val b.val) :
    P.stroke (a :: b :: l) = closedSeg (P.point a) (T.pos a.val) ∪ P.fromVertex a b l := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [expand, List.mem_cons, List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact Or.inl (flip_segment hp)
    · rw [P.edge_eq ha] at hp
      exact Or.inr (Or.inl (open_closed hp))
    · exact Or.inr (Or.inr ⟨_, hi, hp⟩)
  · rintro (hp | hp | hp)
    · exact ⟨.inl a, vertex_mem.mpr (by simp), flip_segment hp⟩
    · rcases seg_cases hp with rfl | rfl | hp
      · exact ⟨.inl a, vertex_mem.mpr (by simp), first_mem _ _⟩
      · exact ⟨.inl b, vertex_mem.mpr (by simp), first_mem _ _⟩
      · exact ⟨.inr s(a,b), by rw [expand]; simp, (P.edge_eq ha).symm ▸ hp⟩
    · obtain ⟨i, hi, hp⟩ := hp
      exact ⟨i, by rw [expand]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi), hp⟩

private lemma stroke_plain (ha : (graph T N ε).Adj a.val b.val)
    (heq : P.point a = T.pos a.val) :
    P.stroke (a :: b :: l) = P.fromVertex a b l := by
  rw [P.stroke_cons ha, heq]
  apply Set.union_eq_self_of_subset_left
  exact fun p hp => Or.inl ((collapsed hp).symm ▸ first_mem _ _)

/-- If the suffix omits a vertex, it misses both that vertex's stub and
every open edge incident to it. This uses equality of the subdivision sites
at any common point, so also covers the case of two stubs on one omitted edge. -/
private lemma misses (g : Generic T N ε) (hnot : a ∉ l) (hz : z ∈ P.stroke l) :
    z ∉ P.piece (.inl a) ∧ ∀ b : K, z ∉ P.piece (.inr s(a,b)) := by
  obtain ⟨i, hi, hp⟩ := hz
  constructor
  · intro h
    rw [P.disjoint g hp h] at hi
    exact hnot (vertex_mem.mp hi)
  · intro b h
    rw [P.disjoint g hp h] at hi
    exact hnot (endpoint_mem hi (Sym2.mem_iff.mpr (Or.inl rfl)))

private lemma edge_meet (g : Generic T N ε) (ha : (graph T N ε).Adj a.val b.val)
    (hne : a ∉ b :: l) (p : ℂ) (hp : p ∈ closedSeg (T.pos a.val) (T.pos b.val))
    (hz : p ∈ P.stroke (b :: l)) : p = T.pos b.val := by
  obtain ⟨h₁, h₂⟩ := P.misses g hne hz
  rcases seg_cases hp with rfl | e | hp
  · exact (h₁ (first_mem _ _)).elim
  · exact e
  · exact (h₂ b ((P.edge_eq ha).symm ▸ hp)).elim

private lemma stub_meet (g : Generic T N ε) (ha : (graph T N ε).Adj a.val b.val)
    (hne : a ∉ b :: l) (p : ℂ) (hp : p ∈ closedSeg (P.point a) (T.pos a.val))
    (hz : p ∈ P.fromVertex a b l) : p = T.pos a.val := by
  have hs : p ∈ P.piece (.inl a) := flip_segment hp
  rcases hz with hm | hm
  · rcases seg_cases hm with e | rfl | hm
    · exact e
    · exact ((P.misses g hne (show T.pos b.val ∈ P.stroke (b :: l) from
        ⟨.inl b, vertex_mem.mpr (by simp), first_mem _ _⟩)).1 hs).elim
    · have he : p ∈ P.piece (.inr s(a,b)) := (P.edge_eq ha).symm ▸ hm
      exact (Sum.inl_ne_inr (P.disjoint g hs he)).elim
  · exact ((P.misses g hne hm).1 hs).elim

private def toFoot (l : List K) (w : K) : List ℂ :=
  l.map (fun a => T.pos a.val) ++ [P.point w]

/-- A terminal part of the walk, starting at its first vertex and ending
at the outer foot. No vertex of this suffix except the last carries a stub
of positive length. -/
private lemma suffix_arc (g : Generic T N ε) (ho : w.val ∈ exitSites T N ε)
    (hs : (a :: l).Nodup)
    (hc : (a :: l).IsChain (fun u v : K => (graph T N ε).Adj u.val v.val))
    (hl : (a :: l).getLast? = some w)
    (plain : ∀ u ∈ a :: l, u ≠ w → P.point u = T.pos u.val) :
    ChainArc (T.pos a.val) (P.toFoot l w) (P.point w) (P.stroke (a :: l)) := by
  induction l generalizing a with
  | nil =>
    have eq : a = w := Option.some.inj hl
    subst a
    have hne : T.pos w.val ≠ P.point w := by
      intro h
      exact (P.stub w).base.1.2.ne ((congrArg box h).trans ((P.stub w).exits ho).2.1)
    have him : P.stroke [w] = closedSeg (T.pos w.val) (P.point w) := by
      ext p
      simp only [stroke, Set.mem_ofPred_eq, expand, List.mem_singleton, exists_eq_left]
      rfl
    rw [him]
    exact ChainArc.segment hne
  | cons b l ih =>
    obtain ⟨hn, hs⟩ := List.nodup_cons.mp hs
    obtain ⟨ha, hc⟩ := List.isChain_cons_cons.mp hc
    rw [List.getLast?_cons_cons] at hl
    have haw : a ≠ w := by
      rintro rfl
      exact hn (List.mem_of_mem_getLast? hl)
    have h := ih hs hc hl (fun u hu => plain u (List.mem_cons_of_mem _ hu))
    rw [P.stroke_plain ha (plain a (by simp) haw)]
    exact h.prepend (T.pos_injective.ne ha.ne) (P.edge_meet g ha hn)

private structure Ends (l : List K) (a w : K) : Prop where
  head : l.head? = some a
  last : l.getLast? = some w
  enters : a.val ∈ entry T N ε
  exits : w.val ∈ exitSites T N ε
  plain : ∀ u ∈ l, u ≠ a → u ≠ w → P.point u = T.pos u.val

private lemma ends (hc : Crossing (domain T hn he) (l.map Subtype.val)) :
    ∃ a w : K, P.Ends l a w := by
  obtain ⟨x, hx, h₀⟩ := hc.start
  obtain ⟨y, hy, h₁⟩ := hc.finish
  have hne : l ≠ [] := by rintro rfl; contradiction
  let a := l.head hne
  let w := l.getLast hne
  have ha : l.head? = some a := List.head?_eq_some_head hne
  have hw : l.getLast? = some w := List.getLast?_eq_some_getLast hne
  have e₀ : (l.map Subtype.val).head? = some a.val := by rw [List.head?_map, ha]; rfl
  have e₁ : (l.map Subtype.val).getLast? = some w.val := by rw [List.getLast?_map, hw]; rfl
  refine ⟨a, w, ha, hw, (Option.some.inj (h₀.symm.trans e₀)) ▸ hx,
    (Option.some.inj (h₁.symm.trans e₁)) ▸ hy, ?_⟩
  intro u hu hua huw
  have hm : u.val ∈ l.map Subtype.val := List.mem_map_of_mem hu
  exact (P.stub u).plain
    (fun h => hua (Subtype.ext (Option.some.inj ((hc.first _ hm h).symm.trans e₀))))
    (fun h => huw (Subtype.ext (Option.some.inj ((hc.last _ hm h).symm.trans e₁))))

private lemma chain_arc (g : Generic T N ε)
    (hc : Crossing (domain T hn he) (l.map Subtype.val)) (e : P.Ends l a w) :
    ChainArc (P.point a) (P.toFoot l w) (P.point w) (P.stroke l) := by
  have hp := Envelope.Belt.proper_map.mp (Envelope.Belt.crossing_iff.mp hc).1
  have hne : P.point a ≠ T.pos a.val := by
    intro h
    exact (P.stub a).base.2.ne (((P.stub a).enters e.enters).1.symm.trans (congrArg box h))
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons u l =>
    have hu : u = a := Option.some.inj e.head
    subst u
    cases l with
    | nil =>
      have eq : a = w := Option.some.inj e.last
      exact (Set.disjoint_left.mp (separate hn he.2) e.enters (eq.symm ▸ e.exits)).elim
    | cons b l =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp hp.simple
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hp.chain
      have edge : (graph T N ε).Adj a.val b.val := hab
      have hl := e.last
      rw [List.getLast?_cons_cons] at hl
      have h := P.suffix_arc g e.exits hs ht hl (fun u hu =>
        e.plain u (List.mem_cons_of_mem _ hu) (fun eq => ha (eq ▸ hu)))
      have h' : ChainArc (T.pos a.val) (P.toFoot (b :: l) w) (P.point w)
          (P.fromVertex a b l) :=
        h.prepend (T.pos_injective.ne edge.ne) (P.edge_meet g edge ha)
      rw [P.stroke_cons edge]
      exact h'.prepend hne (P.stub_meet g edge ha)

/-- The entire stroke stays above the real axis, including its two feet. -/
theorem stroke_positive (g : Generic T N ε) (hz : z ∈ P.stroke l) : 0 < z.im := by
  obtain ⟨i, _, hz⟩ := hz
  cases i with
  | inl u =>
    exact positive_on_segment (P.stub u).base.1.1 ((P.stub u).positive g) hz
  | inr e =>
    obtain ⟨u, v, _, ha, hp⟩ := hz
    exact (edge_inside ha (open_closed hp)).1

private lemma between_feet (e : P.Ends l a w) (hz : z ∈ P.stroke l)
    (ha : z ≠ P.point a) (hw : z ≠ P.point w) :
    lo T N ε < box z ∧ box z < hi T N ε := by
  obtain ⟨i, hi, hz⟩ := hz
  cases i with
  | inl u =>
    by_cases hu : z = P.point u
    · have hp := e.plain u (vertex_mem.mp hi) (by rintro rfl; exact ha hu)
        (by rintro rfl; exact hw hu)
      rw [hu, hp]
      exact ⟨(P.stub u).base.2, (P.stub u).base.1.2⟩
    exact (P.stub u).between hn he.2 hz hu
  | inr edge =>
    obtain ⟨u, v, _, h, hp⟩ := hz
    exact (edge_inside h (open_closed hp)).2

/-- The only two rim contacts are the chosen feet. This already follows
from properness and the stub conditions before invoking genericity. -/
theorem stroke_rims (hc : Crossing (domain T hn he) (l.map Subtype.val))
    (ha : l.head? = some a) (hw : l.getLast? = some w) :
    P.stroke l ∩ {z | box z = lo T N ε} = {P.point a} ∧
    P.stroke l ∩ {z | box z = hi T N ε} = {P.point w} := by
  obtain ⟨a', w', e⟩ := P.ends hc
  obtain rfl := Option.some.inj (e.head.symm.trans ha)
  obtain rfl := Option.some.inj (e.last.symm.trans hw)
  have h₀ := ((P.stub a').enters e.enters).1
  have h₁ := ((P.stub w').exits e.exits).2.1
  have hlt : lo T N ε < hi T N ε := by unfold lo hi; linarith [T.dMax_pos, he.2]
  have mem (u : K) (hu : u ∈ l) : P.point u ∈ P.stroke l :=
    ⟨.inl u, vertex_mem.mpr hu, last_mem _ _⟩
  constructor
  · ext z
    refine ⟨fun ⟨hz, h⟩ => ?_, fun h => (Set.mem_singleton_iff.mp h).symm ▸
      ⟨mem a' (List.mem_of_mem_head? e.head), h₀⟩⟩
    change box z = lo T N ε at h
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact (P.between_feet e hz hne
      (fun eq => hlt.ne (h.symm.trans ((congrArg box eq).trans h₁)))).1.ne' h
  · ext z
    refine ⟨fun ⟨hz, h⟩ => ?_, fun h => (Set.mem_singleton_iff.mp h).symm ▸
      ⟨mem w' (List.mem_of_mem_getLast? e.last), h₁⟩⟩
    change box z = hi T N ε at h
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact (P.between_feet e hz
      (fun eq => hlt.ne' (h.symm.trans ((congrArg box eq).trans h₀))) hne).2.ne h

end Attachments

/-! ### The proper embedded arc and the remaining separation statement -/

/-- An arc in the upper half-plane going from the inner to the outer square.
The height is positive even at the two endpoints. -/
structure IsSlabArc (r R : ℝ) (f : unitInterval → ℂ) : Prop where
  continuous : Continuous f
  injective : Function.Injective f
  positive : ∀ t, 0 < (f t).im
  inner : box (f 0) = r
  outer : box (f 1) = R
  between : ∀ t ∈ Set.Ioo (0 : unitInterval) 1, r < box (f t) ∧ box (f t) < R

theorem IsSlabArc.isClosedEmbedding {r R : ℝ} {f : unitInterval → ℂ}
    (h : IsSlabArc r R f) : Topology.IsClosedEmbedding f :=
  h.continuous.isClosedEmbedding h.injective

theorem IsSlabArc.mem_interior {f : unitInterval → ℂ}
    (h : IsSlabArc (lo T N ε) (hi T N ε) f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : f t ∈ interior (slab T N ε) := by
  let U := {z : ℂ | 0 < z.im} ∩ ({z | lo T N ε < box z} ∩ {z | box z < hi T N ε})
  have hopen : IsOpen U := by
    have hbox : Continuous box := by unfold box; fun_prop
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const hbox).inter (isOpen_lt hbox continuous_const))
  have hsub : U ⊆ slab T N ε := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  exact interior_maximal hsub hopen ⟨h.positive t, h.between t ht⟩

namespace Attachments

variable (P : Attachments T hn he)
local notation "K" => Reroute.Domain.belt (domain T hn he)
variable {l : List (domain T hn he).belt}

/-- Prepend the inner foot and append the outer foot to the list of
vertex positions. No vertices are trimmed from the original crossing. -/
def knots (l : List K) (a w : K) : List ℂ :=
  P.point a :: (l.map (fun u => T.pos u.val) ++ [P.point w])

@[simp] theorem knots_length (a w : K) : (P.knots l a w).length = l.length + 2 := by
  simp [knots]

/-- The canonical piecewise linear interpolation traverses the whole
stroke exactly once, including the two boundary segments. -/
theorem stroke_plCurve (g : Generic T N ε) (hc : Crossing (domain T hn he) (l.map Subtype.val)) :
    ∃ a w : K, l.head? = some a ∧ l.getLast? = some w ∧
      let f : unitInterval → ℂ := fun t => plCurve (P.knots l a w) t
      f 0 = P.point a ∧ f 1 = P.point w ∧
      IsSlabArc (lo T N ε) (hi T N ε) f ∧ Set.range f = P.stroke l := by
  obtain ⟨a, w, e⟩ := P.ends hc
  have h := P.chain_arc g hc e
  let f : unitInterval → ℂ := fun t => plCurve (P.knots l a w) t
  have hlen : 2 ≤ (P.knots l a w).length := by rw [knots_length]; omega
  have h₀ : f 0 = P.point a := plCurve_zero _ hlen
  have h₁ : f 1 = P.point w := h.finish
  have hr : Set.range f = P.stroke l :=
    (Set.range_domRestrict (plCurve (P.knots l a w)) unitInterval).trans h.image
  have mem (t : unitInterval) : f t ∈ P.stroke l := hr ▸ Set.mem_range_self t
  have inj : Function.Injective f :=
    fun s t heq => Subtype.ext (h.inj s.property t.property heq)
  refine ⟨a, w, e.head, e.last, h₀, h₁, ⟨?_, inj, fun t => P.stroke_positive g (mem t),
    ?_, ?_, ?_⟩, hr⟩
  · exact continuousOn_iff_continuous_domRestrict.mp (plCurve_continuousOn _ hlen)
  · exact (congrArg box h₀).trans ((P.stub a).enters e.enters).1
  · exact (congrArg box h₁).trans ((P.stub w).exits e.exits).2.1
  · intro t ht
    exact P.between_feet e (mem t)
      (fun eq => ht.1.ne' (inj (eq.trans h₀.symm)))
      (fun eq => ht.2.ne (inj (eq.trans h₁.symm)))

/-- Every proper crossing supplies a proper embedded arc with exactly
the prescribed stroke as its range. -/
theorem stroke_arc (g : Generic T N ε) (l : List K)
    (hc : Crossing (domain T hn he) (l.map Subtype.val)) :
    ∃ f : unitInterval → ℂ, Continuous f ∧ Function.Injective f ∧
      Set.range f = P.stroke l ∧ (∀ t, 0 < (f t).im) ∧
      box (f 0) = lo T N ε ∧ box (f 1) = hi T N ε ∧
      ∀ t, t ≠ 0 → t ≠ 1 → lo T N ε < box (f t) ∧ box (f t) < hi T N ε := by
  obtain ⟨a, w, _, _, _, _, hf, hr⟩ := P.stroke_plCurve g hc
  exact ⟨_, hf.continuous, hf.injective, hr, hf.positive, hf.inner, hf.outer,
    fun t ht ht' => hf.between t ⟨lt_of_le_of_ne bot_le ht.symm, lt_of_le_of_ne le_top ht'⟩⟩

end Attachments

end

end PercolationRSW.ArmSweep.Square
