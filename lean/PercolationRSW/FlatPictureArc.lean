-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatPicturePieces

@[expose] public section

/-!
# Proper polygonal arcs in a flat strip

The proof follows the interpolation argument in SlabArc. At each step
the new open edge misses the entire remaining trace by planarity. The
only nonconstant vertex pieces are the initial and final stubs.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Reroute PeriodicTriangulation
open Square (blend flip_segment)
open Envelope.Subdivision (expand vertex_mem endpoint_mem)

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

variable {T : PeriodicTriangulation} {D : Strip T}

namespace Attachments

variable (P : Attachments D)
local notation "K" => D.live
variable {a b w : D.live} {l : List D.live}

private def fromVertex (a b : K) (l : List K) : Set ℂ :=
  closedSeg (T.pos a.val) (T.pos b.val) ∪ P.stroke (b :: l)

private lemma stroke_cons (ha : D.graph.Adj a.val b.val) :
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

private lemma stroke_plain (ha : D.graph.Adj a.val b.val)
    (heq : P.point a = T.pos a.val) :
    P.stroke (a :: b :: l) = P.fromVertex a b l := by
  rw [P.stroke_cons ha, heq]
  apply Set.union_eq_self_of_subset_left
  exact fun p hp => Or.inl ((collapsed hp).symm ▸ first_mem _ _)

/-- If the suffix omits a vertex, it misses both that vertex's stub and
every open edge incident to it. This uses equality of the subdivision sites
at any common point. -/
private lemma misses (hnot : a ∉ l) (hz : z ∈ P.stroke l) :
    z ∉ P.piece (.inl a) ∧ ∀ b : K, z ∉ P.piece (.inr s(a,b)) := by
  obtain ⟨i, hi, hp⟩ := hz
  constructor
  · intro h
    rw [P.disjoint hp h] at hi
    exact hnot (vertex_mem.mp hi)
  · intro b h
    rw [P.disjoint hp h] at hi
    exact hnot (endpoint_mem hi (Sym2.mem_iff.mpr (Or.inl rfl)))

private lemma edge_meet (ha : D.graph.Adj a.val b.val)
    (hne : a ∉ b :: l) (p : ℂ) (hp : p ∈ closedSeg (T.pos a.val) (T.pos b.val))
    (hz : p ∈ P.stroke (b :: l)) : p = T.pos b.val := by
  obtain ⟨h₁, h₂⟩ := P.misses hne hz
  rcases seg_cases hp with rfl | e | hp
  · exact (h₁ (first_mem _ _)).elim
  · exact e
  · exact (h₂ b ((P.edge_eq ha).symm ▸ hp)).elim

private lemma stub_meet (ha : D.graph.Adj a.val b.val)
    (hne : a ∉ b :: l) (p : ℂ) (hp : p ∈ closedSeg (P.point a) (T.pos a.val))
    (hz : p ∈ P.fromVertex a b l) : p = T.pos a.val := by
  have hs : p ∈ P.piece (.inl a) := flip_segment hp
  rcases hz with hm | hm
  · rcases seg_cases hm with e | rfl | hm
    · exact e
    · exact ((P.misses hne (show T.pos b.val ∈ P.stroke (b :: l) from
        ⟨.inl b, vertex_mem.mpr (by simp), first_mem _ _⟩)).1 hs).elim
    · have he : p ∈ P.piece (.inr s(a,b)) := (P.edge_eq ha).symm ▸ hm
      exact (Sum.inl_ne_inr (P.disjoint hs he)).elim
  · exact ((P.misses hne hm).1 hs).elim

private def toFoot (l : List K) (w : K) : List ℂ :=
  l.map (fun a => T.pos a.val) ++ [P.point w]

/-- A terminal part of the walk, starting at its first vertex and ending
at the outer foot. No vertex of this suffix except the last carries a stub
of positive length. -/
private lemma suffix_arc (ho : w.val ∈ D.exitSites)
    (hs : (a :: l).Nodup)
    (hc : (a :: l).IsChain (fun u v : K => D.graph.Adj u.val v.val))
    (hl : (a :: l).getLast? = some w)
    (plain : ∀ u ∈ a :: l, u ≠ w → P.point u = T.pos u.val) :
    ChainArc (T.pos a.val) (P.toFoot l w) (P.point w) (P.stroke (a :: l)) := by
  induction l generalizing a with
  | nil =>
    have eq : a = w := Option.some.inj hl
    subst a
    have hne : T.pos w.val ≠ P.point w := by
      intro h
      exact (P.stub w).base.2.1.ne ((congrArg Complex.re h).trans ((P.stub w).exits ho))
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
    exact h.prepend (T.pos_injective.ne ha.ne) (P.edge_meet ha hn)

private structure Ends (l : List K) (a w : K) : Prop where
  head : l.head? = some a
  last : l.getLast? = some w
  enters : a.val ∈ D.entry
  exits : w.val ∈ D.exitSites
  plain : ∀ u ∈ l, u ≠ a → u ≠ w → P.point u = T.pos u.val

private lemma ends (hc : Crossing D.domain (l.map Subtype.val)) :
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

private lemma chain_arc
    (hc : Crossing D.domain (l.map Subtype.val)) (e : P.Ends l a w) :
    ChainArc (P.point a) (P.toFoot l w) (P.point w) (P.stroke l) := by
  have hp := Envelope.Belt.proper_map.mp (Envelope.Belt.crossing_iff.mp hc).1
  have hne : P.point a ≠ T.pos a.val := by
    intro h
    exact (P.stub a).base.1.ne (((P.stub a).enters e.enters).symm.trans (congrArg Complex.re h))
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons u l =>
    have hu : u = a := Option.some.inj e.head
    subst u
    cases l with
    | nil =>
      have eq : a = w := Option.some.inj e.last
      exact (Set.disjoint_left.mp D.domain.separate e.enters (eq.symm ▸ e.exits)).elim
    | cons b l =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp hp.simple
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hp.chain
      have edge : D.graph.Adj a.val b.val := hab
      have hl := e.last
      rw [List.getLast?_cons_cons] at hl
      have h := P.suffix_arc e.exits hs ht hl (fun u hu =>
        e.plain u (List.mem_cons_of_mem _ hu) (fun eq => ha (eq ▸ hu)))
      have h' : ChainArc (T.pos a.val) (P.toFoot (b :: l) w) (P.point w)
          (P.fromVertex a b l) :=
        h.prepend (T.pos_injective.ne edge.ne) (P.edge_meet edge ha)
      rw [P.stroke_cons edge]
      exact h'.prepend hne (P.stub_meet edge ha)

theorem stroke_wall (hz : z ∈ P.stroke l) : D.wall z := by
  obtain ⟨i, _, hz⟩ := hz
  cases i with
  | inl u =>
    exact wall_seg (P.stub u).base.2.2 (P.stub u).wall hz
  | inr e =>
    obtain ⟨u, v, _, ha, hp⟩ := hz
    exact (edge_inside ha (open_closed hp)).1

private lemma between_feet (e : P.Ends l a w) (hz : z ∈ P.stroke l)
    (ha : z ≠ P.point a) (hw : z ≠ P.point w) :
    D.a < z.re ∧ z.re < D.b := by
  obtain ⟨i, hi, hz⟩ := hz
  cases i with
  | inl u =>
    by_cases hu : z = P.point u
    · have hp := e.plain u (vertex_mem.mp hi) (by rintro rfl; exact ha hu)
        (by rintro rfl; exact hw hu)
      rw [hu, hp]
      exact ⟨(P.stub u).base.1, (P.stub u).base.2.1⟩
    exact (P.stub u).between hz hu
  | inr edge =>
    obtain ⟨u, v, _, h, hp⟩ := hz
    exact (edge_inside h (open_closed hp)).2

/-- The only point of the stroke on the right boundary is the chosen
contact of its last vertex. -/
theorem stroke_exit (hc : Crossing D.domain (l.map Subtype.val))
    (hw : (l.map Subtype.val).getLast? = some w.val)
    (hz : z ∈ P.stroke l) (hb : z.re = D.b) : z = P.point w := by
  obtain ⟨a,w',e⟩ := P.ends hc
  rw [List.getLast?_map,e.last] at hw
  have eq : w' = w := Subtype.ext (Option.some.inj hw)
  subst w'
  have ha : z ≠ P.point a := by
    intro he
    exact D.ab.ne (((P.stub a).enters e.enters).symm.trans ((congrArg Complex.re he.symm).trans hb))
  by_contra hne
  exact (P.between_feet e hz ha hne).2.ne hb

/-- Prepend the inner foot and append the outer foot to the list of
vertex positions. No vertices are trimmed from the original crossing. -/
def knots (l : List K) (a w : K) : List ℂ :=
  P.point a :: (l.map (fun u => T.pos u.val) ++ [P.point w])

@[simp] theorem knots_length (a w : K) : (P.knots l a w).length = l.length + 2 := by
  simp [knots]

/-- A simple parametrization with strict inequalities away from the
two end parameters. -/
theorem stroke_arc (hc : Crossing D.domain (l.map Subtype.val)) :
    ∃ f : unitInterval → ℂ, Continuous f ∧ Function.Injective f ∧
      Set.range f = P.stroke l ∧ (∀ t, D.wall (f t)) ∧
      (f 0).re = D.a ∧ (f 1).re = D.b ∧
      ∀ t, t ≠ 0 → t ≠ 1 → D.a < (f t).re ∧ (f t).re < D.b := by
  obtain ⟨a, w, e⟩ := P.ends hc
  have h := P.chain_arc hc e
  let f : unitInterval → ℂ := fun t => plCurve (P.knots l a w) t
  have hlen : 2 ≤ (P.knots l a w).length := by rw [knots_length]; omega
  have h₀ : f 0 = P.point a := plCurve_zero _ hlen
  have h₁ : f 1 = P.point w := h.finish
  have hr : Set.range f = P.stroke l :=
    (Set.range_domRestrict (plCurve (P.knots l a w)) unitInterval).trans h.image
  have mem (t : unitInterval) : f t ∈ P.stroke l := hr ▸ Set.mem_range_self t
  have inj : Function.Injective f :=
    fun s t heq => Subtype.ext (h.inj s.property t.property heq)
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mp (plCurve_continuousOn _ hlen),
    inj,hr,fun t => P.stroke_wall (mem t),?_,?_,?_⟩
  · exact (congrArg Complex.re h₀).trans ((P.stub a).enters e.enters)
  · exact (congrArg Complex.re h₁).trans ((P.stub w).exits e.exits)
  · intro t ht ht'
    exact P.between_feet e (mem t)
      (fun eq => ht (inj (eq.trans h₀.symm)))
      (fun eq => ht' (inj (eq.trans h₁.symm)))

end Attachments

end PercolationRSW.ArmSweep.Flat.Strip
