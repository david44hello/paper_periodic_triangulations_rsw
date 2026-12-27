-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RingArcPieces

@[expose] public section

/-!
# Simple arcs on the annulus subdivision

Interpolate from the inner foot through the list of vertex positions
to the outer foot. As in FlatPictureArc and SlabArc, prepend segments
one at a time. Disjointness of the cells ensures that the new segment
meets the remaining trace only at its first knot.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open ArmSweep.Flat.Strip (first_mem last_mem seg_cases open_closed collapsed)
open ArmSweep.Square (blend flip_segment)
open ArmSweep.Square.BulkSplit (ProperArc)
open PeriodicTriangulation

namespace Rims.Attachments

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

variable {T : PeriodicTriangulation} {r R : ℝ} {D : Rims T x r R}
  (P : D.Attachments) {a b w : Sites T x r R} {l : List (Sites T x r R)}
local notation "K" => Sites T x r R
local notation "G" => annulus T x r R

private def fromVertex (a b : K) (l : List K) : Set ℂ :=
  closedSeg (T.pos a.val) (T.pos b.val) ∪ P.stroke (b :: l)

private lemma stroke_cons (ha : (G).graph.Adj a b) :
    P.stroke (a :: b :: l) = closedSeg (P.point a) (T.pos a.val) ∪ P.fromVertex a b l := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [expand, List.mem_cons, List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact Or.inl (flip_segment hp.2)
    · rw [P.edge_eq ha] at hp
      exact Or.inr (Or.inl (open_closed hp))
    · exact Or.inr (Or.inr ⟨_, hi, hp⟩)
  · rintro (hp | hp | hp)
    · exact ⟨.inl a, vertex_mem.mpr (by simp), ha.2 (first_mem _ _), flip_segment hp⟩
    · rcases seg_cases hp with rfl | rfl | hp
      · exact ⟨.inl a, vertex_mem.mpr (by simp), ha.2 (first_mem _ _), first_mem _ _⟩
      · exact ⟨.inl b, vertex_mem.mpr (by simp), ha.2 (last_mem _ _), first_mem _ _⟩
      · exact ⟨.inr s(a,b), by rw [expand]; simp, (P.edge_eq ha).symm ▸ hp⟩
    · obtain ⟨i, hi, hp⟩ := hp
      exact ⟨i, by rw [expand]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi), hp⟩

private lemma stroke_plain (ha : (G).graph.Adj a b)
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

private lemma edge_meet (ha : (G).graph.Adj a b)
    (hne : a ∉ b :: l) (p : ℂ) (hp : p ∈ closedSeg (T.pos a.val) (T.pos b.val))
    (hz : p ∈ P.stroke (b :: l)) : p = T.pos b.val := by
  obtain ⟨h₁, h₂⟩ := P.misses hne hz
  rcases seg_cases hp with rfl | e | hp
  · exact (h₁ ⟨ha.2 (first_mem _ _),first_mem _ _⟩).elim
  · exact e
  · exact (h₂ b ((P.edge_eq ha).symm ▸ hp)).elim

private lemma stub_meet (ha : (G).graph.Adj a b)
    (hne : a ∉ b :: l) (p : ℂ) (hp : p ∈ closedSeg (P.point a) (T.pos a.val))
    (hz : p ∈ P.fromVertex a b l) : p = T.pos a.val := by
  have hs : p ∈ P.piece (.inl a) := ⟨ha.2 (first_mem _ _),flip_segment hp⟩
  rcases hz with hm | hm
  · rcases seg_cases hm with e | rfl | hm
    · exact e
    · exact ((P.misses hne (show T.pos b.val ∈ P.stroke (b :: l) from
        ⟨.inl b, vertex_mem.mpr (by simp), ha.2 (last_mem _ _), first_mem _ _⟩)).1 hs).elim
    · have he : p ∈ P.piece (.inr s(a,b)) := (P.edge_eq ha).symm ▸ hm
      exact (Sum.inl_ne_inr (P.disjoint hs he)).elim
  · exact ((P.misses hne hm).1 hs).elim

private def toFoot (l : List K) (w : K) : List ℂ :=
  l.map (fun a => T.pos a.val) ++ [P.point w]

/-- A terminal part of the walk, starting at its first vertex and ending
at the outer foot. No vertex of this suffix except the last carries a stub
of positive length. -/
private lemma suffix_arc (hw : T.pos w.val ∈ openBand x (low T r) (high T R))
    (ho : ‖P.point w - x‖ = D.b) (hs : (a :: l).Nodup)
    (hc : (a :: l).IsChain (G).graph.Adj)
    (hl : (a :: l).getLast? = some w)
    (plain : ∀ u ∈ a :: l, u ≠ w → P.point u = T.pos u.val) :
    ChainArc (T.pos a.val) (P.toFoot l w) (P.point w) (P.stroke (a :: l)) := by
  induction l generalizing a with
  | nil =>
    have eq : a = w := Option.some.inj hl
    subst a
    have hne : T.pos w.val ≠ P.point w := by
      intro h
      exact (D.vertex hw).2.ne ((congrArg (fun z => ‖z-x‖) h).trans ho)
    have him : P.stroke [w] = closedSeg (T.pos w.val) (P.point w) := by
      ext p
      simp only [stroke, Set.mem_ofPred_eq, expand, List.mem_singleton, exists_eq_left,
        P.vertex_eq hw]
    rw [him]
    exact ChainArc.segment hne
  | cons b l ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp hc
    rw [List.getLast?_cons_cons] at hl
    have haw : a ≠ w := by
      rintro rfl
      exact hn (List.mem_of_mem_getLast? hl)
    have h := ih hs hc hl (fun u hu => plain u (List.mem_cons_of_mem _ hu))
    rw [P.stroke_plain ha (plain a (by simp) haw)]
    exact h.prepend (T.pos_injective.ne ha.1.ne) (P.edge_meet ha hn)

private structure Ends (l : List K) (a w : K) : Prop where
  head : l.head? = some a
  last : l.getLast? = some w
  enters : ‖P.point a - x‖ = D.a
  exits : ‖P.point w - x‖ = D.b
  plain : ∀ u ∈ l, u ≠ a → u ≠ w → P.point u = T.pos u.val

private lemma ends (hp : Proper G l) :
    P.Ends l (l.head hp.nonempty) (l.getLast hp.nonempty) := by
  obtain ⟨_,_,⟨a,ha,he⟩,⟨w,hw,hf⟩,first,last⟩ := proper_iff.mp hp
  have h₀ := List.head?_eq_some_head hp.nonempty
  have h₁ := List.getLast?_eq_some_getLast hp.nonempty
  have hea := Option.some.inj (he.symm.trans h₀)
  have hfw := Option.some.inj (hf.symm.trans h₁)
  subst a w
  refine ⟨h₀,h₁,(P.stub (D.proper_vertices hp _ (List.head_mem hp.nonempty))).enters ha,
    (P.stub (D.proper_vertices hp _ (List.getLast_mem hp.nonempty))).exits hw,?_⟩
  intro u hu hua huw
  exact (P.stub (D.proper_vertices hp u hu)).plain
    (fun h => hua (Option.some.inj ((first u hu h).symm.trans h₀)))
    (fun h => huw (Option.some.inj ((last u hu h).symm.trans h₁)))

private lemma chain_arc (hp : Proper G l) (e : P.Ends l a w) :
    ChainArc (P.point a) (P.toFoot l w) (P.point w) (P.stroke l) := by
  have hw := D.proper_vertices hp w (List.mem_of_mem_getLast? e.last)
  have hne : P.point a ≠ T.pos a.val := by
    intro h
    have hi := D.proper_vertices hp a (List.mem_of_mem_head? e.head)
    exact (D.vertex hi).1.ne (e.enters.symm.trans (congrArg (fun z => ‖z-x‖) h))
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons u l =>
    have hu : u = a := Option.some.inj e.head
    subst u
    cases l with
    | nil =>
      have eq : a = w := Option.some.inj e.last
      subst w
      exact (D.ab.ne (e.enters.symm.trans e.exits)).elim
    | cons b l =>
      obtain ⟨ha,hs⟩ := List.nodup_cons.mp hp.simple
      obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp hp.chain
      have hl := e.last
      rw [List.getLast?_cons_cons] at hl
      have h := P.suffix_arc hw e.exits hs ht hl (fun u hu =>
        e.plain u (List.mem_cons_of_mem _ hu) (fun eq => ha (eq ▸ hu)))
      have h' : ChainArc (T.pos a.val) (P.toFoot (b :: l) w) (P.point w)
          (P.fromVertex a b l) :=
        h.prepend (T.pos_injective.ne hab.1.ne) (P.edge_meet hab ha)
      rw [P.stroke_cons hab]
      exact h'.prepend hne (P.stub_meet hab ha)

private lemma between_feet (e : P.Ends l a w) (hz : z ∈ P.stroke l)
    (ha : z ≠ P.point a) (hw : z ≠ P.point w) : z ∈ openBand x D.a D.b := by
  obtain ⟨i,hi,hz⟩ := hz
  cases i with
  | inl u =>
    obtain ⟨hu,hp⟩ := hz
    by_cases he : z = P.point u
    · have eq := e.plain u (vertex_mem.mp hi) (by rintro rfl; exact ha he)
        (by rintro rfl; exact hw he)
      rw [he,eq]
      exact D.vertex hu
    exact (P.stub hu).between _ hp he
  | inr edge =>
    obtain ⟨u,v,_,h,hp⟩ := hz
    exact D.edge h (open_closed hp)

/-- The parametrization uses every vertex of the original proper path. -/
theorem stroke_arc (hp : Proper G l) :
    ∃ f, ProperArc (fun z => ‖z‖) x D.a D.b f ∧ Set.range f = P.stroke l ∧
      f 0 = P.point (l.head hp.nonempty) ∧ f 1 = P.point (l.getLast hp.nonempty) := by
  let a := l.head hp.nonempty
  let w := l.getLast hp.nonempty
  have e : P.Ends l a w := P.ends hp
  have h := P.chain_arc hp e
  let knots := P.point a :: P.toFoot l w
  let f : unitInterval → ℂ := fun t => plCurve knots t
  have hlen : 2 ≤ knots.length := by simp [knots,toFoot]
  have h₀ : f 0 = P.point a := plCurve_zero _ hlen
  have h₁ : f 1 = P.point w := h.finish
  have hr : Set.range f = P.stroke l :=
    (Set.range_domRestrict (plCurve knots) unitInterval).trans h.image
  have inj : Function.Injective f :=
    fun s t heq => Subtype.ext (h.inj s.property t.property heq)
  refine ⟨f,⟨continuousOn_iff_continuous_domRestrict.mp (plCurve_continuousOn _ hlen),inj,
    ?_,?_,?_⟩,hr,h₀,h₁⟩
  · rw [h₀]; exact e.enters
  · rw [h₁]; exact e.exits
  · intro t ht ht'
    have mem : f t ∈ P.stroke l := hr ▸ Set.mem_range_self t
    exact P.between_feet e mem
      (fun eq => ht (inj (eq.trans h₀.symm))) (fun eq => ht' (inj (eq.trans h₁.symm)))

def picture : ArcPicture T x r R where
  a := D.a
  b := D.b
  a_mem := D.a_mem
  b_mem := D.b_mem
  a_pos := D.a_pos
  ab := D.ab
  point := P.point
  piece := P.piece
  vertex_eq := P.vertex_eq
  vertex_empty := P.vertex_empty
  edge_eq := P.edge_eq
  edge_empty := P.edge_empty
  inside := P.inside
  disjoint := P.disjoint
  connected := P.connected
  incident := P.incident
  active := P.active
  entry := P.entry
  exit := P.exit
  parametrize := P.stroke_arc

end Rims.Attachments

/-- A single picture for all the proper paths on this annulus. -/
theorem arcPicture {T : PeriodicTriangulation} {r R : ℝ} (x : ℂ)
    (hm : T.dMax ≤ r/128) (hR : 256*r ≤ R) : Nonempty (ArcPicture T x r R) := by
  obtain ⟨D⟩ := rims x hm hR
  obtain ⟨P⟩ := D.attachments
  exact ⟨P.picture⟩

namespace ArcPicture

variable {T : PeriodicTriangulation} {x : ℂ} {r R : ℝ} (P : ArcPicture T x r R)
  {l m : List (Sites T x r R)}

include P in
/-- Every original vertex on a proper path has a drawn cell. -/
theorem proper_vertices (hp : Proper (annulus T x r R) l) :
    ∀ u ∈ l, T.pos u.val ∈ openBand x (low T r) (high T R) := by
  intro u hu
  have h := P.active ⟨expand l,proper_expand.mpr hp⟩ (.inl u) (vertex_mem.mpr hu)
  by_contra hn
  rw [P.vertex_empty hn] at h
  exact Set.not_nonempty_empty h

theorem stroke_disjoint (h : List.Disjoint l m) : Disjoint (P.stroke l) (P.stroke m) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
  exact disjoint_expand h hi ((P.disjoint hj' hi') ▸ hj)

/-- On a subdivided candidate the range uses exactly the listed cells. -/
theorem board_arc {p} (hp : Proper (board (annulus T x r R)) p) :
    ∃ f, ProperArc (fun z => ‖z‖) x P.a P.b f ∧
      Set.range f = {z | ∃ i ∈ p, z ∈ P.piece i} ∧
      f 0 = P.point ((erase p).head (proper_erase hp).nonempty) ∧
      f 1 = P.point ((erase p).getLast (proper_erase hp).nonempty) := by
  simpa only [stroke,expand_erase hp] using P.arc (proper_erase hp)

end ArcPicture

end PercolationRSW.PairColor.Ring
