-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepTrial
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Step 5b: backward rerouting of full arms

The ambient graph and the buffered graph use the same vertex type. The latter
can omit edges even between buffered vertices (e.g. a corner-clipping edge).
The right-side rules concern the uncoloured drawing. We construct competitors
as *lists*, including when the first contact is with a rerouted arm.
-/

namespace PercolationRSW.ArmSweep.Reroute

variable {V : Type} {n t m : ℕ}

/-- The last condition allows tracing a full arm backwards in the buffered
graph until an inner boundary vertex is reached. -/
structure Domain (V : Type) where
  G : SimpleGraph V
  H : SimpleGraph V
  region : Set V
  belt : Set V
  entry : Set V
  outer : Set V
  sub : H ≤ G
  inside : belt ⊆ region
  entry_mem : entry ⊆ belt
  outer_mem : outer ⊆ belt
  separate : Disjoint entry outer
  back : ∀ {x y}, x ∈ region → G.Adj x y → y ∈ belt → y ∉ entry →
    H.Adj x y ∧ x ∈ belt

variable {D : Domain V} {F : Family V n} {ω : V → Bool}
  {a x y z : V} {b : Bool} {p q r l : List V}

/-- A simple proper crossing of the buffered graph. -/
structure Crossing (D : Domain V) (l : List V) : Prop where
  simple : l.Nodup
  walk : IsVertexWalk D.H l
  inside : ∀ v ∈ l, v ∈ D.belt
  start : ∃ v ∈ D.entry, l.head? = some v
  finish : ∃ v ∈ D.outer, l.getLast? = some v
  first : ∀ v ∈ l, v ∈ D.entry → l.head? = some v
  last : ∀ v ∈ l, v ∈ D.outer → l.getLast? = some v

/-- Trimmed at the first outer visit. The inner start lies outside the
buffered region, and is retained exactly when rerouting. -/
structure Full (D : Domain V) (a : V) (l : List V) : Prop where
  simple : l.Nodup
  walk : IsVertexWalk D.G l
  inside : ∀ v ∈ l, v ∈ D.region
  start : l.head? = some a
  outside : a ∉ D.belt
  finish : ∃ v ∈ D.outer, l.getLast? = some v
  last : ∀ v ∈ l, v ∈ D.outer → l.getLast? = some v

/-- A full arm with specified start and prescribed colour. -/
structure Arm (D : Domain V) (ω : V → Bool) (a : V) (b : Bool) (l : List V) : Prop
    extends Full D a l where
  color : ∀ v ∈ l, ω v = b

private theorem chain {G : SimpleGraph V} :
    IsVertexWalk G l ↔ l.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  rfl

private theorem head_cut : (p ++ x :: q).head? = (p ++ [x]).head? := by
  cases p <;> rfl

private theorem last_cut : (p ++ x :: q).getLast? = (x :: q).getLast? := by
  rw [List.getLast?_append]
  cases h : (x :: q).getLast? with
  | some => rfl
  | none => simp at h

private theorem head_mem (h : l.head? = some a) : a ∈ l :=
  List.mem_of_mem_head? h

private theorem last_mem (h : l.getLast? = some a) : a ∈ l :=
  List.mem_of_mem_getLast? h

theorem Full.length (h : Full D a l) : 2 ≤ l.length := by
  obtain ⟨z, hz, he⟩ := h.finish
  have hn : z ≠ a := fun eq => h.outside (eq ▸ D.outer_mem hz)
  cases l with
  | nil => contradiction
  | cons v l =>
    have hv : v = a := Option.some.inj h.start
    cases l with
    | nil => exact (hn ((Option.some.inj he).symm.trans hv)).elim
    | cons => simp

/-- The allowed full graph may itself be a region subgraph. -/
theorem Full.walk_of_le {G : SimpleGraph V} (h : Full D a l) (hG : D.G ≤ G) :
    IsVertexWalk G l := fun i hi => hG (h.walk i hi)

private theorem before_last (hs : (p ++ x :: q).Nodup)
    (he : ∀ v ∈ p ++ x :: q, v ∈ D.outer → (p ++ x :: q).getLast? = some v) :
    ∀ v ∈ p, v ∉ D.outer := by
  intro v hv ho
  have h := he v (List.mem_append_left _ hv) ho
  rw [last_cut] at h
  exact hs.disjoint hv (last_mem h)

private theorem after_head (hs : (p ++ x :: q).Nodup)
    (he : ∀ v ∈ p ++ x :: q, v ∈ D.entry → (p ++ x :: q).head? = some v) :
    ∀ v ∈ q, v ∉ D.entry := by
  intro v hv hi
  have h := he v (List.mem_append_right _ (List.mem_cons_of_mem _ hv)) hi
  rw [head_cut] at h
  have hs' : ((p ++ [x]) ++ q).Nodup := by simpa using hs
  exact hs'.disjoint (head_mem h) hv

/-- A buffered path from an entry, up to a distinguished vertex. -/
private structure Stem (D : Domain V) (p : List V) (x : V) : Prop where
  simple : (p ++ [x]).Nodup
  edges : (p ++ [x]).IsChain D.H.Adj
  inside : ∀ v ∈ p ++ [x], v ∈ D.belt
  start : ∃ v ∈ D.entry, (p ++ [x]).head? = some v
  first : ∀ v ∈ p ++ [x], v ∈ D.entry → (p ++ [x]).head? = some v
  clear : ∀ v ∈ p, v ∉ D.outer

private theorem Crossing.stem (h : Crossing D (p ++ x :: q)) : Stem D p x := by
  have hs : (p ++ [x]) <+: p ++ x :: q := ⟨q, by simp⟩
  refine ⟨h.simple.sublist hs.sublist, (chain.mp h.walk).prefix hs,
    fun v hv => h.inside v (hs.subset hv), ?_, ?_, before_last h.simple h.last⟩
  · rw [← head_cut (q := q)]
    exact h.start
  · intro v hv hi
    rw [← head_cut (q := q)]
    exact h.first _ (hs.subset hv) hi

private theorem Stem.step (h : Stem D p x) (e : D.H.Adj x y)
    (hy : y ∈ D.belt) (hi : y ∉ D.entry) (hn : y ∉ p ++ [x]) (ho : x ∉ D.outer) :
    Stem D (p ++ [x]) y := by
  have hh : ((p ++ [x]) ++ [y]).head? = (p ++ [x]).head? := by
    simp only [List.append_assoc, List.singleton_append]
    exact head_cut
  refine ⟨h.simple.append (by simp) ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hv'
    exact hn ((List.mem_singleton.mp hv') ▸ hv)
  · rw [List.append_assoc, List.singleton_append, List.isChain_split]
    exact ⟨h.edges, List.isChain_pair.mpr e⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.inside v hv
    · exact (List.mem_singleton.mp hv).symm ▸ hy
  · rw [hh]
    exact h.start
  · intro v hv he
    rw [hh]
    rcases List.mem_append.mp hv with hv | hv
    · exact h.first v hv he
    · exact (hi ((List.mem_singleton.mp hv) ▸ he)).elim
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.clear v hv
    · exact (List.mem_singleton.mp hv).symm ▸ ho

private theorem Stem.complete (h : Stem D p x) (ho : x ∈ D.outer) :
    Crossing D (p ++ [x]) := by
  refine ⟨h.simple, chain.mpr h.edges, h.inside, h.start, ⟨x, ho, by simp⟩, h.first, ?_⟩
  intro v hv hv'
  rcases List.mem_append.mp hv with hv | hv
  · exact (h.clear v hv hv').elim
  · simp [List.mem_singleton.mp hv]

/-! ## Backward tracing and proper right bypasses -/

/-- Follow the given path backwards within R. Stop either at the inner
boundary or at an available earlier portion C of the chosen crossing.
The conclusion records exactly which old vertices might have been used. -/
private theorem trace {R C : Set V} {W : V → V → Prop}
    (hb : R ⊆ D.belt) (hd : Disjoint R C) (extend : ∀ u v, D.H.Adj u v → v ∈ R → W u v)
    (side : ∀ u ∈ p, u ∈ D.belt → ∀ v ∈ R, D.H.Adj u v → u ∈ R ∨ u ∈ C)
    (feed : ∀ u ∈ p, u ∈ C → ∃ s, Stem D s u ∧ (s ++ [u]).IsChain W ∧ ∀ v ∈ s, v ∈ C)
    (hs : (p ++ [y]).Nodup) (hw : (p ++ [y]).IsChain D.G.Adj)
    (hi : ∀ v ∈ p, v ∈ D.region) (ho : ∀ v ∈ p, v ∉ D.outer)
    (ha : (p ++ [y]).head? = some a) (hout : a ∉ D.belt) (hy : y ∈ R) :
    ∃ s, Stem D s y ∧ (s ++ [y]).IsChain W ∧ (C = ∅ → s <:+ p) ∧
      ∀ v ∈ s, (v ∈ p ∧ v ∈ R) ∨ v ∈ C := by
  induction p using List.reverseRecOn generalizing y with
  | nil =>
    have heq : y = a := Option.some.inj ha
    exact (hout (heq ▸ hb hy)).elim
  | append_singleton p x ih =>
    by_cases he : y ∈ D.entry
    · refine ⟨[], ⟨by simp, .singleton _, ?_, ⟨y, he, rfl⟩, ?_, by simp⟩, .singleton _, by simp⟩
      · simpa using hb hy
      · simp
    have hx : x ∈ p ++ [x] := List.mem_concat_self
    have ext : ∀ v ∈ p, v ∈ p ++ [x] := fun _ hv => List.mem_append_left _ hv
    rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at hw
    rw [List.append_assoc, List.singleton_append, head_cut] at ha
    obtain ⟨e, hxb⟩ := D.back (hi x hx) hw.2.1 (hb hy) he
    have prev : ∃ s, Stem D s x ∧ (s ++ [x]).IsChain W ∧
        (C = ∅ → s <:+ p) ∧
        ∀ v ∈ s ++ [x], (v ∈ p ++ [x] ∧ v ∈ R) ∨ v ∈ C := by
      rcases side x hx hxb y hy e with hr | hc
      · obtain ⟨s, hstem, hW, hsuf, hsub⟩ := ih (fun u hu => side u (ext u hu))
          (fun u hu => feed u (ext u hu)) hs.of_append_left hw.1
          (fun u hu => hi u (ext u hu)) (fun u hu => ho u (ext u hu)) ha hr
        refine ⟨s, hstem, hW, hsuf, ?_⟩
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact (hsub v hv).imp_left fun h => ⟨ext v h.1, h.2⟩
        · obtain rfl := List.mem_singleton.mp hv
          exact .inl ⟨hx, hr⟩
      · obtain ⟨s, hstem, hW, hsub⟩ := feed x hx hc
        refine ⟨s, hstem, hW, fun he => False.elim (by simp [he] at hc), ?_⟩
        intro v hv
        right
        rcases List.mem_append.mp hv with hv | hv
        · exact hsub v hv
        · exact (List.mem_singleton.mp hv).symm ▸ hc
    obtain ⟨s, hstem, hW, hsuf, hsub⟩ := prev
    have hext : ((s ++ [x]) ++ [y]).IsChain W := by
      rw [List.append_assoc, List.singleton_append, List.isChain_split]
      exact ⟨hW, List.isChain_pair.mpr (extend x y e hy)⟩
    refine ⟨s ++ [x], hstem.step e (hb hy) he ?_ (ho x hx), hext, ?_, hsub⟩
    · intro h
      rcases hsub y h with h | h
      · exact hs.disjoint h.1 (by simp)
      · exact Set.disjoint_left.mp hd hy h
    · intro he
      obtain ⟨q, hq⟩ := hsuf he
      exact ⟨q, by rw [← List.append_assoc, hq]⟩

private theorem Stem.join (h : Stem D p y) (hc : Crossing D (l ++ x :: r))
    (e : D.H.Adj y x) (ho : y ∉ D.outer) (he : x ∉ D.entry)
    (hd : (p ++ [y]).Disjoint (x :: r)) :
    Crossing D ((p ++ [y]) ++ x :: r) := by
  have hx : x ∈ l ++ x :: r := by simp
  have hs := h.step e (hc.inside _ hx) he (fun hm => hd hm (by simp)) ho
  have hh : ((p ++ [y]) ++ x :: r).head? = (p ++ [y]).head? := by
    simp only [List.append_assoc, List.singleton_append]
    exact head_cut
  refine ⟨h.simple.append hc.simple.of_append_right hd, chain.mpr
    (List.isChain_split.mpr ⟨hs.edges, (chain.mp hc.walk).right_of_append⟩), ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (h.inside v)
      (fun hv => hc.inside _ (List.mem_append_right _ hv))
  · rw [hh]
    exact h.start
  · rw [last_cut, ← last_cut (p := l)]
    exact hc.finish
  · intro v hv hi
    rw [hh]
    rcases List.mem_append.mp hv with hv | hv
    · exact h.first v hv hi
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (he hi).elim
    · exact (after_head hc.simple hc.first _ hv hi).elim
  · intro v hv hv'
    rw [last_cut, ← last_cut (p := l)]
    rcases List.mem_append.mp hv with hv | hv
    · exact (hs.clear _ hv hv').elim
    · exact hc.last v (List.mem_append_right _ hv) hv'

/-- An edge must touch the strict right side or follow the old path.
In particular a chord between two old vertices need not be admissible. -/
def RightEdge (R : Set V) (l : List V) (u v : V) : Prop :=
  u ∈ R ∨ v ∈ R ∨ [u, v] <:+: l

private theorem along (R : Set V) (l : List V) : l.IsChain (RightEdge R l) :=
  (List.isChain_isInfix l).imp fun _ _ h => .inr (.inr h)

/-- Uncoloured assumptions on the catalogue. Right of a crossing there
are no edges to its left. Priority refines the order on proper crossings
which use only the given path and its right side, with some strict gain. -/
structure Drawing (D : Domain V) (F : Family V n) where
  right : Fin n → Set V
  proper : ∀ i, Crossing D (F.path i)
  tip : ∀ i, (F.path i).getLast? = some (F.tip i)
  complete : ∀ l, Crossing D l → ∃ i, F.path i = l
  buffered : ∀ i, right i ⊆ D.belt
  off : ∀ i, ∀ v ∈ right i, v ∉ F.path i
  barrier : ∀ i, ∀ {u v}, D.H.Adj u v → v ∈ right i → u ∈ right i ∨ u ∈ F.path i
  priority : ∀ i k, (F.path k).IsChain (RightEdge (right i) (F.path i)) →
    (∃ v ∈ F.path k, v ∈ right i) → k < i
  /-- A single edge with open interior strictly on the right is also
  possible. It gains no new vertex. -/
  chord : Fin n → V → V → Prop
  shortcut : ∀ {i k p s r y x}, F.path i = p ++ y :: (s ++ x :: r) →
    chord i y x → F.path k = p ++ y :: x :: r → k < i

variable {i : Fin n} {B : Set V}

private theorem Drawing.follow (A : Drawing D F) (hmono : F.Monochrome ω i)
    (hcut : F.path i = q ++ r) (hd : p.Disjoint r)
    (hs : (p ++ [y]).Nodup) (hw : (p ++ [y]).IsChain D.G.Adj)
    (hi : ∀ v ∈ p, v ∈ D.region) (ho : ∀ v ∈ p, v ∉ D.outer)
    (ha : (p ++ [y]).head? = some a) (hout : a ∉ D.belt)
    (hcol : ∀ v ∈ p, ω v = b) (hy : y ∈ A.right i) :
    ∃ s, Stem D s y ∧ (s ++ [y]).IsChain (RightEdge (A.right i) (F.path i)) ∧
      ∀ v ∈ s, ((v ∈ p ∧ v ∈ A.right i) ∨ v ∈ q) ∧ ω v = b := by
  let C := {v | v ∈ q ∧ ω v = b}
  have sub : ∀ v ∈ q, v ∈ F.path i := fun v hv => hcut.symm ▸ List.mem_append_left r hv
  have hdis : Disjoint (A.right i) C :=
    Set.disjoint_left.mpr fun v hv hc => A.off i v hv (sub v hc.1)
  have side : ∀ u ∈ p, u ∈ D.belt → ∀ v ∈ A.right i, D.H.Adj u v → u ∈ A.right i ∨ u ∈ C := by
    intro u hu _ v hv e
    rcases A.barrier i e hv with h | h
    · exact .inl h
    rw [hcut] at h
    exact .inr ⟨(List.mem_append.mp h).resolve_right (hd hu), hcol u hu⟩
  have feed : ∀ u ∈ p, u ∈ C → ∃ s, Stem D s u ∧
      (s ++ [u]).IsChain (RightEdge (A.right i) (F.path i)) ∧ ∀ v ∈ s, v ∈ C := by
    intro u _ hu
    obtain ⟨s, t, he⟩ := List.append_of_mem hu.1
    have hc := A.proper i
    rw [hcut, he, List.append_assoc, List.cons_append] at hc
    have hw := along (A.right i) (F.path i)
    rw [hcut, he, List.append_assoc, List.cons_append] at hw
    refine ⟨s, hc.stem, ?_, ?_⟩
    · rw [hcut, he, List.append_assoc, List.cons_append]
      exact (List.isChain_split.mp hw).1
    intro v hv
    have hq : v ∈ q := he.symm ▸ List.mem_append_left _ hv
    exact ⟨hq, (hmono v (sub v hq)).trans ((hmono u (sub u hu.1)).symm.trans hu.2)⟩
  obtain ⟨s, hstem, hW, _, hsub⟩ :=
    trace (A.buffered i) hdis (fun _ _ _ hv => .inr (.inl hv)) side feed hs hw hi ho ha hout hy
  refine ⟨s, hstem, hW, ?_⟩
  intro v hv
  rcases hsub v hv with h | h
  · exact ⟨.inl h, hcol _ h.1⟩
  · exact ⟨.inr h.1, h.2⟩

private theorem Drawing.contradict (A : Drawing D F) (h : F.First ω B i)
    (hc : Crossing D l) (hcol : ∀ v ∈ l, ω v = b) (hav : ∀ v ∈ l, v ∉ B)
    (hsub : l.IsChain (RightEdge (A.right i) (F.path i)))
    (hgain : ∃ v ∈ l, v ∈ A.right i) : False := by
  obtain ⟨k, rfl⟩ := A.complete l hc
  have hm : F.Monochrome ω k :=
    fun v hv => (hcol v hv).trans (hcol _ (F.onPath k)).symm
  exact (A.priority i k hsub hgain).not_ge (h.2.2 k hm hav)

/-- The actual terminal leg of a full arm, trimmed at the last entry.
In particular an earlier excursion outside the buffered graph is harmless. -/
theorem Full.final_leg (h : Full D a l) : ∃ q, q <:+ l ∧ Crossing D q := by
  obtain ⟨y, hy, hend⟩ := h.finish
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hend
  obtain ⟨s, hstem, _, hsuf, _⟩ :=
    trace (R := D.belt) (C := ∅) (W := D.H.Adj)
      (Set.Subset.refl _) (by simp) (fun _ _ e _ => e)
      (fun _ _ hu _ _ _ => Or.inl hu)
      (by simp) h.simple (chain.mp h.walk)
      (fun v hv => h.inside v (List.mem_append_left _ hv))
      (before_last h.simple h.last) h.start h.outside (D.outer_mem hy)
  obtain ⟨q, hq⟩ := hsuf rfl
  exact ⟨s ++ [y], ⟨q, by rw [← List.append_assoc, hq]⟩, hstem.complete hy⟩

/-- Maximality forces a hit along the full arm, even if only its last
leg is a candidate. -/
theorem Drawing.maximal_hit (A : Drawing D F)
    (halt : ∀ k, F.Monochrome ω k → ¬ F.Avoids B k) (h : Arm D ω a b l) :
    ∃ v ∈ l, v ∈ B := by
  obtain ⟨q, hq, hc⟩ := h.toFull.final_leg
  obtain ⟨k, rfl⟩ := A.complete q hc
  have sub : ∀ v ∈ F.path k, v ∈ l := fun _ hv => hq.subset hv
  by_contra! hno
  exact halt k (fun v hv => (h.color v (sub v hv)).trans
    (h.color _ (sub _ (F.onPath k))).symm) (fun v hv => hno v (sub v hv))

/-- No contact with the next rerouted arm. Even if the final leg touched
the chosen crossing before ending to its right, the last such touch gives
a proper competitor, using an old initial segment when necessary. -/
theorem Drawing.right_finish_hit (A : Drawing D F) (hfirst : F.First ω B i)
    (h : Arm D ω a b l) (hend : l.getLast? = some y) (hy : y ∈ A.right i) :
    ∃ v ∈ l, v ∈ B := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hend
  obtain ⟨z, hz, hz'⟩ := h.finish
  have ho : y ∈ D.outer := (Option.some.inj (hz'.symm.trans hend)) ▸ hz
  obtain ⟨s, hstem, hW, hsub⟩ :=
    A.follow hfirst.1 (List.append_nil (F.path i)).symm (by simp)
      h.simple (chain.mp h.walk) (fun v hv => h.inside _ (List.mem_append_left _ hv))
      (before_last h.simple h.last) h.start h.outside
      (fun v hv => h.color _ (List.mem_append_left _ hv)) hy
  by_contra! hno
  refine A.contradict (b := b) hfirst (hstem.complete ho) ?_ ?_ hW
    ⟨y, List.mem_concat_self, hy⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (hsub v hv).2
    · exact h.color _ (List.mem_append_right _ hv)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (hsub v hv).1.elim (fun hv => hno _ (List.mem_append_left _ hv.1))
        (hfirst.2.1 v)
    · exact hno v (List.mem_append_right _ hv)

/-- Contact with the terminal arc at a non-entry vertex x, arriving from
a right neighbour y. If there were no earlier hit, trace backwards to an
entry or an earlier point of the chosen path and append its suffix at x.
The appended vertices have the right colour because both paths contain x. -/
theorem Drawing.right_contact_hit (A : Drawing D F) (hfirst : F.First ω B i)
    (h : Arm D ω a b ((p ++ [y]) ++ x :: l)) (hcut : F.path i = q ++ x :: r)
    (hd : (p ++ [y]).Disjoint (x :: r)) (hx : x ∉ D.entry) (hy : y ∈ A.right i) :
    ∃ v ∈ p ++ [y], v ∈ B := by
  have hc := A.proper i
  rw [hcut] at hc
  have sub : ∀ v ∈ p ++ [y], v ∈ (p ++ [y]) ++ x :: l :=
    fun _ hv => List.mem_append_left _ hv
  have tail : ∀ v ∈ x :: r, v ∈ F.path i := by
    rw [hcut]
    exact fun _ hv => List.mem_append_right _ hv
  have hpre : ∀ v ∈ p, v ∈ p ++ [y] := fun _ hv => List.mem_append_left _ hv
  have hclear := before_last h.simple h.last
  have hw := chain.mp h.walk
  have ha := h.start
  rw [List.append_assoc, List.singleton_append, head_cut] at ha
  obtain ⟨s, hstem, hW, hsub⟩ := A.follow hfirst.1 hcut
    (fun _ hv => hd (hpre _ hv)) h.simple.of_append_left hw.left_of_append
    (fun v hv => h.inside _ (sub _ (hpre _ hv))) (fun v hv => hclear _ (hpre _ hv))
    ha h.outside (fun v hv => h.color _ (sub _ (hpre _ hv))) hy
  rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at hw
  have e := (D.back (h.inside y (sub y List.mem_concat_self)) hw.2.1
    (hc.inside x (by simp)) hx).1
  have closed : ∀ v ∈ s ++ [y], v ∈ p ++ [y] ∨ v ∈ q := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (hsub v hv).1.imp_left fun hp => hpre _ hp.1
    · exact .inl (List.mem_append_right _ hv)
  have hj := hstem.join hc e (hclear y List.mem_concat_self) hx
    (fun v hv => (closed v hv).elim (fun hp => hd hp) (fun hq => hc.simple.disjoint hq))
  have along' : (x :: r).IsChain (RightEdge (A.right i) (F.path i)) :=
    (along (A.right i) (F.path i)).suffix ⟨q, hcut.symm⟩
  have hsame := (hfirst.1 x (tail x (by simp))).symm.trans (h.color x (by simp))
  by_contra! hno
  refine A.contradict (b := b) hfirst hj ?_ ?_ ?_
    ⟨y, List.mem_append_left _ List.mem_concat_self, hy⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact (hsub v hv).2
      · exact h.color v (sub _ (List.mem_append_right _ hv))
    · exact (hfirst.1 _ (tail v hv)).trans hsame
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases closed v hv with hp | hq
      · exact hno v hp
      · exact hfirst.2.1 v (by rw [hcut]; exact List.mem_append_left _ hq)
    · exact hfirst.2.1 v (tail _ hv)
  · rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
    exact ⟨hW, .inl hy, along'⟩

/-- A one-edge bypass is possible in a triangulation. It would already
have shortened the selected crossing, preserving properness. -/
theorem Drawing.no_chord (A : Drawing D F) (hfirst : F.First ω B i)
    (hcut : F.path i = p ++ y :: (q ++ x :: r)) (he : D.H.Adj y x)
    (hy : y ∉ D.outer) (hx : x ∉ D.entry) (hch : A.chord i y x) : False := by
  have hc := A.proper i
  rw [hcut] at hc
  have hs := hc.stem
  have hc' : Crossing D (((p ++ [y]) ++ q) ++ x :: r) := by simpa using hc
  have hdis : (p ++ [y]).Disjoint (x :: r) :=
    fun _ hv => hc'.simple.disjoint (List.mem_append_left _ hv)
  have hj := hs.join hc' he hy hx hdis
  obtain ⟨k, hk⟩ := A.complete _ hj
  rw [List.append_assoc, List.singleton_append] at hk
  have sub : ∀ v ∈ F.path k, v ∈ F.path i := by
    rw [hk, hcut]
    simp only [List.mem_append, List.mem_cons]
    tauto
  have hm : F.Monochrome ω k := fun v hv =>
    (hfirst.1 v (sub v hv)).trans (hfirst.1 _ (sub _ (F.onPath k))).symm
  exact (A.shortcut hcut hch hk).not_ge
    (hfirst.2.2 k hm fun v hv => hfirst.2.1 v (sub _ hv))

/-! ## Full crosscuts and first contacts -/

/-- Planar placement of the allowed full paths. `startSide` is the inner
order for starts off the given path. `barrier` expresses the absence of
edges across a full crosscut. No nesting of right subdisks is required.
The last two rules align the sides at an outer foot and on a shared
oriented terminal arc, including the case of a chord. -/
structure Placement (A : Drawing D F) (start : Fin m → V) where
  right : List V → Set V
  startSide : ∀ {j k : Fin m} {w}, Full D (start k) w → start j ∉ w →
    (start j ∈ right w ↔ j < k)
  off : ∀ {j w}, Full D (start j) w → ∀ v ∈ right w, v ∉ w
  barrier : ∀ {j w}, Full D (start j) w → ∀ {u v}, u ∈ right w → D.G.Adj u v →
    v ∈ D.region → v ∉ w → v ∈ right w
  foot : ∀ {j w i y}, Full D (start j) w → w.getLast? = some (F.tip i) →
    y ∈ D.outer → y ∈ right w → y ∈ A.right i
  arrive : ∀ {j i p q a s x r y}, Full D (start j) (p ++ a :: (s ++ x :: r)) →
    F.path i = q ++ a :: (s ++ x :: r) → y ∈ right (p ++ a :: (s ++ x :: r)) →
    D.H.Adj y x → y ∈ A.right i ∨ (y ∈ F.path i ∧ A.chord i y x)

variable {A : Drawing D F} {start : Fin m → V} {j k : Fin m}
  {w : List V}

private theorem Placement.stays (P : Placement A start)
    (hjk : j < k) (hf : Full D (start k) w) (h : Full D (start j) l) (hp : p <+: l)
    (hd : p.Disjoint w) : ∀ v ∈ p, v ∈ P.right w := by
  have hc := (chain.mp h.walk).prefix hp
  have hc' : p.IsChain (fun u v => u ∈ P.right w → v ∈ P.right w) :=
    hc.imp_of_mem_imp fun _ v _ hv e hu =>
      P.barrier hf hu e (h.inside v (hp.subset hv)) (hd hv)
  refine hc'.induction _ _ (fun _ _ he h => he h) ?_
  intro hne
  have hh := h.start
  obtain ⟨s, rfl⟩ := hp
  cases p with
  | nil => contradiction
  | cons v p =>
    have heq : v = start j := Option.some.inj hh
    subst v
    exact (P.startSide hf (hd (by simp))).mpr hjk

/-- The later start is on the opposite side of any earlier disjoint cut.
Run the same edge argument using symmetry. -/
private theorem Placement.later (P : Placement A start)
    (hjk : j < k) (hf : Full D (start j) w) (h : Full D (start k) l)
    (hd : l.Disjoint w) : ∀ v ∈ l, v ∉ P.right w := by
  have hc : l.IsChain (fun u v => u ∉ P.right w → v ∉ P.right w) :=
    (chain.mp h.walk).imp_of_mem_imp fun u _ hu _ e h₁ h₂ =>
      h₁ (P.barrier hf h₂ e.symm (h.inside u hu) (hd hu))
  refine hc.induction _ _ (fun _ _ he h => he h) ?_
  intro hne
  have heq : l.head hne = start k :=
    Option.some.inj ((List.head?_eq_some_head hne).symm.trans h.start)
  rw [heq]
  exact fun hr => hjk.asymm ((P.startSide hf (hd (head_mem h.start))).mp hr)

/-- Prefix at the first hit of a set, with the hit itself excluded. -/
private theorem first_hit (h : ∃ v ∈ l, v ∈ B) :
    ∃ p x q, l = p ++ x :: q ∧ x ∈ B ∧ ∀ v ∈ p, v ∉ B := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ B
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    obtain ⟨v, hv, hv'⟩ := h
    obtain ⟨p, x, q, he, hx, hp⟩ :=
      ih ⟨v, (List.mem_cons.mp hv).resolve_left (fun e => ha (e ▸ hv')), hv'⟩
    exact ⟨a :: p, x, q, by rw [he]; rfl, hx, by simpa [ha] using hp⟩

/-- Exact list decomposition in (I0), including avoidance by the open
prefix. The common vertex appears just once in the output. -/
def Splice (original chosen out : List V) (blocked : Set V) : Prop :=
  ∃ (pre : List V) (hit : V) (rest old tail : List V),
    original = pre ++ hit :: rest ∧ chosen = old ++ hit :: tail ∧
    out = pre ++ hit :: tail ∧ ∀ v ∈ pre, v ∉ blocked

variable {original : List V} {B' : Set V}

theorem Splice.finish (h : Splice original q w B) : w.getLast? = q.getLast? := by
  obtain ⟨p, x, s, u, r, _, rfl, rfl, _⟩ := h
  rw [last_cut, last_cut (p := u)]

theorem Splice.starts (h : Splice original q w B) : w.head? = original.head? := by
  obtain ⟨p, x, s, u, r, rfl, _, rfl, _⟩ := h
  rw [head_cut, head_cut (q := s)]

theorem Splice.support (h : Splice original q w B) :
    ∀ v ∈ w, (v ∈ original ∧ v ∉ B) ∨ v ∈ q := by
  obtain ⟨p, x, s, u, r, rfl, rfl, rfl, ha⟩ := h
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact .inl ⟨List.mem_append_left _ hv, ha v hv⟩
  · exact .inr (List.mem_append_right _ hv)

private theorem split_last (h : p ≠ []) : ∃ l y, p = l ++ [y] := by
  cases e : p.getLast? with
  | none => simp [h] at e
  | some y =>
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp e
    exact ⟨l, y, hl⟩

/-- The original arms are disjoint. Thus their first contact with a new
arm cannot be on its original prefix, even at the splice point. -/
private theorem Splice.strict_tail (hc : Splice original (F.path i) w B')
    (hd : l.Disjoint original) (hl : x ∈ l) (hx : x ∈ w) :
    ∃ p q a s r, w = p ++ a :: (s ++ x :: r) ∧ F.path i = q ++ a :: (s ++ x :: r) := by
  obtain ⟨p, a, t, q, tail, rfl, he, rfl, _⟩ := hc
  have hg := hd hl
  have hm : x ∈ tail := by
    simp only [List.mem_append, List.mem_cons] at hx hg
    tauto
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hm
  exact ⟨p, q, a, s, r, rfl, he⟩

/-- The prefix before the first contact with the next arm
(or the whole arm when there is no contact) must hit the earlier sweep.
Neither the existence of this hit nor a right bypass is a premise. -/
theorem Placement.prefix_hit (P : Placement A start) (hjk : j < k)
    (hfirst : F.First ω B i) (h : Arm D ω (start j) b l)
    (hf : Full D (start k) w) (hc : Splice original (F.path i) w B')
    (hdis : l.Disjoint original) :
    ∃ p, p <+: l ∧ p.Disjoint w ∧ ∃ v ∈ p, v ∈ B := by
  by_cases hit : ∃ v ∈ l, v ∈ w
  · obtain ⟨pre, x, t, rfl, hx, hp⟩ := first_hit (B := {v | v ∈ w}) hit
    have hd : pre.Disjoint w := fun _ hv => hp _ hv
    have hne : pre ≠ [] := by
      intro he
      subst pre
      have heq : x = start j := Option.some.inj h.start
      rcases hc.support _ hx with hm | hm
      · exact hdis (by simp) hm.1
      · exact h.outside (heq ▸ (A.proper i).inside x hm)
    obtain ⟨u, y, rfl⟩ := split_last hne
    have pref : u ++ [y] <+: (u ++ [y]) ++ x :: t := ⟨_, rfl⟩
    have hright := P.stays hjk hf h.toFull pref hd y List.mem_concat_self
    refine ⟨_, pref, hd, ?_⟩
    obtain ⟨p, q, a, s, r, rfl, he⟩ := hc.strict_tail hdis (by simp) hx
    have hcross := A.proper i
    rw [he] at hcross
    have hxe : x ∉ D.entry :=
      after_head hcross.simple hcross.first x (by simp)
    have hwalk := chain.mp h.walk
    rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at hwalk
    have hexy := (D.back (h.inside y (by simp)) hwalk.2.1
      (hcross.inside x (by simp)) hxe).1
    rcases P.arrive hf he hright hexy with hr | ⟨hpath, hch⟩
    · have he' : F.path i = ((q ++ [a]) ++ s) ++ x :: r := by simpa using he
      have hd' : (u ++ [y]).Disjoint (x :: r) := by
        intro v hv htail
        exact hd hv (by simp only [List.mem_append, List.mem_cons] at htail ⊢; tauto)
      exact A.right_contact_hit hfirst h he' hd' hxe hr
    · have hnot := hd (show y ∈ u ++ [y] from List.mem_concat_self)
      rw [he] at hpath
      have hyq : y ∈ q := (List.mem_append.mp hpath).resolve_right
        (fun hv => hnot (List.mem_append_right _ hv))
      obtain ⟨d, e, rfl⟩ := List.append_of_mem hyq
      have he' : F.path i = d ++ y :: ((e ++ a :: s) ++ x :: r) := by simpa using he
      exact (A.no_chord hfirst he' hexy
        (before_last h.simple h.last _ List.mem_concat_self) hxe hch).elim
  · have hd : l.Disjoint w := fun v hv hw => hit ⟨v, hv, hw⟩
    obtain ⟨y, hy, hend⟩ := h.finish
    have hr := P.stays hjk hf h.toFull (List.prefix_refl l) hd y (last_mem hend)
    have hside := P.foot hf (hc.finish.trans (A.tip i)) hy hr
    exact ⟨l, List.prefix_refl l, hd, A.right_finish_hit hfirst h hend hside⟩

/-! ## One splice and the backward induction -/

/-- The blocked set consists of path vertices only. The two extreme
thresholds are 0 (no paths) and t (all paths). -/
def before (F : Family V n) (pick : Fin t → Fin n) (d : ℕ) : Set V :=
  {v | ∃ u : Fin t, u.val < d ∧ v ∈ F.path (pick u)}

/-- Deterministic specification of a finished greedy sweep. -/
structure Chosen (F : Family V n) (ω : V → Bool) (pick : Fin t → Fin n) : Prop where
  first : ∀ u, F.First ω (before F pick u.val) (pick u)
  halt : ∀ i, F.Monochrome ω i → ¬ F.Avoids (before F pick t) i

variable {pick : Fin t → Fin n} {d : ℕ}

/-- Direct interface to the greedy history returned by `Family.finish`. -/
theorem Chosen.of_run {f : History n t} (hf : F.Run ω f)
    (maximal : ∀ i, F.Monochrome ω i → ∃ v ∈ F.path i, v ∈ F.total f) :
    Chosen F ω (fun u => (f u).1) := by
  refine ⟨fun u => (hf u).1, ?_⟩
  intro i hi hav
  obtain ⟨v, hv, u, hu⟩ := maximal i hi
  exact hav v hv ⟨u, u.isLt, hu⟩

/-- Use the original list up to the junction, then the selected suffix.
No loop deletion is needed. -/
private theorem Arm.graft (h : Arm D ω a b (p ++ x :: l)) (hc : Crossing D (q ++ x :: r))
    (hcol : ∀ v ∈ q ++ x :: r, ω v = ω x) (hd : p.Disjoint (q ++ x :: r)) :
    Arm D ω a b (p ++ x :: r) := by
  have pre : ∀ v ∈ p, v ∈ p ++ x :: l := fun _ hv => List.mem_append_left _ hv
  have suff : ∀ v ∈ x :: r, v ∈ q ++ x :: r := fun _ hv => List.mem_append_right _ hv
  refine ⟨⟨h.simple.of_append_left.append hc.simple.of_append_right
    (fun v hv hv' => hd hv (suff v hv')), ?_, ?_, ?_, h.outside, ?_, ?_⟩, ?_⟩
  · exact chain.mpr (List.isChain_split.mpr ⟨(List.isChain_split.mp (chain.mp h.walk)).1,
      (chain.mp hc.walk).right_of_append.imp fun _ _ e => D.sub e⟩)
  · intro v hv
    exact (List.mem_append.mp hv).elim (fun hv => h.inside v (pre _ hv))
      (fun hv => D.inside (hc.inside v (suff _ hv)))
  · rw [head_cut, ← head_cut (q := l)]
    exact h.start
  · rw [last_cut, ← last_cut (p := q)]
    exact hc.finish
  · intro v hv hv'
    rw [last_cut, ← last_cut (p := q)]
    rcases List.mem_append.mp hv with hv | hv
    · exact (before_last h.simple h.last _ hv hv').elim
    · exact hc.last v (suff _ hv) hv'
  · intro v hv
    exact (List.mem_append.mp hv).elim (fun hv => h.color v (pre _ hv))
      (fun hv => (hcol _ (suff _ hv)).trans (h.color x (by simp)))

/-- Once there is a hit in a prefix disjoint from the next arm, cut at
the *first* such hit and join. Only the eligible crossings need avoid w. -/
theorem Chosen.splice (g : Chosen F ω pick) (A : Drawing D F)
    (h : Arm D ω a b l) (hp : p <+: l) (hd : p.Disjoint w)
    (free : ∀ v ∈ before F pick d, v ∉ w) (hit : ∃ v ∈ p, v ∈ before F pick d) :
    ∃ (u : Fin t) (out : List V), u.val < d ∧ Arm D ω a b out ∧
      Splice l (F.path (pick u)) out (before F pick d) ∧ out.Disjoint w := by
  obtain ⟨pre, x, s, rfl, ⟨u, hu, hx⟩, hopen⟩ := first_hit hit
  obtain ⟨r, rfl⟩ := hp
  rw [List.append_assoc, List.cons_append] at h ⊢
  obtain ⟨old, tail, he⟩ := List.append_of_mem hx
  have hc := A.proper (pick u)
  rw [he] at hc
  have hsub : ∀ v ∈ old ++ x :: tail, v ∈ before F pick d := by
    intro v hv
    exact ⟨u, hu, he.symm ▸ hv⟩
  have col : ∀ v ∈ old ++ x :: tail, ω v = ω x := by
    rw [← he]
    exact fun v hv => ((g.first u).1 v hv).trans ((g.first u).1 _ hx).symm
  refine ⟨u, pre ++ x :: tail, hu,
    h.graft hc col (fun v hv hv' => hopen v hv (hsub _ hv')),
    ⟨pre, x, _, old, tail, rfl, he, rfl, hopen⟩, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hd (List.mem_append_left _ hv)
  · exact free v (hsub v (List.mem_append_right _ hv))

/-- Open-prefix avoidance plus disjointness of the selected crossings
excludes every strictly earlier crossing from the entire new path. -/
theorem Chosen.free (g : Chosen F ω pick) {u : Fin t}
    (hu : u.val < d) (hc : Splice original (F.path (pick u)) w (before F pick d)) :
    ∀ v ∈ before F pick u.val, v ∉ w := by
  intro v hv hw
  rcases hc.support _ hw with h | h
  · obtain ⟨i, hi, hmem⟩ := hv
    exact h.2 ⟨i, hi.trans hu, hmem⟩
  · exact (g.first u).2.1 v h hv

/-- Backward induction over an arbitrary finite tuple, including the
empty one. Each step can see the witness constructed at the next index. -/
private theorem backward {X : Type} (ok : Fin m → X → Prop)
    (final : X → Prop) (step : X → X → Prop)
    (base : ∀ j : Fin m, j.val + 1 = m → ∃ x, ok j x ∧ final x)
    (prev : ∀ j k : Fin m, j.val + 1 = k.val → ∀ y, ok k y → ∃ x, ok j x ∧ step x y) :
    ∃ f : Fin m → X, (∀ j, ok j (f j)) ∧
      (∀ j, j.val + 1 = m → final (f j)) ∧
      (∀ j k, j.val + 1 = k.val → step (f j) (f k)) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨x, hx, ht⟩ := base 0 rfl
      refine ⟨fun _ => x, ?_, fun _ _ => ht, ?_⟩
      · intro j
        have : j = 0 := by apply Fin.ext; change j.val = 0; omega
        exact this.symm ▸ hx
      · intro j k h
        omega
    | succ m =>
      obtain ⟨f, hf, hl, hs⟩ := ih (fun j => ok j.succ)
        (fun j h => base j.succ (congrArg Nat.succ h))
        (fun j k h => prev j.succ k.succ (congrArg Nat.succ h))
      obtain ⟨x, hx, hx'⟩ := prev 0 (Fin.succ (0 : Fin (m + 1))) rfl (f 0) (hf 0)
      refine ⟨Fin.cons x f, ?_, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa using hx
        | succ j => simpa using hf j
      · intro j hj
        cases j using Fin.cases with
        | zero => simp at hj
        | succ j => simpa using hl j (Nat.succ.inj hj)
      · intro j k hjk
        cases k using Fin.cases with
        | zero => simp at hjk
        | succ k =>
          cases j using Fin.cases with
          | zero =>
            have he : k = 0 := Fin.ext (Nat.succ.inj hjk).symm
            subst k
            simpa using hx'
          | succ j => simpa using hs j k (Nat.succ.inj hjk)

private theorem propagate {R : Fin m → Fin m → Prop}
    (adj : ∀ j k, j.val + 1 = k.val → R j k)
    (trans : ∀ j k h, j < k → k < h → R j k → R k h → R j h) :
    ∀ j k, j < k → R j k := by
  cases m
  · exact fun j => j.elim0
  intro j k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    intro h
    have hs : k.succ.val = k.val + 1 := rfl
    have hc : k.castSucc.val = k.val := rfl
    by_cases he : j = k.castSucc
    · exact adj _ _ (by omega)
    · exact trans j k.castSucc k.succ (by omega) (by omega)
        (ih (by omega)) (adj _ _ (by omega))

/-- Input and output tuples are indexed in the same inner order. -/
structure Arms (D : Domain V) (ω : V → Bool) (start : Fin m → V)
    (word : Fin m → Bool) (arms : Fin m → List V) : Prop where
  arm : ∀ j, Arm D ω (start j) (word j) (arms j)
  disjoint : ∀ j k, j ≠ k → ∀ v ∈ arms j, v ∉ arms k

/-- Exclusive upper bound in (I0). For the last arm every selected path
is eligible. -/
def limit (index : Fin m → Fin t) (j : Fin m) : ℕ :=
  if h : j.val + 1 < m then (index ⟨j.val + 1, h⟩).val else t

/-- Simultaneous (I0), (I1), with the exact starts, prescribed colours,
and tips on a strictly increasing subsequence of the sweep. -/
structure Routes (P : Placement A start) (pick : Fin t → Fin n) (ω : V → Bool)
    (word : Fin m → Bool) (original : Fin m → List V)
    (index : Fin m → Fin t) (out : Fin m → List V) : Prop
    extends Arms D ω start word out where
  strict : StrictMono index
  splice : ∀ j, Splice (original j) (F.path (pick (index j))) (out j)
    (before F pick (limit index j))
  tip : ∀ j, (out j).getLast? = some (F.tip (pick (index j)))
  colors : ∀ j, ω (F.tip (pick (index j))) = word j
  right : ∀ j k, j < k → ∀ v ∈ out j, v ∈ P.right (out k)
  free : ∀ j, ∀ v ∈ before F pick (index j).val, v ∉ out j

private structure PathSection (V : Type) (t : ℕ) where
  idx : Fin t
  path : List V
  bound : ℕ

variable {word : Fin m → Bool} {arms : Fin m → List V}

/-- Step 5b. The sweep need only be greedy and maximal.
The same sweep works for every tuple of disjoint full arms in the given
placement. No assumption compares the tuple size with the sweep length. -/
theorem reroute (P : Placement A start) (g : Chosen F ω pick)
    (h : Arms D ω start word arms) :
    ∃ (index : Fin m → Fin t) (out : Fin m → List V), Routes P pick ω word arms index out := by
  let ok (j : Fin m) (x : PathSection V t) :=
    x.idx.val < x.bound ∧ Arm D ω (start j) (word j) x.path ∧
      Splice (arms j) (F.path (pick x.idx)) x.path (before F pick x.bound)
  let step (x y : PathSection V t) :=
    x.bound = y.idx.val ∧ ∀ v ∈ x.path, v ∈ P.right y.path
  have base : ∀ j : Fin m, j.val + 1 = m → ∃ x, ok j x ∧ x.bound = t := by
    intro j _
    have hit := A.maximal_hit g.halt (h.arm j)
    obtain ⟨u, w, hu, hw, hc, _⟩ := g.splice A (h.arm j) (List.prefix_refl _)
      (w := []) (by simp) (by simp) hit
    exact ⟨⟨u, w, t⟩, ⟨hu, hw, hc⟩, rfl⟩
  have prev : ∀ j k : Fin m, j.val + 1 = k.val → ∀ y, ok k y → ∃ x, ok j x ∧ step x y := by
    intro j k hjk y hy
    have hjk' : j < k := by omega
    obtain ⟨hu, hw, hc⟩ := hy
    have hd : (arms j).Disjoint (arms k) := fun _ hv => h.disjoint j k hjk'.ne _ hv
    obtain ⟨p, hp, hd', hit⟩ := P.prefix_hit hjk' (g.first y.idx)
      (h.arm j) hw.toFull hc hd
    obtain ⟨u, w, hu', hw', hc', hd''⟩ := g.splice A (h.arm j) hp hd' (g.free hu hc) hit
    exact ⟨⟨u, w, y.idx.val⟩, ⟨hu', hw', hc'⟩,
      rfl, P.stays hjk' hw.toFull hw'.toFull (List.prefix_refl _) hd''⟩
  obtain ⟨f, hf, last, adj⟩ := backward ok (fun x => x.bound = t) step base prev
  let index (j : Fin m) := (f j).idx
  let out (j : Fin m) := (f j).path
  have hout : ∀ j, Arm D ω (start j) (word j) (out j) := fun j => (hf j).2.1
  have bound : ∀ j, (f j).bound = limit index j := by
    intro j
    unfold limit
    split
    next hj => exact (adj j ⟨j.val + 1, hj⟩ rfl).1
    next hj => exact last j (by omega)
  have mono : StrictMono index := by
    apply propagate (R := fun j k => index j < index k)
    · intro j k hjk
      exact (hf j).1.trans_eq (adj j k hjk).1
    · exact fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂
  have right : ∀ j k, j < k → ∀ v ∈ out j, v ∈ P.right (out k) := by
    apply propagate (R := fun j k => ∀ v ∈ out j, v ∈ P.right (out k))
    · exact fun j k hjk => (adj j k hjk).2
    · intro j k i hjk hki hr hs
      have hl := P.later hki (hout k).toFull (hout i).toFull
        (fun v hv hm => P.off (hout i).toFull v (hs v hm) hv)
      exact P.stays (hjk.trans hki) (hout i).toFull (hout j).toFull (List.prefix_refl _)
        (fun v hv hm => hl v hm (hr v hv))
  have tip : ∀ j, (out j).getLast? = some (F.tip (pick (index j))) :=
    fun j => (hf j).2.2.finish.trans (A.tip _)
  refine ⟨index, out, ⟨⟨hout, ?_⟩, mono, ?_, tip, ?_, right,
    fun j => g.free (hf j).1 (hf j).2.2⟩⟩
  · intro j k hjk v hv hv'
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact P.off (hout k).toFull v (right j k hlt v hv) hv'
    · exact P.off (hout j).toFull v (right k j hgt v hv') hv
  · intro j
    rw [← bound j]
    exact (hf j).2.2
  · exact fun j => (hout j).color _ (last_mem (tip j))

/-- In particular the number of arms is bounded by the sweep length. -/
theorem Routes.length_le {P : Placement A start} {index : Fin m → Fin t}
    {out : Fin m → List V} (h : Routes P pick ω word arms index out) : m ≤ t := by
  simpa using Fintype.card_le_of_injective index h.strict.injective

/-- Use the actual terminal history, retaining both the recorded colours
and the strict order in the original priority catalogue. -/
theorem reroute_run (P : Placement A start) {f : History n t} (hf : F.Run ω f)
    (maximal : ∀ i, F.Monochrome ω i → ∃ v ∈ F.path i, v ∈ F.total f)
    (h : Arms D ω start word arms) :
    ∃ (index : Fin m → Fin t) (out : Fin m → List V),
      Routes P (fun u => (f u).1) ω word arms index out ∧
      StrictMono (fun j => (f (index j)).1) ∧ ∀ j, (f (index j)).2 = word j := by
  obtain ⟨index, out, hr⟩ := reroute P (Chosen.of_run hf maximal) h
  exact ⟨index, out, hr, hf.ordered.comp hr.strict,
    fun j => (hf (index j)).2.symm.trans (hr.colors j)⟩

/-- A single history below the cutoff suffices simultaneously for all
compatible placements, inner tuples, and colour words. -/
theorem reroute_of_no_overflow (h : ω ∉ F.overflow t) :
    ∃ k < t, ∃ f : History n k, F.Run ω f ∧
      ∀ {D : Domain V} {A : Drawing D F} {m : ℕ} {start : Fin m → V} (P : Placement A start)
        {word : Fin m → Bool} {arms : Fin m → List V}, Arms D ω start word arms →
        ∃ (index : Fin m → Fin k) (out : Fin m → List V),
          Routes P (fun u => (f u).1) ω word arms index out ∧
          StrictMono (fun j => (f (index j)).1) ∧ ∀ j, (f (index j)).2 = word j := by
  obtain ⟨k, hk, f, hf, maximal⟩ := Family.finish h
  refine ⟨k, hk, f, hf, ?_⟩
  intro D A m start P word arms ha
  exact reroute_run P hf maximal ha

section Trial

open GuardAnnuli

variable {T : PeriodicTriangulation} {N ε s L η : ℝ} {l : ℕ}
  {profile : ℝ → ℝ} {p : unitInterval}
  {F : Family T.V n} {ω : T.V → Bool}

/-- With the scale assumptions of the trial, one history works across
all inner scales. Its selected tips retain their guards and pairwise
clearance. These are the buffered tips, before the landing extensions. -/
theorem reroute_trial (fit : Fits T N ε F) (sc : Scales s L η (2*N) l)
    (hR : HasUniformEuclideanRSW T p s L profile) (he : ε ≤ T.dMax)
    (good : ω ∈ trial T F t N ε η) :
    ∃ k < t, ∃ f : History n k, F.Run ω f ∧
      ∀ {D : Domain T.V} {A : Drawing D F} {m : ℕ} {start : Fin m → T.V}
        (P : Placement A start) {word : Fin m → Bool} {arms : Fin m → List T.V},
        D.G ≤ T.G → Arms D ω start word arms →
        ∃ (index : Fin m → Fin k) (out : Fin m → List T.V),
          Routes P (fun u => (f u).1) ω word arms index out ∧
          (∀ j, IsVertexWalk T.G (out j) ∧
            (out j).getLast? = some (record T F f (index j)).site ∧
            (record T F f (index j)).color = word j ∧
            ω ∈ (record T F f (index j)).guarded η (2*N)) ∧
          ∀ j i, j ≠ i → ∀ x ∈ (out j).getLast?, ∀ y ∈ (out i).getLast?,
            1.1 * rad η (2*N) (1/2) ≤ ‖T.pos y - T.pos x‖ := by
  obtain ⟨k, hk, f, hf, serve⟩ := reroute_of_no_overflow good.1.1
  refine ⟨k, hk, f, hf, ?_⟩
  intro D A m start P word arms hG ha
  obtain ⟨index, out, hr, _, hw⟩ := serve P ha
  refine ⟨index, out, hr, ?_, ?_⟩
  · exact fun j => ⟨(hr.arm j).toFull.walk_of_le hG, hr.tip j, hw j,
      guarded good hf hk.le (index j)⟩
  · intro j i hji x hx y hy
    rw [hr.tip j, Option.mem_some_iff] at hx
    rw [hr.tip i, Option.mem_some_iff] at hy
    subst x y
    exact tip_clearance fit sc hR he good hf hk.le (hr.strict.injective.ne hji)

end Trial

end PercolationRSW.ArmSweep.Reroute
