-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepReroute
public import PercolationRSW.TwoSiteGates
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Disjoint assignment to connected targets

Each target can contain a whole selected crossing
and a branch to the desired endpoint. Keep each original arm unchanged or
replace a suffix, starting at a shared vertex, by a path within one target.
Charge just the number of vertices preceding this suffix, charging the
whole list on unchanged arms. A new contact in a charged prefix strictly
reduces this natural number, even at the last vertex of an unchanged arm.
-/

namespace PercolationRSW.ArmSweep.Assign

set_option autoImplicit false

open Reroute

variable {V : Type} {m t : ℕ} {G : SimpleGraph V}
  {S : Fin t → Set V} {y : Fin t → V}
  {original out : Fin m → List V} {ω : V → Bool} {word : Fin m → Bool}
  {D : Domain V} {start : Fin m → V}

/-- The indices hit anywhere on any path. -/
def touched (S : Fin t → Set V) (paths : Fin m → List V) : Set (Fin t) :=
  {u | ∃ i, ∃ v ∈ paths i, v ∈ S u}

/-- The only counting input. There is no prescribed pairing of legs and
targets, and no ordering requirement on the legs. -/
def CrossingBound (D : Domain V) (ω : V → Bool) (word : Fin m → Bool)
    (S : Fin t → Set V) : Prop :=
  ∀ legs : Fin m → List V, (∀ i, Crossing D (legs i)) →
    (∀ i, ∀ v ∈ legs i, ω v = word i) →
    (∀ i k, i ≠ k → (legs i).Disjoint (legs k)) → m ≤ (touched S legs).ncard

/-- Each target is connected to its own designated endpoint. -/
structure Targets (G : SimpleGraph V) (S : Fin t → Set V) (y : Fin t → V) : Prop where
  disjoint : Pairwise fun u v => Disjoint (S u) (S v)
  tip : ∀ u, y u ∈ S u
  link : ∀ u, ∀ x ∈ S u, ∃ w : G.Walk x (y u), ∀ z ∈ w.support, z ∈ S u

structure Paths (paths : Fin m → List V) : Prop where
  simple : ∀ i, (paths i).Nodup
  disjoint : ∀ i k, i ≠ k → (paths i).Disjoint (paths k)

/-- The open prefix is retained verbatim. The common vertex belongs to
the suffix and can itself be the endpoint. -/
def Join (G : SimpleGraph V) (A : Set V) (b : V) (l w p : List V) : Prop :=
  ∃ (x : V) (r q : List V), l = p ++ x :: r ∧ w = p ++ x :: q ∧
    IsVertexWalk G (x :: q) ∧ (x :: q).getLast? = some b ∧ ∀ v ∈ x :: q, v ∈ A

def Via (G : SimpleGraph V) (A : Set V) (b : V) (l w : List V) : Prop :=
  ∃ p, Join G A b l w p

structure Admissible (G : SimpleGraph V) (S : Fin t → Set V) (y : Fin t → V)
    (original out : Fin m → List V) : Prop extends Paths out where
  route : ∀ i, out i = original i ∨ ∃ u, Via G (S u) (y u) (original i) (out i)

structure Assignment (G : SimpleGraph V) (S : Fin t → Set V) (y : Fin t → V)
    (original : Fin m → List V) (index : Fin m → Fin t) (out : Fin m → List V) : Prop
    extends Paths out where
  injective : Function.Injective index
  via : ∀ i, Via G (S (index i)) (y (index i)) (original i) (out i)

variable {A : Set V} {b x : V} {l w p q : List V}

private theorem chain : IsVertexWalk G l ↔ l.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  rfl

theorem Via.head (h : Via G A b l w) : w.head? = l.head? := by
  obtain ⟨p, x, r, q, rfl, rfl, _⟩ := h
  cases p <;> rfl

theorem Via.finish (h : Via G A b l w) : w.getLast? = some b := by
  obtain ⟨p, x, r, q, _, rfl, _, he, _⟩ := h
  rw [List.getLast?_append, he]
  rfl

theorem Via.support (h : Via G A b l w) (v : V) (hv : v ∈ w) : v ∈ l ∨ v ∈ A := by
  obtain ⟨p, x, r, q, rfl, rfl, _, _, hs⟩ := h
  exact (List.mem_append.mp hv).imp (List.mem_append_left _) (hs v)

theorem Via.walk (h : Via G A b l w) (hw : IsVertexWalk G l) : IsVertexWalk G w := by
  obtain ⟨p, x, r, q, rfl, rfl, hq, _⟩ := h
  exact chain.mpr (List.isChain_split.mpr
    ⟨(List.isChain_split.mp (chain.mp hw)).1, chain.mp hq⟩)

theorem Via.color {c : Bool} (h : Via G A b l w)
    (hl : ∀ v ∈ l, ω v = c) (ha : ∀ v ∈ A, ω v = ω b) :
    ∀ v ∈ w, ω v = c := by
  obtain ⟨p, x, r, q, rfl, rfl, _, _, hs⟩ := h
  have hb : ω b = c := (ha x (hs x (by simp))).symm.trans (hl x (by simp))
  intro v hv
  exact (List.mem_append.mp hv).elim (fun h => hl v (List.mem_append_left _ h))
    (fun h => (ha v (hs v h)).trans hb)

theorem touched_mono {R : Fin t → Set V} (hs : ∀ u, S u ⊆ R u)
    (hl : ∀ i, original i ⊆ out i) : touched S original ⊆ touched R out := by
  rintro u ⟨i, v, hv, hu⟩
  exact ⟨i, v, hl i hv, hs u hu⟩

/-- Follow a path to the endpoint, keeping only the part starting at
its last occupied vertex. The strict suffix avoids even the occupying arm. -/
private theorem last_hit (P : V → Prop) (h : ∃ v ∈ l, P v) :
    ∃ p x q, l = p ++ x :: q ∧ P x ∧ ∀ v ∈ q, ¬ P v := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ht : ∃ v ∈ l, P v
    · obtain ⟨p, x, q, he, hx, hq⟩ := ih ht
      exact ⟨a :: p, x, q, by rw [he]; rfl, hx, hq⟩
    · obtain ⟨v, hv, hp⟩ := h
      have he := (List.mem_cons.mp hv).resolve_right (fun h => ht ⟨v, h, hp⟩)
      exact ⟨[], a, l, rfl, he ▸ hp, fun z hz hp => ht ⟨z, hz, hp⟩⟩

private theorem Targets.free_tail (h : Targets G S y) {u : Fin t}
    (hu : u ∈ touched S out) :
    ∃ i x q, x ∈ out i ∧ (x :: q).Nodup ∧ IsVertexWalk G (x :: q) ∧
      (x :: q).getLast? = some (y u) ∧ (∀ z ∈ x :: q, z ∈ S u) ∧
      ∀ z ∈ q, ∀ k, z ∉ out k := by
  classical
  obtain ⟨i, v, hv, hs⟩ := hu
  obtain ⟨r, hr⟩ := h.link u v hs
  obtain ⟨p, x, q, he, ⟨k, hx⟩, hq⟩ :=
    last_hit (l := r.bypass.support) (fun z => ∃ k, z ∈ out k)
      ⟨v, r.bypass.start_mem_support, i, hv⟩
  have hn := r.bypass_isPath.support_nodup
  have hw := chain.mp (isVertexWalk_of_walk r.bypass)
  have hf : r.bypass.support.getLast? = some (y u) := by
    rw [List.getLast?_eq_some_getLast r.bypass.support_ne_nil, r.bypass.getLast_support]
  rw [he] at hn hw hf
  refine ⟨k, x, q, hx, hn.of_append_right, chain.mpr hw.right_of_append, ?_, ?_,
    fun z hz j hj => hq z hz ⟨j, hj⟩⟩
  · rw [List.getLast?_append] at hf
    cases e : (x :: q).getLast? with
    | none => simp at e
    | some z => simpa [e] using hf
  · intro z hz
    exact hr z (r.support_bypass_subset_support (he.symm ▸ List.mem_append_right p hz))

/-! ## Minimizing the charged prefixes -/

private structure Charged (G : SimpleGraph V) (S : Fin t → Set V) (y : Fin t → V)
    (original out pre : Fin m → List V) : Prop extends Paths out where
  route : ∀ i, (out i = original i ∧ pre i = original i) ∨
    ∃ u, Join G (S u) (y u) (original i) (out i) (pre i)

variable {pre : Fin m → List V}

private theorem Charged.admissible (h : Charged G S y original out pre) :
    Admissible G S y original out := by
  refine ⟨h.toPaths, fun i => ?_⟩
  rcases h.route i with ⟨he, _⟩ | ⟨u, hu⟩
  · exact .inl he
  · exact .inr ⟨u, _, hu⟩

private theorem Charged.prefix (h : Charged G S y original out pre) (i : Fin m) :
    pre i <+: original i ∧ pre i <+: out i := by
  rcases h.route i with ⟨he, hp⟩ | ⟨_, x, r, q, hl, hw, _⟩
  · rw [he, hp]
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · exact ⟨⟨_, hl.symm⟩, ⟨_, hw.symm⟩⟩

/-- At a contact outside the charged prefix we are already assigned to
this very target, by disjointness of the target sets. -/
private theorem Charged.contact (h : Charged G S y original out pre)
    (H : Targets G S y) {i : Fin m} {u : Fin t} (hx : x ∈ out i) (hs : x ∈ S u) :
    x ∈ pre i ∨ Via G (S u) (y u) (original i) (out i) := by
  rcases h.route i with ⟨he, hp⟩ | ⟨v, hv⟩
  · exact .inl (by rwa [hp, ← he])
  by_cases e : u = v
  · exact .inr (e.symm ▸ (show Via G (S v) (y v) (original i) (out i) from ⟨_, hv⟩))
  obtain ⟨a, r, q, _, hw, _, _, hq⟩ := hv
  rw [hw] at hx
  exact .inl ((List.mem_append.mp hx).resolve_right fun h =>
    Set.disjoint_left.mp (H.disjoint e) hs (hq x h))

private theorem Paths.replace (h : Paths out) {i : Fin m}
    (hn : l.Nodup) (hd : ∀ k, i ≠ k → l.Disjoint (out k)) :
    Paths (Function.update out i l) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simpa using hn
    · simpa [hj] using h.simple j
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      simpa [hjk.symm] using hd k hjk
    by_cases hk : k = i
    · subst k
      simpa [hj] using (hd j (Ne.symm hj)).symm
    · simpa [hj, hk] using h.disjoint j k hjk

private def cost (pre : Fin m → List V) := ∑ i, (pre i).length

private theorem Charged.improve (h : Charged G S y original out pre)
    {i : Fin m} {u : Fin t} (hp : x ∈ pre i) (hn : (x :: q).Nodup)
    (hw : IsVertexWalk G (x :: q)) (he : (x :: q).getLast? = some (y u))
    (hs : ∀ z ∈ x :: q, z ∈ S u) (free : ∀ z ∈ q, ∀ k, z ∉ out k) :
    ∃ out' pre', Charged G S y original out' pre' ∧ cost pre' < cost pre := by
  obtain ⟨p, r, hr⟩ := List.append_of_mem hp
  obtain ⟨a, ha⟩ := (h.prefix i).1
  obtain ⟨b, hb⟩ := (h.prefix i).2
  rw [hr, List.append_assoc, List.cons_append] at ha hb
  have hnodup := h.simple i
  rw [← hb] at hnodup
  have sub : ∀ z ∈ p, z ∈ out i := fun z hz => hb ▸ List.mem_append_left _ hz
  have hn' : (p ++ x :: q).Nodup := by
    refine hnodup.of_append_left.append hn ?_
    intro z hz hz'
    rcases List.mem_cons.mp hz' with rfl | hm
    · exact hnodup.disjoint hz List.mem_cons_self
    · exact free z hm i (sub z hz)
  have hd : ∀ k, i ≠ k → (p ++ x :: q).Disjoint (out k) := by
    intro k hik z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.disjoint i k hik (sub _ hz)
    rcases List.mem_cons.mp hz with rfl | hm
    · exact h.disjoint i k hik ((h.prefix i).2.subset hp)
    · exact free z hm k
  refine ⟨Function.update out i (p ++ x :: q), Function.update pre i p,
    ⟨h.toPaths.replace hn' hd, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
      exact .inr ⟨u, x, _, q, ha.symm, rfl, hw, he, hs⟩
    · simpa [hj] using h.route j
  · have lt : p.length < (pre i).length := by simp [hr]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j
        simpa using lt.le
      · simp [hj]
    · exact ⟨i, Finset.mem_univ _, by simpa using lt⟩

/-- Even without a lower bound there is a disjoint system in which
every target touched anywhere is used for a final suffix. -/
theorem saturate (H : Targets G S y) (src : Paths original) :
    ∃ out, Admissible G S y original out ∧
      ∀ u ∈ touched S out, ∃ i, Via G (S u) (y u) (original i) (out i) := by
  classical
  let P (n : ℕ) := ∃ out pre, Charged G S y original out pre ∧ cost pre = n
  have hex : ∃ n, P n :=
    ⟨_, original, original, ⟨src, fun _ => .inl ⟨rfl, rfl⟩⟩, rfl⟩
  obtain ⟨out, pre, h, he⟩ := Nat.find_spec hex
  refine ⟨out, h.admissible, fun u hu => ?_⟩
  obtain ⟨i, x, q, hx, hn, hw, hf, hs, free⟩ := H.free_tail hu
  rcases h.contact H hx (hs x List.mem_cons_self) with hp | via
  · obtain ⟨out', pre', h', lt⟩ := h.improve hp hn hw hf hs free
    exact (Nat.find_min hex (lt.trans_eq he) ⟨out', pre', h', rfl⟩).elim
  · exact ⟨i, via⟩

theorem Targets.injective (H : Targets G S y) : Function.Injective y := by
  intro u v he
  by_contra hne
  exact Set.disjoint_left.mp (H.disjoint hne) (H.tip u) (he.symm ▸ H.tip v)

/-- The owner map from touched targets to arms is injective. The touch
bound makes it bijective, giving a target for each original arm. -/
theorem assign (H : Targets G S y) (src : Paths original)
    (bound : ∀ out, Admissible G S y original out → m ≤ (touched S out).ncard) :
    ∃ index out, Assignment G S y original index out ∧ touched S out = Set.range index := by
  classical
  obtain ⟨out, ha, hs⟩ := saturate H src
  let U := touched S out
  have owners (u : U) : ∃ i, Via G (S u) (y u) (original i) (out i) := hs u u.property
  choose owner ho using owners
  have hi : Function.Injective owner := by
    intro u v he
    have e := (ho u).finish
    rw [he, (ho v).finish] at e
    exact Subtype.ext (H.injective (Option.some.inj e.symm))
  have hc : Fintype.card U = Fintype.card (Fin m) := by
    apply le_antisymm (Fintype.card_le_of_injective owner hi)
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact bound out ha
  have hb := (Fintype.bijective_iff_injective_and_card owner).mpr ⟨hi, hc⟩
  let e := Equiv.ofBijective owner hb
  let index : Fin m → Fin t := fun i => (e.symm i).val
  refine ⟨index, out, ⟨ha.toPaths, Subtype.val_injective.comp e.symm.injective, ?_⟩, ?_⟩
  · intro i
    have via := ho (e.symm i)
    rw [show owner (e.symm i) = i from e.apply_symm_apply i] at via
    exact via
  · apply Set.Subset.antisymm
    · intro u hu
      exact ⟨e ⟨u, hu⟩, congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)⟩
    · rintro _ ⟨i, rfl⟩
      exact (e.symm i).property

variable {index : Fin m → Fin t}

/-- The graph and color information on the original paths and targets
passes to the assignment without any change of the source labels. -/
structure Extensions (G : SimpleGraph V) (ω : V → Bool) (start : Fin m → V)
    (word : Fin m → Bool) (S : Fin t → Set V) (y : Fin t → V)
    (original : Fin m → List V) (index : Fin m → Fin t) (out : Fin m → List V) : Prop
    extends Assignment G S y original index out where
  head : ∀ i, (out i).head? = some (start i)
  walk : ∀ i, IsVertexWalk G (out i)
  color : ∀ i, ∀ v ∈ out i, ω v = word i

theorem Extensions.finish (h : Extensions G ω start word S y original index out)
    (i : Fin m) : (out i).getLast? = some (y (index i)) :=
  (h.via i).finish

theorem Extensions.colors (h : Extensions G ω start word S y original index out)
    (i : Fin m) : ω (y (index i)) = word i :=
  h.color i _ (List.mem_of_mem_getLast? (h.finish i))

theorem Extensions.support (h : Extensions G ω start word S y original index out)
    (i : Fin m) (v : V) (hv : v ∈ out i) : v ∈ original i ∨ v ∈ S (index i) :=
  (h.via i).support v hv

theorem Assignment.extensions (h : Assignment G S y original index out)
    (src : Arms D ω start word original) (sub : D.G ≤ G)
    (mono : ∀ u, ∀ v ∈ S u, ω v = ω (y u)) :
    Extensions G ω start word S y original index out :=
  ⟨h, fun i => (h.via i).head.trans (src.arm i).start,
    fun i => (h.via i).walk ((src.arm i).toFull.walk_of_le sub),
    fun i => (h.via i).color (src.arm i).color (mono _)⟩

/-! ## First outer visits and last crossing legs -/

/-- Only the initial part of a target route must run in the full domain.
The endpoint may be on the outer vertex set or beyond the region. After
the first outer visit the route is free to leave and re-enter. -/
structure Boundary (D : Domain V) (G : SimpleGraph V) (S : Fin t → Set V)
    (y : Fin t → V) : Prop where
  finish : ∀ u, y u ∈ D.region → y u ∈ D.outer
  step : ∀ u, ∀ x ∈ S u, ∀ z ∈ S u, G.Adj x z → x ∈ D.region → x ∉ D.outer →
    D.G.Adj x z ∧ z ∈ D.region

theorem Boundary.inside (hs : ∀ u, S u ⊆ D.region) (hy : ∀ u, y u ∈ D.outer) :
    Boundary D D.G S y :=
  ⟨fun u _ => hy u, fun u _ _ _ hz e _ _ => ⟨e, hs u hz⟩⟩

private theorem Boundary.cut (B : Boundary D G S y) {u : Fin t}
    (hx : x ∈ D.region) (hw : (x :: q).IsChain G.Adj)
    (he : (x :: q).getLast? = some (y u)) (hs : ∀ z ∈ x :: q, z ∈ S u) :
    ∃ r, r <+: q ∧ (x :: r).IsChain D.G.Adj ∧
      (∀ z ∈ x :: r, z ∈ D.region) ∧
      (∃ z ∈ D.outer, (x :: r).getLast? = some z) ∧
      ∀ z ∈ x :: r, z ∈ D.outer → (x :: r).getLast? = some z := by
  induction q generalizing x with
  | nil =>
    have e : x = y u := Option.some.inj he
    subst x
    exact ⟨[], List.prefix_refl _, .singleton _, by simpa,
      ⟨_, B.finish u hx, rfl⟩, by simp⟩
  | cons z q ih =>
    by_cases ho : x ∈ D.outer
    · exact ⟨[], ⟨_, rfl⟩, .singleton _, by simpa, ⟨_, ho, rfl⟩, by simp⟩
    obtain ⟨e, hw'⟩ := List.isChain_cons_cons.mp hw
    obtain ⟨e', hz⟩ := B.step u x (hs x (by simp)) z (hs z (by simp)) e hx ho
    rw [List.getLast?_cons_cons] at he
    obtain ⟨r, ⟨s, hr⟩, hw'', hi, hf, hl⟩ :=
      ih hz hw' he (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    refine ⟨z :: r, ⟨s, by rw [List.cons_append, hr]⟩,
      List.isChain_cons_cons.mpr ⟨e', hw''⟩, ?_, ?_, ?_⟩
    · intro v hv
      exact (List.mem_cons.mp hv).elim (fun e => e.symm ▸ hx) (hi v)
    · simpa only [List.getLast?_cons_cons] using hf
    · intro v hv hv'
      rw [List.getLast?_cons_cons]
      exact hl v ((List.mem_cons.mp hv).resolve_left fun e => ho (e ▸ hv')) hv'

private theorem last_append (p : List V) (x : V) (q : List V) :
    (p ++ x :: q).getLast? = (x :: q).getLast? := by
  rw [List.getLast?_append]
  cases he : (x :: q).getLast? with
  | none => simp at he
  | some => rfl

/-- A splice has a genuine full-arm prefix, even if the target is
branched or a later part of the splice returns to the buffered region. -/
theorem Via.trim {a : V} {u : Fin t} (h : Via G (S u) (y u) l w)
    (src : Full D a l) (hn : w.Nodup) (B : Boundary D G S y) :
    ∃ r, r <+: w ∧ Full D a r := by
  obtain ⟨p, x, s, q, rfl, rfl, hw, he, hs⟩ := h
  obtain ⟨r, ⟨t, hr⟩, hw', hi, hf, hl⟩ :=
    B.cut (src.inside x (by simp)) (chain.mp hw) he hs
  have pref : p ++ x :: r <+: p ++ x :: q :=
    ⟨t, by rw [List.append_assoc, List.cons_append, hr]⟩
  refine ⟨_, pref, ⟨hn.sublist pref.sublist, chain.mpr (List.isChain_split.mpr
    ⟨(List.isChain_split.mp (chain.mp src.walk)).1, hw'⟩), ?_, ?_, src.outside, ?_, ?_⟩⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (fun h => src.inside v (List.mem_append_left _ h)) (hi v)
  · have hh := src.start
    cases p <;> exact hh
  · simpa only [last_append] using hf
  · intro v hv ho
    rw [last_append]
    rcases List.mem_append.mp hv with hv | hv
    · have e := src.last v (List.mem_append_left _ hv) ho
      rw [last_append] at e
      exact (src.simple.disjoint hv (List.mem_of_mem_getLast? e)).elim
    · exact hl v hv ho

/-- Simultaneously trim all candidates. No crossing bound is used here. -/
theorem Admissible.trim (h : Admissible G S y original out)
    (src : Arms D ω start word original) (B : Boundary D G S y)
    (mono : ∀ u, ∀ v ∈ S u, ω v = ω (y u)) :
    ∃ paths, (∀ i, paths i <+: out i) ∧ Arms D ω start word paths := by
  have one (i) : ∃ l, l <+: out i ∧ Arm D ω (start i) (word i) l := by
    rcases h.route i with he | ⟨u, hv⟩
    · rw [he]
      exact ⟨_, List.prefix_refl _, src.arm i⟩
    · obtain ⟨l, hp, hf⟩ := hv.trim (src.arm i).toFull (h.simple i) B
      exact ⟨l, hp, hf, fun v h => hv.color (src.arm i).color (mono u) v (hp.subset h)⟩
  choose paths hp hp' using one
  exact ⟨paths, hp, hp', fun i k hik _ hv hv' =>
    h.disjoint i k hik ((hp i).subset hv) ((hp k).subset hv')⟩

theorem CrossingBound.mono {R : Fin t → Set V} (h : CrossingBound D ω word S)
    (hs : ∀ u, S u ⊆ R u) : CrossingBound D ω word R := by
  intro legs hc hw hd
  exact (h legs hc hw hd).trans (Set.ncard_le_ncard
    (touched_mono hs (fun _ => List.Subset.refl _)) (Set.toFinite _))

/-- Reduce the counting input to the last proper legs in the buffered graph. -/
theorem CrossingBound.admissible (h : CrossingBound D ω word S)
    (src : Arms D ω start word original) (B : Boundary D G S y)
    (mono : ∀ u, ∀ v ∈ S u, ω v = ω (y u)) (ha : Admissible G S y original out) :
    m ≤ (touched S out).ncard := by
  obtain ⟨paths, hp, hp'⟩ := ha.trim src B mono
  choose legs hleg hc using fun i => (hp'.arm i).toFull.final_leg
  have sub (i) : legs i ⊆ out i := fun _ hv => (hp i).subset ((hleg i).subset hv)
  have lower := h legs hc (fun i v hv => (hp'.arm i).color v ((hleg i).subset hv))
    (fun i k hik _ hv hv' => ha.disjoint i k hik (sub i hv) (sub k hv'))
  exact lower.trans (Set.ncard_le_ncard
    (touched_mono (fun u => Set.Subset.refl (S u)) sub) (Set.toFinite _))

/-- Disjoint extensions to distinct prescribed tips, using only a count
for proper crossing families. The original arms need no planar placement. -/
theorem assign_of_crossings (src : Arms D ω start word original) (sub : D.G ≤ G)
    (H : Targets G S y) (B : Boundary D G S y)
    (mono : ∀ u, ∀ v ∈ S u, ω v = ω (y u)) (bound : CrossingBound D ω word S) :
    ∃ index out, Extensions G ω start word S y original index out := by
  have paths : Paths original :=
    ⟨fun i => (src.arm i).simple, fun i k hik _ => src.disjoint i k hik _⟩
  obtain ⟨index, out, ha, _⟩ := assign H paths (fun _ => bound.admissible src B mono)
  exact ⟨index, out, ha.extensions src sub mono⟩

/-- In particular one may stop each connected target at the last
buffered gate vertex and append a separate landing arc afterwards. -/
theorem assign_inside (src : Arms D ω start word original) (H : Targets D.G S y)
    (inside : ∀ u, S u ⊆ D.region) (tip : ∀ u, y u ∈ D.outer)
    (mono : ∀ u, ∀ v ∈ S u, ω v = ω (y u)) (bound : CrossingBound D ω word S) :
    ∃ index out, Extensions D.G ω start word S y original index out :=
  assign_of_crossings src le_rfl H (Boundary.inside inside tip) mono bound

end PercolationRSW.ArmSweep.Assign
