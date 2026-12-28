-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepEnvelope

@[expose] public section

/-!
# Distinct first contacts with a greedy sweep

A chosen crossing can meet at most one member of any disjoint family of
still eligible crossings. Indeed, if it reaches the farther of two such
crossings, the nearer one has an excursion to the right of the chosen
crossing. Splicing this excursion gives a strictly earlier candidate.
We do this before erasing edge midpoints.

This counts contacts with the whole crossing, including the part past
a possible gate attachment. No ordering of the full arms is used.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep

open Reroute

namespace Family

variable {V W : Type} {n m t : ℕ} {F : Family V n} {ω : V → Bool}
  {f : History n t} {X : Set V} {i j k : Fin n}

/-- The alternatives are stated only in terms of path supports so that
we may erase subdivision points and change the vertex type. -/
def Shield (F : Family V n) : Prop :=
  ∀ ⦃i j k⦄, i ≤ j → j < k → (F.path j).Disjoint (F.path k) →
    (∃ x ∈ F.path i, x ∈ F.path k) →
    (∃ x ∈ F.path i, x ∈ F.path j) ∧
      ∃ r < i, ∀ x ∈ F.path r, x ∈ F.path i ∨ x ∈ F.path j

theorem Shield.single (h : F.Shield) (hi : F.First ω X i)
    (hj : F.Monochrome ω j) (ha : F.Avoids X j)
    (hjk : j < k) (hd : (F.path j).Disjoint (F.path k)) :
    (F.path i).Disjoint (F.path k) := by
  intro v hv hw
  obtain ⟨⟨u, hui, huj⟩, r, hr, hs⟩ := h (hi.2.2 j hj ha) hjk hd ⟨v,hv,hw⟩
  have eq := (hj u huj).symm.trans (hi.1 u hui)
  have same (x) (hx : x ∈ F.path r) : ω x = ω (F.tip i) :=
    (hs x hx).elim (hi.1 x) (fun h' => (hj x h').trans eq)
  exact hr.not_ge (hi.2.2 r (fun x hx => (same x hx).trans (same _ (F.onPath r)).symm)
    fun x hx => (hs x hx).elim (hi.2.1 x) (ha x))

/-- Choose the first selected path meeting each competitor, simultaneously.
The resulting map is injective, even for competitors of equal colour. -/
theorem Shield.contacts (h : F.Shield) (hr : F.Run ω f)
    (stop : ∀ i, F.Monochrome ω i → ∃ x ∈ F.path i, x ∈ F.total f)
    (q : Fin m → Fin n) (hm : ∀ a, F.Monochrome ω (q a))
    (hd : Pairwise fun a b => (F.path (q a)).Disjoint (F.path (q b))) :
    ∃ e : Fin m ↪ Fin t, ∀ a, F.Avoids (F.used f (e a)) (q a) ∧
      ∃ x ∈ F.path (f (e a)).1, x ∈ F.path (q a) := by
  classical
  have pick (a : Fin m) : ∃ i : Fin t, F.Avoids (F.used f i) (q a) ∧
      ∃ x ∈ F.path (f i).1, x ∈ F.path (q a) := by
    let S := Finset.univ.filter fun i => ∃ x ∈ F.path (f i).1, x ∈ F.path (q a)
    obtain ⟨x,hx,i,hi⟩ := stop _ (hm a)
    have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hi,hx⟩⟩
    refine ⟨S.min' hs,?_,(Finset.mem_filter.mp (S.min'_mem hs)).2⟩
    rintro v hv ⟨u,hu,hm'⟩
    exact hu.not_ge (S.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hm',hv⟩))
  choose e he using pick
  have different (a b : Fin m) (hab : a ≠ b) (hlt : q a < q b) : e a ≠ e b := by
    intro eq
    have dis := h.single (hr (e a)).1 (hm a) (he a).1 hlt (hd hab)
    rw [eq] at dis
    obtain ⟨x,hx,hy⟩ := (he b).2
    exact dis hx hy
  refine ⟨⟨e,?_⟩,he⟩
  intro a b eq
  by_contra ne
  rcases lt_trichotomy (q a) (q b) with lt|same|gt
  · exact different a b ne lt eq
  · exact hd ne (F.onPath (q a)) (by rw [← same]; exact F.onPath _)
  · exact different b a (Ne.symm ne) gt eq.symm

/-- Only preservation of intersections in both directions and of
inclusions into a union is needed for a change of vertex type. -/
theorem Shield.project (h : F.Shield) {G : Family W n}
    (meet : ∀ i j, (∃ x ∈ F.path i, x ∈ F.path j) ↔ ∃ y ∈ G.path i, y ∈ G.path j)
    (sub : ∀ i j k, (∀ x ∈ F.path i, x ∈ F.path j ∨ x ∈ F.path k) →
      ∀ y ∈ G.path i, y ∈ G.path j ∨ y ∈ G.path k) : G.Shield := by
  intro i j k hij hjk hd hx
  have d : (F.path j).Disjoint (F.path k) := by
    intro x hx hy
    obtain ⟨y,hy,hy'⟩ := (meet j k).mp ⟨x,hx,hy⟩
    exact hd hy hy'
  obtain ⟨a,r,hr,hs⟩ := h hij hjk d ((meet i k).mpr hx)
  exact ⟨(meet i j).mp a,r,hr,sub r i j hs⟩

end Family

namespace Envelope

variable {W V : Type} {D : Rectangle W} {R : Rectangle V} {n : ℕ}

/-- The bank access argument takes place in the full subdivision,
where an open edge also counts as a possible excursion. -/
theorem Banks.shield [Fintype W] (B : Banks D) (H : B.Cuts) :
    (B.family H).Shield := by
  intro i j k hij hjk hd hit
  let F := B.family H
  have proper (a) : Proper D (F.path a) := B.proper_path H a
  have mono : Monotone fun a => B.score (F.path a) := B.order_mono
  obtain ⟨x,hxi,hxk⟩ := hit
  have hleft := (H.disjoint (proper j) (proper k) (mono hjk.le) hd).1 x hxk
  have exc : ∃ y ∈ F.path j, B.Right (F.path i) y := by
    by_contra! avoid
    exact (H (proper j)).separates x
      ((H (proper i)).uncovered (C := {z | z ∈ F.path j})
        (fun z hz hm => avoid z hm hz) hxi hleft.2) hleft
  obtain ⟨y,hy,hr⟩ := exc
  constructor
  · by_contra! dis
    exact (H (proper i)).separates y hr
      ((H.disjoint (proper i) (proper j) (mono hij) (fun {_} => dis _)).1 y hy)
  · obtain ⟨p,hp,hyp,sub⟩ := surgery (S := B.Right (F.path i))
      (proper i) (proper j) hy hr.2 hr Banks.carry
    have better := H.improves (proper i) hp
      (fun z hz => (sub z hz).imp_right And.right) hyp hr
    obtain ⟨a,ha⟩ := (B.occurs_iff H).mpr hp
    subst p
    exact ⟨a,lt_of_not_ge fun h => better.not_ge (mono h),
      fun z hz => (sub z hz).imp_right And.left⟩

theorem Subdivision.shield [Fintype V] (B : Banks (board R)) (H : B.Cuts) :
    (family B H).Shield := by
  apply (B.shield H).project
  · intro i j
    constructor
    · rintro ⟨x,hx,hy⟩
      by_contra! hd
      have d := disjoint_expand (s := (family B H).path i) (t := (family B H).path j)
        (fun {_} => hd _)
      rw [expand_path,expand_path] at d
      exact d hx hy
    · rintro ⟨y,hx,hy⟩
      exact ⟨_,mem_erase.mp hx,mem_erase.mp hy⟩
  · exact fun _ _ _ sub y hy =>
      (sub _ (mem_erase.mp hy)).imp mem_erase.mpr mem_erase.mpr

theorem relabel_shield (F : Family W n) (h : F.Shield) (e : W ↪ V) :
    (relabel e F).Shield := by
  apply h.project
  · intro i j
    constructor
    · rintro ⟨x,hx,hy⟩
      exact ⟨e x,List.mem_map_of_mem hx,List.mem_map_of_mem hy⟩
    · rintro ⟨y,hx,hy⟩
      obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
      exact ⟨x,hmem,(List.mem_map_of_injective e.injective).mp hy⟩
  · intro i j k hs y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (hs x hx).imp (fun hm => List.mem_map_of_mem hm) (fun hm => List.mem_map_of_mem hm)

theorem Belt.shield {K : Set V} [Fintype K] (B : Banks (Subdivision.board (restrict R K)))
    (H : B.Cuts) : (family B H).Shield :=
  relabel_shield _ (Subdivision.shield B H) _

end Envelope

end PercolationRSW.ArmSweep
